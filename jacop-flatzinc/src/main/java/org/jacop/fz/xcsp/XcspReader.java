/*
 * XcspReader.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2008 Krzysztof Kuchcinski and Radoslaw Szymanek
 * <p>
 * This program is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Affero General Public License as published by
 * the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 * <p>
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Affero General Public License for more details.
 * <p>
 * Notwithstanding any other provision of this License, the copyright
 * owners of this work supplement the terms of this License with terms
 * prohibiting misrepresentation of the origin of this work and requiring
 * preservation of specified reasonable legal notices and author attributions
 * in material modified versions of this work.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.fz.xcsp;

import java.io.IOException;
import java.io.InputStream;
import java.io.UncheckedIOException;
import java.io.Writer;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import javax.xml.stream.XMLInputFactory;
import javax.xml.stream.XMLStreamConstants;
import javax.xml.stream.XMLStreamException;
import javax.xml.stream.XMLStreamReader;
import org.jacop.fz.xcsp.FznModel.Lit;

/**
 * Reads an XCSP3-core instance (https://xcsp.org, format 3.2) with the JDK's streaming XML parser
 * and writes it as a FlatZinc model in the dialect of JaCoP's MiniZinc library, so that JaCoP's
 * FlatZinc front end solves it with all its model analysis. Groups, slides and blocks are expanded
 * as they are read; tables are parsed from the text as it streams in and written once.
 */
public final class XcspReader {

  private static final String START_INDEX = "startIndex";

  private static final String BIN_PACKING = "jacop_bin_packing(";

  private static final Set<String> FZN_KEYWORDS =
      Set.of(
          "ann",
          "annotation",
          "any",
          "array",
          "bool",
          "case",
          "constraint",
          "default",
          "diff",
          "div",
          "else",
          "elseif",
          "endif",
          "enum",
          "false",
          "float",
          "function",
          "if",
          "in",
          "include",
          "int",
          "intersect",
          "let",
          "list",
          "maximize",
          "minimize",
          "mod",
          "not",
          "of",
          "op",
          "opt",
          "output",
          "par",
          "predicate",
          "record",
          "satisfy",
          "set",
          // keywords of JaCoP's FlatZinc parser
          "show",
          "show_cond",
          "solve",
          "string",
          "subset",
          "superset",
          "symdiff",
          "test",
          "then",
          "true",
          "tuple",
          "type",
          "union",
          "var",
          "where",
          "xor");

  /** An element of the XML tree of one constraint (constraints are small, tables aside). */
  static final class Elem {
    final String name;
    final Map<String, String> attrs = new HashMap<>(4);
    final List<Elem> children = new ArrayList<>(4);
    final StringBuilder text = new StringBuilder();
    Table table;
    Expr parsed; // the expression of an intension template, parsed once
    int maxParameter = -2; // -2: not computed

    Elem(String name) {
      this.name = name;
    }

    Elem child(String n) {
      for (Elem c : children) {
        if (c.name.equals(n)) {
          return c;
        }
      }
      return null;
    }

    List<Elem> all(String n) {
      List<Elem> r = new ArrayList<>();
      for (Elem c : children) {
        if (c.name.equals(n)) {
          r.add(c);
        }
      }
      return r;
    }

    String attr(String n) {
      return attrs.get(n);
    }

    String trimmed() {
      return text.toString().trim();
    }
  }

  /** An XCSP3 array of variables. */
  static final class ArrayOfVars {
    final String id;
    final int[] dims;
    final FznVar[] cells;
    // the index of the first cell of each dimension (attribute startIndex)
    final int start;

    ArrayOfVars(String id, int[] dims, int start) {
      this.id = id;
      this.dims = dims;
      this.start = start;
      long n = 1;
      for (int d : dims) {
        n *= d;
      }
      if (n > Integer.MAX_VALUE - 8) {
        throw new XcspException("array " + id + " too large");
      }
      cells = new FznVar[(int) n];
    }

    String cellId(int flat) {
      StringBuilder s = new StringBuilder(id);
      int[] idx = new int[dims.length];
      for (int d = dims.length - 1; d >= 0; d--) {
        idx[d] = flat % dims[d];
        flat /= dims[d];
      }
      for (int i : idx) {
        s.append('[').append(i + start).append(']');
      }
      return s.toString();
    }
  }

  /** A declared XCSP3 variable, in declaration order, for the output. */
  record Declared(String id, ArrayOfVars array, FznVar var) {}

  final FznModel m;
  final ExprCompiler ec;
  private final Map<String, FznVar> singles = new HashMap<>();
  private final Map<String, ArrayOfVars> arrays = new HashMap<>();
  final List<Declared> declared = new ArrayList<>();

  // the table and the parameter name written for a content and star; the name is kept here, as
  // the table's own param changes when it is posted again with another star
  private record TableParam(Table table, String name) {}

  private final Map<String, TableParam> tableKeys = new HashMap<>();

  // symbolic values, numbered in order of appearance
  private final Map<String, Integer> symbols = new LinkedHashMap<>();
  final Map<FznVar, Boolean> symbolic = new HashMap<>();

  boolean optimization;
  boolean minimize;
  FznVar objective;
  String type = "CSP";

  private final Expr.Names names = this::variable;

  XcspReader(Path tmpDir) {
    m = new FznModel(tmpDir);
    ec = new ExprCompiler(m);
  }

  /** The symbols of symbolic variables, by their numbers. */
  String[] symbolTable() {
    String[] t = new String[symbols.size()];
    for (Map.Entry<String, Integer> e : symbols.entrySet()) {
      t[e.getValue()] = e.getKey();
    }
    return t;
  }

  // ------------------------------------------------------------------ XML

  void read(InputStream in) {
    XMLInputFactory f = XMLInputFactory.newFactory();
    f.setProperty(XMLInputFactory.IS_COALESCING, false);
    f.setProperty(XMLInputFactory.SUPPORT_DTD, false);
    f.setProperty(XMLInputFactory.IS_SUPPORTING_EXTERNAL_ENTITIES, false);
    try {
      XMLStreamReader r = f.createXMLStreamReader(in);
      while (r.hasNext()) {
        int ev = r.next();
        if (ev != XMLStreamConstants.START_ELEMENT) {
          continue;
        }
        switch (r.getLocalName()) {
          case "instance" -> {
            String t = r.getAttributeValue(null, "type");
            if (t != null) {
              type = t;
            }
          }
          case "variables" -> variables(r);
          case "constraints" -> constraints(r);
          case "objectives" -> objectives(r);
          default -> skip(r);
        }
      }
      r.close();
    } catch (XMLStreamException e) {
      throw new XcspException("XML error: " + e.getMessage());
    }
  }

  // skips the current element
  private static void skip(XMLStreamReader r) throws XMLStreamException {
    int depth = 1;
    while (depth > 0) {
      int ev = r.next();
      if (ev == XMLStreamConstants.START_ELEMENT) {
        depth++;
      } else if (ev == XMLStreamConstants.END_ELEMENT) {
        depth--;
      }
    }
  }

  // reads the current element and its subtree
  private Elem elem(XMLStreamReader r) throws XMLStreamException {
    Elem e = new Elem(r.getLocalName());
    for (int i = 0; i < r.getAttributeCount(); i++) {
      e.attrs.put(r.getAttributeLocalName(i), r.getAttributeValue(i));
    }
    if (e.name.equals("supports") || e.name.equals("conflicts")) {
      Table t = new Table(e.name.equals("conflicts"), symbols);
      while (true) {
        int ev = r.next();
        if (ev == XMLStreamConstants.CHARACTERS
            || ev == XMLStreamConstants.CDATA
            || ev == XMLStreamConstants.SPACE) {
          t.feed(r.getTextCharacters(), r.getTextStart(), r.getTextLength());
        } else if (ev == XMLStreamConstants.END_ELEMENT) {
          break;
        } else if (ev == XMLStreamConstants.START_ELEMENT) {
          throw new XcspException("element inside " + e.name);
        }
      }
      t.end();
      e.table = t;
      return e;
    }
    while (true) {
      int ev = r.next();
      switch (ev) {
        case XMLStreamConstants.START_ELEMENT -> e.children.add(elem(r));
        case XMLStreamConstants.CHARACTERS, XMLStreamConstants.CDATA, XMLStreamConstants.SPACE ->
            e.text.append(r.getTextCharacters(), r.getTextStart(), r.getTextLength());
        case XMLStreamConstants.END_ELEMENT -> {
          return e;
        }
        default -> {
          // comments, processing instructions
        }
      }
    }
  }

  // ------------------------------------------------------------------ variables

  private void variables(XMLStreamReader r) throws XMLStreamException {
    while (true) {
      int ev = r.next();
      if (ev == XMLStreamConstants.END_ELEMENT) {
        return;
      }
      if (ev != XMLStreamConstants.START_ELEMENT) {
        continue;
      }
      Elem e = elem(r);
      switch (e.name) {
        case "var" -> declareVar(e);
        case "array" -> declareArray(e);
        default -> throw new XcspException("unknown element " + e.name + " in variables");
      }
    }
  }

  private static String fznName(String id) {
    StringBuilder s = new StringBuilder();
    for (int i = 0; i < id.length(); i++) {
      char c = id.charAt(i);
      if (Character.isLetterOrDigit(c) && c < 128) {
        s.append(c);
      } else if (c == '[') {
        s.append('_');
      } else if (c != ']') {
        s.append('_');
      }
    }
    if (s.isEmpty() || !Character.isLetter(s.charAt(0))) {
      s.insert(0, 'v');
    }
    String n = s.toString();
    if (FZN_KEYWORDS.contains(n) || n.startsWith("X_INTRODUCED_")) {
      n = n + "_";
    }
    return n;
  }

  private boolean isSymbolic(Elem e) {
    return "symbolic".equals(e.attr("type"));
  }

  private Dom domain(String text, boolean symbolicVar) {
    String[] tokens = text.trim().split("\\s+");
    if (tokens.length == 1 && tokens[0].isEmpty()) {
      throw new XcspException("empty domain");
    }
    if (symbolicVar) {
      long[] v = new long[tokens.length];
      for (int i = 0; i < tokens.length; i++) {
        v[i] = symbols.computeIfAbsent(tokens[i], k -> symbols.size());
      }
      return Dom.of(v, v.length);
    }
    Dom d = Dom.EMPTY;
    long[] single = new long[tokens.length];
    int n = 0;
    for (String t : tokens) {
      int dots = t.indexOf("..");
      if (dots >= 0) {
        long lo = bound(t.substring(0, dots));
        long hi = bound(t.substring(dots + 2));
        d = d.union(Dom.range(lo, hi));
      } else {
        single[n++] = bound(t);
      }
    }
    if (n > 0) {
      d = d.union(Dom.of(single, n));
    }
    return d;
  }

  private static long bound(String t) {
    return switch (t) {
      // unbounded: written as it is, so a solution beyond JaCoP's range is never ruled out
      case "-infinity", "-inf" -> Long.MIN_VALUE;
      case "+infinity", "+inf", "infinity", "inf" -> Long.MAX_VALUE;
      default -> {
        try {
          yield Long.parseLong(t.startsWith("+") ? t.substring(1) : t);
        } catch (NumberFormatException e) {
          throw new XcspException("bad integer '" + t + "'");
        }
      }
    };
  }

  private FznVar newXcspVar(String id, Dom d, boolean symbolicVar) {
    if (d.isEmpty()) {
      m.fail();
      d = Dom.value(0);
    }
    boolean bool = !symbolicVar && d.equals(Dom.BOOL);
    FznVar x = m.newVar(fznName(id), d, bool, false);
    if (symbolicVar) {
      symbolic.put(x, Boolean.TRUE);
    }
    return x;
  }

  private void declareVar(Elem e) {
    String id = e.attr("id");
    String as = e.attr("as");
    FznVar x;
    if (as != null) {
      FznVar like = singles.get(as);
      if (like == null) {
        throw new XcspException("unknown variable " + as);
      }
      x = newXcspVar(id, like.dom, symbolic.containsKey(like));
    } else {
      x = newXcspVar(id, domain(e.trimmed(), isSymbolic(e)), isSymbolic(e));
    }
    singles.put(id, x);
    declared.add(new Declared(id, null, x));
  }

  private static int[] dims(String size) {
    List<Integer> d = new ArrayList<>();
    int i = 0;
    while (i < size.length()) {
      int open = size.indexOf('[', i);
      if (open < 0) {
        break;
      }
      int close = size.indexOf(']', open);
      d.add(Integer.parseInt(size.substring(open + 1, close).trim()));
      i = close + 1;
    }
    return d.stream().mapToInt(Integer::intValue).toArray();
  }

  private void declareArray(Elem e) {
    String id = e.attr("id");
    String as = e.attr("as");
    if (as != null) {
      ArrayOfVars like = arrays.get(as);
      if (like == null) {
        throw new XcspException("unknown array " + as);
      }
      String size = e.attr("size");
      ArrayOfVars a =
          new ArrayOfVars(
              id, size != null ? dims(size) : like.dims.clone(), startIndex(e, like.start));
      if (a.cells.length == like.cells.length) {
        for (int i = 0; i < a.cells.length; i++) {
          if (like.cells[i] != null) {
            a.cells[i] =
                newXcspVar(a.cellId(i), like.cells[i].dom, symbolic.containsKey(like.cells[i]));
          }
        }
      } else {
        // another size (pycsp3 writes it for auxiliary arrays): the domain shared by all cells
        FznVar first = null;
        for (FznVar v : like.cells) {
          if (v != null && first == null) {
            first = v;
          } else if (v != null && !v.dom.equals(first.dom)) {
            throw new XcspException(
                "array " + id + " as " + as + " of another size with several domains");
          }
        }
        if (first == null) {
          throw new XcspException("array " + id + " as an empty array");
        }
        for (int i = 0; i < a.cells.length; i++) {
          a.cells[i] = newXcspVar(a.cellId(i), first.dom, symbolic.containsKey(first));
        }
      }
      arrays.put(id, a);
      declared.add(new Declared(id, a, null));
      return;
    }
    ArrayOfVars a = new ArrayOfVars(id, dims(e.attr("size")), startIndex(e, 0));
    arrays.put(id, a);
    boolean sym = isSymbolic(e);
    Dom[] doms = new Dom[a.cells.length];
    List<Elem> parts = e.all("domain");
    if (parts.isEmpty()) {
      Dom d = domain(e.trimmed(), sym);
      java.util.Arrays.fill(doms, d);
    } else {
      Dom others = null;
      for (Elem p : parts) {
        Dom d = domain(p.trimmed(), sym);
        String forIds = p.attr("for").trim();
        if (forIds.equals("others")) {
          others = d;
          continue;
        }
        for (String ref : forIds.split("\\s+")) {
          for (int cell : cellsOf(a, ref)) {
            doms[cell] = d;
          }
        }
      }
      for (int i = 0; i < doms.length; i++) {
        if (doms[i] == null) {
          doms[i] = others;
        }
      }
    }
    for (int i = 0; i < a.cells.length; i++) {
      if (doms[i] != null) {
        a.cells[i] = newXcspVar(a.cellId(i), doms[i], sym);
      }
    }
    declared.add(new Declared(id, a, null));
  }

  // the startIndex of an array declaration, or the given default
  private static int startIndex(Elem e, int otherwise) {
    String s = e.attr(START_INDEX);
    return s == null ? otherwise : Integer.parseInt(s.trim());
  }

  // the flat cells of an array reference such as x[1][] or x[2..4][0]
  private static List<Integer> cellsOf(ArrayOfVars a, String ref) {
    int open = ref.indexOf('[');
    if (open < 0) {
      throw new XcspException("not an array reference: " + ref);
    }
    int[][] ranges = new int[a.dims.length][];
    int d = 0;
    int i = open;
    while (i < ref.length()) {
      if (ref.charAt(i) != '[') {
        throw new XcspException("bad array reference " + ref);
      }
      int close = ref.indexOf(']', i);
      String in = ref.substring(i + 1, close).trim();
      if (d >= a.dims.length) {
        throw new XcspException("too many indexes in " + ref);
      }
      if (in.isEmpty()) {
        ranges[d] = new int[] {0, a.dims[d] - 1};
      } else {
        int dots = in.indexOf("..");
        if (dots >= 0) {
          ranges[d] =
              new int[] {
                Integer.parseInt(in.substring(0, dots)) - a.start,
                Integer.parseInt(in.substring(dots + 2)) - a.start
              };
        } else {
          int v = Integer.parseInt(in) - a.start;
          ranges[d] = new int[] {v, v};
        }
      }
      d++;
      i = close + 1;
    }
    for (; d < a.dims.length; d++) {
      ranges[d] = new int[] {0, a.dims[d] - 1};
    }
    List<Integer> out = new ArrayList<>();
    collect(a, ranges, 0, 0, out);
    return out;
  }

  private static void collect(ArrayOfVars a, int[][] ranges, int d, int flat, List<Integer> out) {
    if (d == a.dims.length) {
      out.add(flat);
      return;
    }
    for (int v = ranges[d][0]; v <= ranges[d][1]; v++) {
      if (v < 0 || v >= a.dims[d]) {
        throw new XcspException("index " + (v + a.start) + " out of the bounds of " + a.id);
      }
      collect(a, ranges, d + 1, flat * a.dims[d] + v, out);
    }
  }

  /** The variable of an id such as x[2][3]. */
  FznVar variable(String id) {
    FznVar x = singles.get(id);
    if (x != null) {
      return x;
    }
    int open = id.indexOf('[');
    if (open > 0) {
      ArrayOfVars a = arrays.get(id.substring(0, open));
      if (a != null) {
        List<Integer> c = cellsOf(a, id);
        if (c.size() == 1 && a.cells[c.get(0)] != null) {
          return a.cells[c.get(0)];
        }
      }
    }
    Integer s = symbols.get(id);
    if (s != null) {
      throw new SymbolValue(s);
    }
    throw new XcspException("unknown variable " + id);
  }

  // a symbol where the expression parser expected a variable
  private static final class SymbolValue extends RuntimeException {
    private static final long serialVersionUID = 1L;
    final int value;

    SymbolValue(int value) {
      super(null, null, false, false);
      this.value = value;
    }
  }

  // ------------------------------------------------------------------ lists

  /**
   * The items of a list: variables (compact forms expanded), integers, expressions and parameters
   * of a template bound to their arguments.
   */
  List<Expr> items(String text, List<Expr> args, int restFrom) {
    List<Expr> out = new ArrayList<>();
    int i = 0;
    int n = text.length();
    while (i < n) {
      while (i < n && Character.isWhitespace(text.charAt(i))) {
        i++;
      }
      if (i >= n) {
        break;
      }
      int start = i;
      int depth = 0;
      while (i < n) {
        char c = text.charAt(i);
        if (c == '(') {
          depth++;
        } else if (c == ')') {
          depth--;
        } else if (depth == 0 && Character.isWhitespace(c)) {
          break;
        }
        i++;
      }
      item(text.substring(start, i), args, restFrom, out);
    }
    return out;
  }

  private void item(String t, List<Expr> args, int restFrom, List<Expr> out) {
    char c = t.charAt(0);
    if (c == '%') {
      if (args == null) {
        throw new XcspException("parameter " + t + " outside a template");
      }
      if (t.equals("%...")) {
        for (int k = restFrom; k < args.size(); k++) {
          out.add(args.get(k));
        }
        return;
      }
      int k = Integer.parseInt(t.substring(1));
      if (k >= args.size()) {
        throw new XcspException("parameter " + t + " has no argument");
      }
      out.add(args.get(k));
      return;
    }
    if (c == '-' || c == '+' || Character.isDigit(c)) {
      int dots = t.indexOf("..");
      int times = t.indexOf('x');
      if (times > 0 && dots < 0) {
        // the compact form v x k of k copies of v
        Expr v = Expr.of(bound(t.substring(0, times)));
        long k = bound(t.substring(times + 1));
        for (long r = 0; r < k; r++) {
          out.add(v);
        }
        return;
      }
      if (dots > 0) {
        out.add(Expr.range(bound(t.substring(0, dots)), bound(t.substring(dots + 2))));
      } else {
        out.add(Expr.of(bound(t)));
      }
      return;
    }
    if (t.indexOf('(') >= 0) {
      Expr e = parse(t);
      out.add(args == null ? e : e.bind(args, restFrom));
      return;
    }
    FznVar x = singles.get(t);
    if (x != null) {
      out.add(Expr.of(x));
      return;
    }
    int open = t.indexOf('[');
    if (open > 0) {
      ArrayOfVars a = arrays.get(t.substring(0, open));
      if (a != null) {
        for (int cell : cellsOf(a, t)) {
          if (a.cells[cell] != null) {
            out.add(Expr.of(a.cells[cell]));
          }
        }
        return;
      }
    }
    Integer s = symbols.get(t);
    if (s != null) {
      out.add(Expr.of(s));
      return;
    }
    throw new XcspException("unknown variable " + t);
  }

  Expr parse(CharSequence text) {
    try {
      return Expr.Parser.parse(text, names);
    } catch (SymbolValue s) {
      return parseWithSymbols(text.toString());
    }
  }

  // symbols in an expression of symbolic variables: replaced by their numbers
  private Expr parseWithSymbols(String text) {
    StringBuilder s = new StringBuilder();
    int i = 0;
    while (i < text.length()) {
      char c = text.charAt(i);
      if (Character.isLetter(c)) {
        int j = i;
        while (j < text.length()
            && (Character.isLetterOrDigit(text.charAt(j))
                || text.charAt(j) == '_'
                || text.charAt(j) == '['
                || text.charAt(j) == ']')) {
          j++;
        }
        String w = text.substring(i, j);
        boolean call = j < text.length() && text.charAt(j) == '(';
        Integer v = call ? null : symbols.get(w);
        s.append(v != null && !singles.containsKey(w) ? v.toString() : w);
        i = j;
      } else {
        s.append(c);
        i++;
      }
    }
    return Expr.Parser.parse(s, names);
  }

  // ------------------------------------------------------------------ constraints

  private void constraints(XMLStreamReader r) throws XMLStreamException {
    while (true) {
      int ev = r.next();
      if (ev == XMLStreamConstants.END_ELEMENT) {
        return;
      }
      if (ev != XMLStreamConstants.START_ELEMENT) {
        continue;
      }
      switch (r.getLocalName()) {
        case "block" -> constraints(r);
        case "group" -> group(r);
        default -> post(elem(r), null, 0);
      }
    }
  }

  // a group: the template, then each args line posted as it is read
  private void group(XMLStreamReader r) throws XMLStreamException {
    Elem template = null;
    while (true) {
      int ev = r.next();
      if (ev == XMLStreamConstants.END_ELEMENT) {
        return;
      }
      if (ev != XMLStreamConstants.START_ELEMENT) {
        continue;
      }
      if (template == null) {
        template = elem(r);
        continue;
      }
      Elem args = elem(r);
      if (!args.name.equals("args")) {
        throw new XcspException("unexpected " + args.name + " in group");
      }
      List<Expr> actual = items(args.text.toString(), null, 0);
      post(template, actual, maxParameter(template) + 1);
    }
  }

  private static int maxParameter(Elem e) {
    if (e.maxParameter != -2) {
      return e.maxParameter;
    }
    int max = -1;
    CharSequence t = e.text;
    for (int i = 0; i + 1 < t.length(); i++) {
      if (t.charAt(i) == '%' && Character.isDigit(t.charAt(i + 1))) {
        int j = i + 1;
        int v = 0;
        while (j < t.length() && Character.isDigit(t.charAt(j))) {
          v = v * 10 + t.charAt(j) - '0';
          j++;
        }
        max = Math.max(max, v);
      }
    }
    for (Elem c : e.children) {
      max = Math.max(max, maxParameter(c));
    }
    e.maxParameter = max;
    return max;
  }

  // the items of a child element (or of the element's own text when the child is missing)
  private List<Expr> list(Elem c, String child, List<Expr> args, int rest) {
    Elem l = c.child(child);
    if (l == null) {
      return null;
    }
    return items(l.text.toString(), args, rest);
  }

  private List<Expr> mainList(Elem c, List<Expr> args, int rest) {
    List<Expr> l = list(c, "list", args, rest);
    if (l != null) {
      return l;
    }
    return items(c.text.toString(), args, rest);
  }

  private static long constant(Expr e) {
    if (e.kind != Expr.Kind.INT) {
      throw new XcspException("integer expected, found " + e);
    }
    return e.value;
  }

  private static long[] constants(List<Expr> l) {
    long[] r = new long[l.size()];
    for (int i = 0; i < r.length; i++) {
      r[i] = constant(l.get(i));
    }
    return r;
  }

  private static boolean allConstant(List<Expr> l) {
    for (Expr e : l) {
      if (e.kind != Expr.Kind.INT) {
        return false;
      }
    }
    return true;
  }

  /** The FlatZinc array literal of integer arguments. */
  String array(List<Expr> l) {
    StringBuilder s = new StringBuilder("[");
    for (int i = 0; i < l.size(); i++) {
      if (i > 0) {
        s.append(',');
      }
      s.append(ec.atom(l.get(i)));
    }
    return s.append(']').toString();
  }

  static String ints(long[] v) {
    StringBuilder s = new StringBuilder("[");
    for (int i = 0; i < v.length; i++) {
      if (i > 0) {
        s.append(',');
      }
      s.append(v[i]);
    }
    return s.append(']').toString();
  }

  /** A condition (op, operand) of a global constraint. */
  record Condition(String op, Expr operand) {}

  private Condition condition(Elem c, List<Expr> args, int rest) {
    Elem e = c.child("condition");
    if (e == null) {
      return null;
    }
    return condition(e.trimmed(), args, rest);
  }

  private Condition condition(String t, List<Expr> args, int rest) {
    t = t.trim();
    if (!t.startsWith("(") || !t.endsWith(")")) {
      throw new XcspException("bad condition " + t);
    }
    String body = t.substring(1, t.length() - 1);
    int comma = body.indexOf(',');
    String op = body.substring(0, comma).trim();
    String operand = body.substring(comma + 1).trim();
    if (operand.startsWith("{")) {
      String in = operand.substring(1, operand.length() - 1).replace(',', ' ');
      List<Expr> vs = items(in, args, rest);
      return new Condition(op, Expr.op("set", vs.toArray(new Expr[0])));
    }
    List<Expr> v = items(operand, args, rest);
    if (v.size() != 1) {
      throw new XcspException("bad condition operand " + operand);
    }
    return new Condition(op, v.get(0));
  }

  // posts value cond
  private void post(Lin value, Condition c) {
    if (c.op.equals("in") || c.op.equals("notin")) {
      Expr s = c.operand;
      Lit l = ec.lit(Expr.op(c.op, Expr.of(m.var(value)), s));
      if (value.isVariable() && (s.kind == Expr.Kind.RANGE || s.isOp("set"))) {
        ec.post(Expr.op(c.op, Expr.of(value.v[0]), s));
        return;
      }
      m.post(l);
      return;
    }
    Lin d = ExprCompiler.diff(value, ec.lin(c.operand));
    if (c.op.equals("eq") && c.operand.kind == Expr.Kind.VAR && !c.operand.var.bool) {
      m.postDefining(d, c.operand.var);
      return;
    }
    m.post(c.op, d);
  }

  // the bounds an expression with this condition can take, for an introduced variable
  private void post(FznVar x, Condition c) {
    post(Lin.of(x), c);
  }

  /**
   * Posts one constraint.
   *
   * @param c the constraint element
   * @param args the arguments of a group or slide template, or null
   * @param rest the first argument {@code %...} stands for
   */
  void post(Elem c, List<Expr> args, int rest) {
    // a reified or soft constraint is not the hard constraint: posting it hard loses solutions
    for (String a : new String[] {"reifiedBy", "hreifiedFrom", "hreifiedTo"}) {
      if (c.attr(a) != null) {
        throw new XcspException(c.name + " with attribute " + a);
      }
    }
    if ("soft".equals(c.attr("type")) || "true".equals(c.attr("violable"))) {
      throw new XcspException("soft " + c.name);
    }
    switch (c.name) {
      case "intension" -> intension(c, args, rest);
      case "extension" -> extension(c, args, rest);
      case "allDifferent" -> allDifferent(c, args, rest);
      case "allEqual" -> allEqual(c, args, rest);
      case "ordered" -> ordered(c, args, rest);
      case "lex" -> lex(c, args, rest);
      case "sum" -> sum(c, args, rest);
      case "count" -> count(c, args, rest);
      case "nValues" -> nValues(c, args, rest);
      case "cardinality" -> cardinality(c, args, rest);
      case "maximum", "minimum" -> extremum(c, args, rest);
      case "element" -> element(c, args, rest);
      case "channel" -> channel(c, args, rest);
      case "noOverlap" -> noOverlap(c, args, rest);
      case "cumulative" -> cumulative(c, args, rest);
      case "circuit" -> circuit(c, args, rest);
      case "mdd" -> mdd(c, args, rest);
      case "regular" -> regular(c, args, rest);
      case "instantiation" -> instantiation(c, args, rest);
      case "precedence" -> precedence(c, args, rest);
      case "binPacking" -> binPacking(c, args, rest);
      case "knapsack" -> knapsack(c, args, rest);
      case "slide" -> slide(c);
      case "block" -> {
        for (Elem e : c.children) {
          post(e, args, rest);
        }
      }
      case "group" -> {
        Elem template = c.children.get(0);
        for (int i = 1; i < c.children.size(); i++) {
          List<Expr> actual = items(c.children.get(i).text.toString(), args, rest);
          post(template, actual, maxParameter(template) + 1);
        }
      }
      default -> throw new XcspException("unsupported constraint " + c.name);
    }
  }

  private void intension(Elem c, List<Expr> args, int rest) {
    Elem f = c.child("function");
    CharSequence text = f != null ? f.text : c.text;
    Expr e;
    if (args == null) {
      e = parse(text);
    } else {
      if (c.parsed == null) {
        c.parsed = parse(text);
      }
      e = c.parsed.bind(args, rest);
    }
    ec.post(e);
  }

  private void extension(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    Table t = extensionTable(c, xs);
    if (t.unary || xs.size() == 1) {
      unaryExtension(xs, t);
      return;
    }
    if (t.rows() == 0) {
      if (!t.negative) {
        m.fail();
      }
      return;
    }
    if (t.arity != xs.size()) {
      throw new XcspException("table of arity " + t.arity + " on " + xs.size() + " variables");
    }
    if (!t.negative) {
      t = supported(xs, t);
      if (t == null) {
        return;
      }
    }
    String vars = array(xs);
    if (t.negative && t.starred) {
      negativeShortTable(xs, t);
      return;
    }
    postTable(vars, t, t.starred ? starValue(xs, t) : 0);
  }

  // the table of an extension; a symbol of no domain is allowed over symbolic variables only
  private Table extensionTable(Elem c, List<Expr> xs) {
    Elem s = c.child("supports");
    if (s == null) {
      s = c.child("conflicts");
    }
    if (s == null) {
      throw new XcspException("extension without supports or conflicts");
    }
    Table t = s.table;
    if (t.unary && xs.size() != 1) {
      throw new XcspException("table of arity 1 on " + xs.size() + " variables");
    }
    if (t.unknownSymbol != null) {
      for (Expr x : xs) {
        if (x.kind != Expr.Kind.VAR || !symbolic.containsKey(x.var)) {
          throw new XcspException("bad integer '" + t.unknownSymbol + "' in table");
        }
      }
    }
    return t;
  }

  private void unaryExtension(List<Expr> xs, Table t) {
    Dom d = t.unary ? t.values() : unaryValues(t);
    Expr x = xs.get(0);
    if (x.kind == Expr.Kind.VAR) {
      FznVar v = x.var;
      m.restrict(v, t.negative ? v.dom.minus(d) : d);
    } else {
      Lit l = m.inLit(ec.lin(x), d);
      m.post(t.negative ? l.not() : l);
    }
  }

  // a value for the stars of a table below its cells and the domains of its variables
  private long starValue(List<Expr> xs, Table t) {
    if (t.minCell == null) {
      long min = Long.MAX_VALUE;
      for (int i = 0; i < t.size; i++) {
        if (t.cells[i] != Table.STAR) {
          min = Math.min(min, t.cells[i]);
        }
      }
      t.minCell = min;
    }
    long star = t.minCell == Long.MAX_VALUE ? 0 : t.minCell - 1;
    for (Expr x : xs) {
      star = Math.min(star, ec.lin(x).min() - 1);
    }
    // any value below the table and the domains will do: keep the one already written
    if (t.param != null && t.paramStar <= star) {
      star = t.paramStar;
    }
    return star;
  }

  private void postTable(String vars, Table t, long star) {
    String param = tableParam(t, star);
    if (t.negative) {
      m.constraint("jacop_negative_table_int(" + vars + "," + param + ")");
    } else if (t.starred) {
      m.constraint("jacop_short_table_int(" + vars + "," + param + "," + star + ")");
    } else {
      m.constraint("jacop_table_int(" + vars + "," + param + ")");
    }
  }

  /**
   * The rows of a positive table on variables that are supported by their domains, the table itself
   * when all are; narrows each variable to the values of its column. Null when the table is
   * entailed or failed. Inglenook of XCSP 2026 shares a table of 26 million pairs over a path whose
   * first variable is fixed, so few rows are left.
   */
  private Table supported(List<Expr> xs, Table t) {
    int a = t.arity;
    FznVar[] v = new FznVar[a];
    for (int j = 0; j < a; j++) {
      if (xs.get(j).kind != Expr.Kind.VAR) {
        return t;
      }
      v[j] = xs.get(j).var;
    }
    if (t.columns != null) {
      // no row can be dropped when every domain holds the values of its column
      boolean all = true;
      for (int j = 0; j < a && all; j++) {
        all = t.columns[j] == null || v[j].dom.intersect(t.columns[j]).equals(t.columns[j]);
      }
      if (all) {
        return t;
      }
    }
    int rows = t.rows();
    int[] cells = t.cells;
    int[] kept = null;
    int keptSize = 0;
    for (int r = 0; r < rows; r++) {
      boolean ok = true;
      for (int j = 0; j < a && ok; j++) {
        int c = cells[r * a + j];
        ok = c == Table.STAR || v[j].dom.contains(c);
      }
      if (ok) {
        if (kept != null) {
          System.arraycopy(cells, r * a, kept, keptSize, a);
          keptSize += a;
        }
      } else if (kept == null) {
        kept = new int[Math.max(a, r * a)];
        System.arraycopy(cells, 0, kept, 0, r * a);
        keptSize = r * a;
      }
      if (kept != null && keptSize + a > kept.length) {
        kept = java.util.Arrays.copyOf(kept, (int) Math.min(t.size, 2L * kept.length + a));
      }
    }
    Table result = t;
    if (kept != null && keptSize == 0) {
      m.fail();
      return null;
    }
    // a table that loses less than half of its rows stays shared (one parameter for all its uses)
    if (kept != null && 2L * keptSize <= t.size) {
      boolean starred = false;
      for (int i = 0; i < keptSize && !starred; i++) {
        starred = kept[i] == Table.STAR;
      }
      result = Table.of(java.util.Arrays.copyOf(kept, keptSize), keptSize, a, starred);
    }
    // the values of each column
    if (result.columns == null) {
      int n = result.rows();
      long[] values = new long[n];
      result.columns = new Dom[a];
      for (int j = 0; j < a; j++) {
        boolean star = false;
        for (int r = 0; r < n && !star; r++) {
          int c = result.cells[r * a + j];
          star = c == Table.STAR;
          values[r] = c;
        }
        result.columns[j] = star ? null : Dom.of(values, n);
      }
    }
    for (int j = 0; j < a; j++) {
      if (result.columns[j] != null) {
        m.restrict(v[j], v[j].dom.intersect(result.columns[j]));
      }
    }
    return result;
  }

  private static Dom unaryValues(Table t) {
    long[] v = new long[t.size];
    for (int i = 0; i < t.size; i++) {
      if (t.cells[i] == Table.STAR) {
        return Dom.range(Long.MIN_VALUE, Long.MAX_VALUE);
      }
      v[i] = t.cells[i];
    }
    return Dom.of(v, v.length);
  }

  // no row matches: a clause per row on its non-star positions
  private void negativeShortTable(List<Expr> xs, Table t) {
    int a = t.arity;
    for (int r = 0; r < t.rows(); r++) {
      List<Lit> any = new ArrayList<>();
      for (int j = 0; j < a; j++) {
        int v = t.cells[r * a + j];
        if (v != Table.STAR) {
          any.add(m.lit("ne", ExprCompiler.diff(ec.lin(xs.get(j)), Lin.constant(v))));
        }
      }
      m.clause(any);
    }
  }

  // the parameter of a table's cells, written once per table (and per equal content)
  private String tableParam(Table t, long star) {
    if (t.param != null && t.paramStar == star) {
      return t.param;
    }
    String key = t.key() + ":" + star;
    TableParam same = tableKeys.get(key);
    if (same != null && same.table().sameCells(t)) {
      t.param = same.name();
      t.paramStar = star;
      return t.param;
    }
    String name = m.paramName("T");
    try {
      Writer w = m.params();
      w.write("array [1..");
      w.write(Integer.toString(t.size));
      w.write("] of int: ");
      w.write(name);
      w.write(" = [");
      String starText = Long.toString(star);
      for (int i = 0; i < t.size; i++) {
        if (i > 0) {
          w.write(',');
        }
        int v = t.cells[i];
        w.write(v == Table.STAR ? starText : Integer.toString(v));
      }
      w.write("];\n");
    } catch (IOException e) {
      throw new UncheckedIOException(e);
    }
    t.param = name;
    t.paramStar = star;
    tableKeys.put(key, new TableParam(t, name));
    return name;
  }

  private void allDifferent(Elem c, List<Expr> args, int rest) {
    List<Elem> lists = c.all("list");
    Elem matrix = c.child("matrix");
    // the except of several lists holds tuples, read below
    List<Expr> except = lists.size() > 1 ? null : list(c, "except", args, rest);
    if (matrix != null) {
      List<List<Expr>> rows = matrix(matrix, args, rest);
      for (List<Expr> row : rows) {
        allDifferent(row, except);
      }
      for (int j = 0; j < rows.get(0).size(); j++) {
        List<Expr> col = new ArrayList<>();
        for (List<Expr> row : rows) {
          col.add(row.get(j));
        }
        allDifferent(col, except);
      }
      return;
    }
    if (lists.size() > 1) {
      allDifferentLists(c, lists, args, rest);
      return;
    }
    allDifferent(mainList(c, args, rest), except);
  }

  // an allDifferent over several lists of one length, whose except holds tuples of that length
  private void allDifferentLists(Elem c, List<Elem> lists, List<Expr> args, int rest) {
    List<Expr> flat = new ArrayList<>();
    int cols = -1;
    for (Elem l : lists) {
      List<Expr> row = items(l.text.toString(), args, rest);
      if (cols >= 0 && row.size() != cols) {
        throw new XcspException("allDifferent lists of different lengths");
      }
      cols = row.size();
      flat.addAll(row);
    }
    Elem except = c.child("except");
    if (except == null || except.trimmed().isEmpty()) {
      m.constraint("jacop_all_different_lists(" + array(flat) + "," + lists.size() + ")");
      return;
    }
    m.constraint(
        "jacop_all_different_lists_except("
            + array(flat)
            + ","
            + lists.size()
            + ","
            + exceptTuples(except.trimmed(), cols)
            + ")");
  }

  // the cells of the except tuples of an allDifferent over lists of the given length
  private static String exceptTuples(String e, int cols) {
    Table t = new Table(false);
    t.feed(e.toCharArray(), 0, e.length());
    t.end();
    if (t.unary || t.starred || t.arity != cols) {
      throw new XcspException("allDifferent except whose tuples are not as long as its lists");
    }
    StringBuilder s = new StringBuilder("[");
    for (int i = 0; i < t.size; i++) {
      if (i > 0) {
        s.append(',');
      }
      s.append(t.cells[i]);
    }
    return s.append(']').toString();
  }

  private void allDifferent(List<Expr> xs, List<Expr> except) {
    if (xs.size() <= 1) {
      return;
    }
    if (except == null || except.isEmpty()) {
      if (xs.size() == 2) {
        ec.post(Expr.op("ne", xs.get(0), xs.get(1)));
        return;
      }
      m.constraint("jacop_alldiff(" + array(xs) + ")");
      return;
    }
    long[] e = constants(except);
    if (e.length == 1 && e[0] == 0) {
      m.constraint("jacop_alldifferent_except_0(" + array(xs) + ")");
    } else {
      m.constraint(
          "jacop_alldifferent_except(" + array(xs) + "," + Dom.of(e, e.length).toFzn() + ")");
    }
  }

  private List<List<Expr>> matrix(Elem e, List<Expr> args, int rest) {
    String t = e.trimmed();
    List<List<Expr>> rows = new ArrayList<>();
    if (t.startsWith("(")) {
      int i = 0;
      while (i < t.length()) {
        int open = t.indexOf('(', i);
        if (open < 0) {
          break;
        }
        int close = t.indexOf(')', open);
        rows.add(items(t.substring(open + 1, close).replace(',', ' '), args, rest));
        if (rows.get(rows.size() - 1).size() != rows.get(0).size()) {
          throw new XcspException("matrix rows of different lengths");
        }
        i = close + 1;
      }
      return rows;
    }
    // a two-dimensional array reference such as x[][]
    String ref = t;
    int open = ref.indexOf('[');
    ArrayOfVars a = arrays.get(ref.substring(0, open));
    if (a == null || a.dims.length < 2) {
      throw new XcspException("bad matrix " + t);
    }
    List<Integer> cells = cellsOf(a, ref);
    // rows of the last dimension of the selection
    int cols = a.dims[a.dims.length - 1];
    String last = ref.substring(ref.lastIndexOf('[') + 1, ref.lastIndexOf(']')).trim();
    // a reference that leaves out the last dimension takes all of it
    if (!last.isEmpty() && ref.chars().filter(ch -> ch == '[').count() == a.dims.length) {
      int dots = last.indexOf("..");
      cols =
          dots < 0
              ? 1
              : Integer.parseInt(last.substring(dots + 2))
                  - Integer.parseInt(last.substring(0, dots))
                  + 1;
    }
    for (int i = 0; i < cells.size(); i += cols) {
      List<Expr> row = new ArrayList<>();
      for (int j = i; j < i + cols; j++) {
        row.add(Expr.of(a.cells[cells.get(j)]));
      }
      rows.add(row);
    }
    return rows;
  }

  private void allEqual(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    if (xs.size() <= 1) {
      return;
    }
    List<Expr> except = list(c, "except", args, rest);
    if (except != null && !except.isEmpty()) {
      // the values that are not excepted are equal
      constants(except);
      Expr set = Expr.op("set", except.toArray(new Expr[0]));
      for (int i = 0; i < xs.size(); i++) {
        for (int j = i + 1; j < xs.size(); j++) {
          ec.post(
              Expr.op(
                  "or",
                  Expr.op("in", xs.get(i), set),
                  Expr.op("in", xs.get(j), set),
                  Expr.op("eq", xs.get(i), xs.get(j))));
        }
      }
      return;
    }
    if (xs.size() == 2) {
      ec.post(Expr.op("eq", xs.get(0), xs.get(1)));
      return;
    }
    m.constraint("jacop_all_equal_int(" + array(xs) + ")");
  }

  private static String operator(Elem c) {
    Elem o = c.child("operator");
    if (o == null) {
      throw new XcspException(c.name + " without operator");
    }
    return o.trimmed();
  }

  private void ordered(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    List<Expr> lengths = list(c, "lengths", args, rest);
    String op = operator(c);
    // XCSP3: lt, le, gt or ge, and one length less than variables
    String name =
        switch (op) {
          case "le" -> "jacop_increasing";
          case "lt" -> "jacop_strictly_increasing";
          case "ge" -> "jacop_decreasing";
          case "gt" -> "jacop_strictly_decreasing";
          default -> throw new XcspException("bad operator " + op);
        };
    if (lengths != null && lengths.size() != Math.max(0, xs.size() - 1)) {
      throw new XcspException(
          "ordered with " + lengths.size() + " lengths on " + xs.size() + " variables");
    }
    if (xs.size() <= 1) {
      return;
    }
    if (lengths == null) {
      if (xs.size() == 2) {
        ec.post(Expr.op(op, xs.get(0), xs.get(1)));
        return;
      }
      m.constraint(name + "(" + array(xs) + ")");
      return;
    }
    for (int i = 0; i + 1 < xs.size(); i++) {
      ec.post(Expr.op(op, Expr.op("add", xs.get(i), lengths.get(i)), xs.get(i + 1)));
    }
  }

  private void lex(Elem c, List<Expr> args, int rest) {
    String op = operator(c);
    List<List<Expr>> lists = new ArrayList<>();
    Elem matrix = c.child("matrix");
    if (matrix != null) {
      if (c.child("limit") != null) {
        throw new XcspException("lex matrix with a limit");
      }
      List<List<Expr>> rows = matrix(matrix, args, rest);
      lexChain(rows, op);
      List<List<Expr>> cols = new ArrayList<>();
      for (int j = 0; j < rows.get(0).size(); j++) {
        List<Expr> col = new ArrayList<>();
        for (List<Expr> row : rows) {
          col.add(row.get(j));
        }
        cols.add(col);
      }
      lexChain(cols, op);
      return;
    }
    for (Elem l : c.all("list")) {
      lists.add(items(l.text.toString(), args, rest));
    }
    // the standard form of a list compared with values has integers in its second <list>; a
    // <limit> child, which the official parsers do not define and which was dropped silently, is
    // read as that second vector
    List<Expr> limit = list(c, "limit", args, rest);
    if (limit != null) {
      if (lists.size() != 1 || lists.get(0).size() != limit.size()) {
        throw new XcspException("lex with a limit of another shape");
      }
      lists.add(limit);
    }
    lexChain(lists, op);
  }

  private void lexChain(List<List<Expr>> lists, String op) {
    if (op.equals("gt") || op.equals("ge")) {
      lists = new ArrayList<>(lists);
      java.util.Collections.reverse(lists);
    }
    boolean strict = op.equals("lt") || op.equals("gt");
    if (lists.size() < 2) {
      return;
    }
    int length = lists.get(0).size();
    // checked before the two-list branch (the built-ins order vectors of different lengths) and
    // before the loop, which does not run when the first list is empty
    for (List<Expr> l : lists) {
      if (l.size() != length) {
        throw new XcspException("lex over lists of different lengths");
      }
    }
    if (lists.size() == 2) {
      m.constraint(
          (strict ? "jacop_lex_less_int(" : "jacop_lex_lesseq_int(")
              + array(lists.get(0))
              + ","
              + array(lists.get(1))
              + ")");
      return;
    }
    // the built-in takes the vectors as the columns of a matrix listed row by row
    List<Expr> flat = new ArrayList<>();
    for (int i = 0; i < length; i++) {
      for (List<Expr> l : lists) {
        flat.add(l.get(i));
      }
    }
    m.constraint(
        (strict ? "jacop_lex_chain_less_int(" : "jacop_lex_chain_lesseq_int(")
            + array(flat)
            + ","
            + lists.size()
            + ")");
  }

  private Lin sumOf(List<Expr> xs, List<Expr> coeffs) {
    return sumOf(xs, coeffs, 0);
  }

  /**
   * The linear form of a sum; with up 1 (the sum is only bounded below) or -1 (only above), a
   * comparison whose term may only help the bound is half reified, as MiniZinc does.
   */
  private Lin sumOf(List<Expr> xs, List<Expr> coeffs, int up) {
    Lin s = new Lin();
    for (int i = 0; i < xs.size(); i++) {
      long k = coeffs == null ? 1 : coeffs.get(i).kind == Expr.Kind.INT ? coeffs.get(i).value : 0;
      if (k != 0 && up != 0 && Long.signum(k) == up) {
        s.add(ec.halfLin(xs.get(i)), k);
      } else if (coeffs == null) {
        s.add(ec.lin(xs.get(i)), 1);
      } else if (coeffs.get(i).kind == Expr.Kind.INT) {
        s.add(ec.lin(xs.get(i)), coeffs.get(i).value);
      } else {
        s.add(ec.lin(Expr.op("mul", coeffs.get(i), xs.get(i))), 1);
      }
    }
    return s;
  }

  private void sum(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    List<Expr> coeffs = list(c, "coeffs", args, rest);
    if (coeffs != null && coeffs.size() != xs.size()) {
      if (coeffs.size() == 1 && xs.size() > 1) {
        List<Expr> rep = new ArrayList<>();
        for (int i = 0; i < xs.size(); i++) {
          rep.add(coeffs.get(0));
        }
        coeffs = rep;
      } else {
        throw new XcspException(
            "sum with " + xs.size() + " terms and " + coeffs.size() + " coefficients");
      }
    }
    Condition cond = condition(c, args, rest);
    int up = 0;
    if (cond != null) {
      up =
          switch (cond.op) {
            case "ge", "gt" -> 1;
            case "le", "lt" -> -1;
            default -> 0;
          };
    }
    post(sumOf(xs, coeffs, up), cond);
  }

  private void count(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    List<Expr> values = list(c, "values", args, rest);
    Condition cond = condition(c, args, rest);
    post(countOf(xs, values), cond);
  }

  // the number of items of xs that take one of the values
  private Lin countOf(List<Expr> xs, List<Expr> values) {
    FznVar n = m.aux(0, xs.size());
    n.defined = true;
    if (allConstant(values)) {
      long[] v = constants(values);
      if (v.length == 1) {
        m.constraint("jacop_count(" + array(xs) + "," + v[0] + "," + n.name + ")", n);
      } else {
        m.constraint(
            "jacop_among(" + array(xs) + "," + Dom.of(v, v.length).toFzn() + "," + n.name + ")", n);
      }
      return Lin.of(n);
    }
    if (values.size() == 1) {
      m.constraint(
          "jacop_count_var(" + array(xs) + "," + ec.atom(values.get(0)) + "," + n.name + ")", n);
      return Lin.of(n);
    }
    Lin s = new Lin();
    for (Expr x : xs) {
      List<Lit> any = new ArrayList<>();
      for (Expr v : values) {
        any.add(ec.lit(Expr.op("eq", x, v)));
      }
      s.add(m.lin(m.or(any)), 1);
    }
    m.post("eq", ExprCompiler.diff(Lin.of(n), s));
    return Lin.of(n);
  }

  private void nValues(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    List<Expr> except = list(c, "except", args, rest);
    Condition cond = condition(c, args, rest);
    post(nValuesOf(xs, except), cond);
  }

  private Lin nValuesOf(List<Expr> xs, List<Expr> except) {
    if (except == null || except.isEmpty()) {
      FznVar n = m.aux(xs.isEmpty() ? 0 : 1, xs.size());
      n.defined = true;
      m.constraint("jacop_nvalue(" + n.name + "," + array(xs) + ")", n);
      return Lin.of(n);
    }
    // the values taken outside the excepted ones: one literal per candidate value
    long[] e = constants(except);
    Dom ex = Dom.of(e, e.length);
    Dom all = Dom.EMPTY;
    for (Expr x : xs) {
      Lin l = ec.lin(x);
      all = all.union(l.isConstant() ? Dom.value(l.c) : m.var(l).dom);
    }
    all = all.minus(ex);
    if (all.size() > 100_000) {
      throw new XcspException("nValues with except over too many values");
    }
    Lin s = new Lin();
    for (long v : all.values()) {
      List<Lit> any = new ArrayList<>();
      for (Expr x : xs) {
        any.add(ec.lit(Expr.op("eq", x, Expr.of(v))));
      }
      s.add(m.lin(m.or(any)), 1);
    }
    return s;
  }

  private void cardinality(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    Elem valuesElem = c.child("values");
    List<Expr> values = items(valuesElem.text.toString(), args, rest);
    boolean closed = "true".equals(valuesElem.attr("closed"));
    List<Expr> occurs = list(c, "occurs", args, rest);
    if (allConstant(values)) {
      long[] v = constants(values);
      boolean ranges = true;
      for (Expr o : occurs) {
        ranges &= o.kind == Expr.Kind.RANGE || o.kind == Expr.Kind.INT;
      }
      if (closed) {
        Dom d = Dom.of(v, v.length);
        for (Expr x : xs) {
          ec.post(Expr.op("in", x, Expr.op("set", values.toArray(new Expr[0]))));
        }
        if (d.isEmpty()) {
          return;
        }
      }
      if (ranges) {
        long[] lo = new long[v.length];
        long[] hi = new long[v.length];
        for (int i = 0; i < v.length; i++) {
          Expr o = occurs.get(i);
          lo[i] = o.value;
          hi[i] = o.kind == Expr.Kind.RANGE ? o.value2 : o.value;
        }
        m.constraint(
            "jacop_count_values_bounds("
                + array(xs)
                + ","
                + ints(v)
                + ","
                + ints(lo)
                + ","
                + ints(hi)
                + ")");
        return;
      }
      List<String> counts = new ArrayList<>();
      for (Expr o : occurs) {
        if (o.kind == Expr.Kind.RANGE) {
          counts.add(m.aux(o.value, o.value2).name);
        } else {
          counts.add(ec.atom(o));
        }
      }
      m.constraint(
          "jacop_count_values(" + array(xs) + "," + ints(v) + "," + FznModel.list(counts) + ")");
      return;
    }
    // values that are variables: one count per value
    if (occurs.stream().allMatch(o -> o.kind == Expr.Kind.VAR)) {
      // all variables (distribute): the values are pairwise different (XCSP3 semantics)
      for (int i = 0; i < values.size(); i++) {
        for (int j = i + 1; j < values.size(); j++) {
          ec.post(Expr.op("ne", values.get(i), values.get(j)));
        }
      }
    }
    for (int i = 0; i < values.size(); i++) {
      Lin n = countOf(xs, List.of(values.get(i)));
      Expr o = occurs.get(i);
      if (o.kind == Expr.Kind.RANGE) {
        post(n, new Condition("in", o));
      } else {
        m.post("eq", ExprCompiler.diff(n, ec.lin(o)));
      }
    }
    if (closed) {
      for (Expr x : xs) {
        List<Lit> any = new ArrayList<>();
        for (Expr v : values) {
          any.add(ec.lit(Expr.op("eq", x, v)));
        }
        m.clause(any);
      }
    }
  }

  private void extremum(Elem c, List<Expr> args, int rest) {
    boolean max = c.name.equals("maximum");
    List<Expr> xs = mainList(c, args, rest);
    Elem index = c.child("index");
    Condition cond = condition(c, args, rest);
    if (index != null) {
      // the index of an extremum: first by default
      List<Expr> idx = items(index.text.toString(), args, rest);
      // the list may be given without its tags, as element allows
      Elem list = c.child("list");
      int start = Integer.parseInt(list == null ? "0" : list.attrs.getOrDefault(START_INDEX, "0"));
      String rank = index.attrs.getOrDefault("rank", "any");
      FznVar i = ec.var(idx.get(0));
      if (rank.equals("any")) {
        FznVar e = m.var(ec.lin(Expr.op(max ? "max" : "min", xs.toArray(new Expr[0]))));
        m.constraint(
            "jacop_array_var_int_element_nonshifted("
                + i.name
                + ","
                + array(xs)
                + ","
                + e.name
                + ","
                + start
                + ")");
        if (cond != null) {
          post(e, cond);
        }
        return;
      }
      if (rank.equals("first")) {
        m.constraint(
            (max ? "jacop_maximum_arg_int(" : "jacop_minimum_arg_int(")
                + array(xs)
                + ","
                + i.name
                + ","
                + start
                + ")");
        if (cond != null) {
          FznVar e = m.var(ec.lin(Expr.op(max ? "max" : "min", xs.toArray(new Expr[0]))));
          post(e, cond);
        }
        return;
      }
      throw new XcspException("extremum with rank " + rank);
    }
    Lin e = ec.lin(Expr.op(max ? "max" : "min", xs.toArray(new Expr[0])));
    if (cond == null) {
      throw new XcspException(c.name + " without condition");
    }
    // max(xs) = v with v a variable: the variable is the result
    if (cond.op.equals("eq")
        && cond.operand.kind == Expr.Kind.VAR
        && !cond.operand.var.bool
        && xs.size() > 1) {
      ec.post(Expr.op("eq", cond.operand, Expr.op(max ? "max" : "min", xs.toArray(new Expr[0]))));
      return;
    }
    post(e, cond);
  }

  private void element(Elem c, List<Expr> args, int rest) {
    Elem value = c.child("value");
    Condition cond = condition(c, args, rest);
    Expr v = null;
    if (value != null) {
      List<Expr> vs = items(value.text.toString(), args, rest);
      v = vs.get(0);
    }
    Elem matrix = c.child("matrix");
    Elem index = c.child("index");
    if (matrix != null) {
      List<List<Expr>> rows = matrix(matrix, args, rest);
      List<Expr> idx = items(index.text.toString(), args, rest);
      int startRow = Integer.parseInt(matrix.attrs.getOrDefault("startRowIndex", "0"));
      int startCol = Integer.parseInt(matrix.attrs.getOrDefault("startColIndex", "0"));
      int cols = rows.get(0).size();
      List<Expr> flat = new ArrayList<>();
      for (List<Expr> row : rows) {
        flat.addAll(row);
      }
      // flat index (i - startRow) * cols + (j - startCol), with each index in its range
      FznVar i = ec.var(idx.get(0));
      FznVar j = ec.var(idx.get(1));
      m.restrict(i, Dom.range(startRow, (long) startRow + rows.size() - 1));
      m.restrict(j, Dom.range(startCol, (long) startCol + cols - 1));
      if (m.inconsistent) {
        // an index has no value in its range, and the domains of i and j were left as they were
        return;
      }
      if (allConstant(flat) && (long) i.dom.size() * j.dom.size() <= TABLE_ELEMENT_LIMIT) {
        // a constant matrix is a table on (i, j, value), domain consistent as MiniZinc posts it
        matrixTable(flat, cols, i, startRow, j, startCol, v, cond);
        return;
      }
      Lin f = new Lin();
      f.add(i, cols);
      f.add(j, 1);
      f.c = -(long) startRow * cols - startCol;
      elementPost(flat, m.var(f), 0, v, cond);
      return;
    }
    List<Expr> xs = mainList(c, args, rest);
    int start =
        Integer.parseInt(
            c.child("list") == null ? "0" : c.child("list").attrs.getOrDefault(START_INDEX, "0"));
    if (index == null) {
      // member: v is one of the items
      if (v == null) {
        throw new XcspException("element without index and value");
      }
      if (allConstant(xs)) {
        long[] vals = constants(xs);
        ec.post(Expr.op("in", v, Expr.op("set", xs.toArray(new Expr[0]))));
        if (vals.length == 0) {
          m.fail();
        }
        return;
      }
      // an item beyond JaCoP's range cannot be written: it is left out, which marks the domains
      // cut when v may take it
      List<Expr> items = new ArrayList<>();
      boolean constant = v.kind == Expr.Kind.INT;
      for (Expr x : xs) {
        if (constant && x.kind == Expr.Kind.INT) {
          if (x.value == v.value) {
            return; // the constant item is the value
          }
          // another constant is never the value
        } else if (x.kind == Expr.Kind.INT && (x.value < FznModel.MIN || x.value > FznModel.MAX)) {
          m.clipped |= v.kind != Expr.Kind.VAR || v.var.dom.contains(x.value);
        } else {
          items.add(x);
        }
      }
      if (items.isEmpty()) {
        m.fail();
        return;
      }
      long target = v.value;
      if (constant && (target < FznModel.MIN || target > FznModel.MAX)) {
        // a value beyond the range, which a variable item narrowed to the range cannot take
        m.clipped |=
            items.stream().anyMatch(x -> x.kind != Expr.Kind.VAR || x.var.dom.contains(target));
        m.fail();
        return;
      }
      m.constraint("jacop_member_int(" + array(items) + "," + ec.atom(v) + ")");
      return;
    }
    String rank = index.attrs.getOrDefault("rank", "any");
    if (!rank.equals("any")) {
      throw new XcspException("element with rank " + rank);
    }
    FznVar i = ec.var(items(index.text.toString(), args, rest).get(0));
    elementPost(xs, i, start, v, cond);
  }

  // the most cells of a constant matrix posted as a table
  private static final long TABLE_ELEMENT_LIMIT = 1_000_000;

  private void matrixTable(
      List<Expr> flat,
      int cols,
      FznVar i,
      int startRow,
      FznVar j,
      int startCol,
      Expr v,
      Condition cond) {
    long[] vals = constants(flat);
    FznVar result;
    boolean valueVar = v != null && v.kind == Expr.Kind.VAR && !v.var.bool;
    if (!valueVar && beyondRange(vals)) {
      // the value is a constant or a condition: a cell beyond JaCoP's range is decided here, the
      // cells of (i, j) meeting them making a table, or replaced by the end of the range
      if (decidedCells(vals, cols, i, startRow, j, startCol, v, cond)) {
        return;
      }
      for (int k = 0; k < vals.length; k++) {
        vals[k] = inRange(vals[k], v, cond);
      }
    }
    if (valueVar) {
      result = v.var;
    } else {
      long lo = Long.MAX_VALUE;
      long hi = Long.MIN_VALUE;
      for (long x : vals) {
        if (x != NO_CELL) {
          lo = Math.min(lo, x);
          hi = Math.max(hi, x);
        }
      }
      if (lo > hi) {
        m.fail();
        return;
      }
      result = m.aux(lo, hi);
    }
    int[] cells = new int[(int) (3 * i.dom.size() * j.dom.size())];
    int n = 0;
    for (long a : i.dom.values()) {
      for (long b : j.dom.values()) {
        long x = vals[(int) ((a - startRow) * cols + (b - startCol))];
        if (!result.dom.contains(x) || x == NO_CELL) {
          continue;
        }
        if (x < FznModel.MIN || x > FznModel.MAX) {
          // a value beyond JaCoP's range: its row is left out (it must not take the value of its
          // low 32 bits), which may lose a solution, so no unsatisfiability is claimed
          m.clipped = true;
        } else {
          cells[n++] = (int) a;
          cells[n++] = (int) b;
          cells[n++] = (int) x;
        }
      }
    }
    if (n == 0) {
      m.fail();
      return;
    }
    Table t = Table.of(java.util.Arrays.copyOf(cells, n), n, 3, false);
    List<Expr> scope = List.of(Expr.of(i), Expr.of(j), Expr.of(result));
    t = supported(scope, t);
    if (t == null) {
      return;
    }
    m.constraint("jacop_table_int(" + array(scope) + "," + tableParam(t, 0) + ")");
    if (v != null && result != v.var) {
      m.post("eq", ExprCompiler.diff(Lin.of(result), ec.lin(v)));
    }
    if (cond != null) {
      post(result, cond);
    }
  }

  // a cell left out of an element: beyond the range of every domain
  private static final long NO_CELL = Long.MIN_VALUE;

  private static boolean beyondRange(long[] vals) {
    for (long x : vals) {
      if (x < FznModel.MIN || x > FznModel.MAX) {
        return true;
      }
    }
    return false;
  }

  // a cell beyond JaCoP's range of an element whose value is a constant or a condition: kept when
  // it meets them for every value of their variables and so does the end of the range, which
  // takes its place; else left out (NO_CELL), with the domains marked cut unless it meets them
  // for no value (a cell that meets them for every value is a solution whatever the rest does)
  private long inRange(long x, Expr v, Condition cond) {
    if (x >= FznModel.MIN && x <= FznModel.MAX) {
      return x;
    }
    Boolean meets = meets(x, v, cond);
    long end = x > 0 ? FznModel.MAX : FznModel.MIN;
    if (Boolean.TRUE.equals(meets) && Boolean.TRUE.equals(meets(end, v, cond))) {
      return end;
    }
    if (!Boolean.FALSE.equals(meets)) {
      m.clipped = true;
    }
    return NO_CELL;
  }

  // when every cell of a constant matrix with a constant value or a condition meets them or not
  // for every value of their variables, the element is a table of the cells (i, j) that do
  private boolean decidedCells(
      long[] vals,
      int cols,
      FznVar i,
      int startRow,
      FznVar j,
      int startCol,
      Expr v,
      Condition cond) {
    int[] cells = new int[(int) (2 * i.dom.size() * j.dom.size())];
    int n = 0;
    for (long a : i.dom.values()) {
      for (long b : j.dom.values()) {
        Boolean meets = meets(vals[(int) ((a - startRow) * cols + (b - startCol))], v, cond);
        if (meets == null) {
          return false;
        }
        if (meets) {
          cells[n++] = (int) a;
          cells[n++] = (int) b;
        }
      }
    }
    if (n == 0) {
      m.fail();
      return true;
    }
    Table t = Table.of(java.util.Arrays.copyOf(cells, n), n, 2, false);
    List<Expr> scope = List.of(Expr.of(i), Expr.of(j));
    t = supported(scope, t);
    if (t != null) {
      m.constraint("jacop_table_int(" + array(scope) + "," + tableParam(t, 0) + ")");
    }
    return true;
  }

  // whether a constant x meets the value v (a constant or a variable) and the condition for every
  // value of their variables (TRUE), for none (FALSE), or depending on them (null)
  private static Boolean meets(long x, Expr v, Condition cond) {
    Boolean a = v == null ? Boolean.TRUE : compare("eq", x, v);
    Boolean b = Boolean.TRUE;
    if (cond != null) {
      b =
          cond.op.equals("in") || cond.op.equals("notin")
              ? member(cond.op.equals("in"), x, cond.operand)
              : compare(cond.op, x, cond.operand);
    }
    if (Boolean.FALSE.equals(a) || Boolean.FALSE.equals(b)) {
      return false;
    }
    return a == null || b == null ? null : Boolean.TRUE;
  }

  // x op w for every value w of the operand (TRUE), for none (FALSE), or depending on w (null)
  private static Boolean compare(String op, long x, Expr w) {
    Dom d;
    if (w.kind == Expr.Kind.INT) {
      d = Dom.value(w.value);
    } else if (w.kind == Expr.Kind.VAR) {
      d = w.var.dom;
    } else {
      return null;
    }
    if (d.isEmpty()) {
      return null;
    }
    switch (op) {
      case "eq", "ne" -> {
        boolean eq = op.equals("eq");
        if (!d.contains(x)) {
          return !eq;
        }
        return d.isSingleton() ? eq : null;
      }
      case "lt", "le", "gt", "ge" -> {
        // monotone in w: decided when it holds alike at both ends
        boolean atMin = order(op, x, d.min());
        return atMin == order(op, x, d.max()) ? atMin : null;
      }
      default -> {
        return null;
      }
    }
  }

  private static boolean order(String op, long x, long w) {
    return switch (op) {
      case "lt" -> x < w;
      case "le" -> x <= w;
      case "gt" -> x > w;
      default -> x >= w;
    };
  }

  // x in (or not in) a constant range or set
  private static Boolean member(boolean in, long x, Expr s) {
    boolean contains;
    if (s.kind == Expr.Kind.RANGE) {
      contains = s.value <= x && x <= s.value2;
    } else if (s.isOp("set")) {
      contains = false;
      for (Expr e : s.args) {
        if (e.kind != Expr.Kind.INT) {
          return null;
        }
        contains |= e.value == x;
      }
    } else {
      return null;
    }
    return in == contains;
  }

  private void elementPost(List<Expr> xs, FznVar i, int start, Expr v, Condition cond) {
    m.restrict(i, Dom.range(start, (long) start + xs.size() - 1));
    xs = entriesInRange(xs, i, start, v, cond);
    if (xs == null) {
      return;
    }
    FznVar result;
    if (v != null && v.kind == Expr.Kind.VAR && !v.var.bool) {
      result = v.var;
    } else {
      long lo = Long.MAX_VALUE;
      long hi = Long.MIN_VALUE;
      for (Expr x : xs) {
        Lin l = ec.lin(x);
        lo = Math.min(lo, l.min());
        hi = Math.max(hi, l.max());
      }
      result = m.aux(lo, hi);
      result.defined = true;
    }
    if (allConstant(xs)) {
      // array_int_element is 1-based: the index is shifted
      Lin shifted = Lin.of(i);
      shifted.c = 1L - start;
      FznVar s = m.var(shifted);
      m.constraint(
          "array_int_element(" + s.name + "," + array(xs) + "," + result.name + ")",
          result.introduced ? result : null);
    } else {
      m.constraint(
          "jacop_array_var_int_element_nonshifted("
              + i.name
              + ","
              + array(xs)
              + ","
              + result.name
              + ","
              + start
              + ")",
          result.introduced ? result : null);
    }
    if (v != null && result != v.var) {
      m.post("eq", ExprCompiler.diff(Lin.of(result), ec.lin(v)));
    }
    if (cond != null) {
      post(result, cond);
    }
  }

  // the entries of an element over xs at index i with those beyond JaCoP's range decided: with a
  // value or a condition decided for every entry of a constant list, the index is restricted to
  // the entries that meet them (null is returned); else an entry beyond the range that meets them
  // is replaced by the end of the range when that does too, and otherwise its index is left out
  // (the domains marked cut unless it meets them for no value)
  private List<Expr> entriesInRange(List<Expr> xs, FznVar i, long start, Expr v, Condition cond) {
    boolean beyond = false;
    for (Expr x : xs) {
      beyond |= x.kind == Expr.Kind.INT && (x.value < FznModel.MIN || x.value > FznModel.MAX);
    }
    if (!beyond) {
      return xs;
    }
    if (m.inconsistent) {
      // nothing to post, and the entries beyond the range cannot be written
      return null;
    }
    boolean valueVar = v != null && v.kind == Expr.Kind.VAR && !v.var.bool;
    if (allConstant(xs) && !valueVar) {
      Dom keep = Dom.EMPTY;
      boolean decided = true;
      for (int k = 0; k < xs.size() && decided; k++) {
        Boolean meets = meets(xs.get(k).value, v, cond);
        decided = meets != null;
        if (Boolean.TRUE.equals(meets)) {
          keep = keep.union(Dom.value(start + k));
        }
      }
      if (decided) {
        m.restrict(i, keep);
        return null;
      }
    }
    List<Expr> out = new ArrayList<>(xs);
    for (int k = 0; k < xs.size(); k++) {
      Expr x = xs.get(k);
      if (x.kind != Expr.Kind.INT || x.value >= FznModel.MIN && x.value <= FznModel.MAX) {
        continue;
      }
      long kept;
      if (valueVar) {
        // the value variable may take it only beyond the range JaCoP holds
        m.clipped |= v.var.dom.contains(x.value);
        kept = NO_CELL;
      } else {
        kept = inRange(x.value, v, cond);
      }
      if (kept == NO_CELL) {
        if (i.dom.contains(start + k)) {
          m.restrict(i, i.dom.minus(start + k));
        }
        out.set(k, Expr.of(0));
      } else {
        out.set(k, Expr.of(kept));
      }
    }
    return m.inconsistent ? null : out;
  }

  private void channel(Elem c, List<Expr> args, int rest) {
    List<Elem> lists = c.all("list");
    if (lists.isEmpty()) {
      List<Expr> xs = mainList(c, args, rest);
      inverse(xs, 0, xs, 0);
      return;
    }
    List<Expr> x = items(lists.get(0).text.toString(), args, rest);
    int sx = Integer.parseInt(lists.get(0).attrs.getOrDefault(START_INDEX, "0"));
    Elem value = c.child("value");
    if (value != null) {
      // x[i] = 1 iff v = i (x 0/1)
      Expr v = items(value.text.toString(), args, rest).get(0);
      FznVar vv = ec.var(v);
      m.restrict(vv, Dom.range(sx, (long) sx + x.size() - 1));
      List<String> bs = new ArrayList<>();
      for (Expr b : x) {
        bs.add(m.boolAtom(ec.lit(b)));
      }
      m.constraint(
          "jacop_channel("
              + vv.name
              + ","
              + FznModel.list(bs)
              + ","
              + sx
              + ".."
              + (sx + x.size() - 1)
              + ")");
      return;
    }
    if (lists.size() == 1) {
      inverse(x, sx, x, sx);
      return;
    }
    List<Expr> y = items(lists.get(1).text.toString(), args, rest);
    int sy = Integer.parseInt(lists.get(1).attrs.getOrDefault(START_INDEX, "0"));
    if (x.size() == y.size()) {
      inverse(x, sx, y, sy);
      return;
    }
    // x[i] = j -> y[j] = i, with x shorter than y
    for (int i = 0; i < x.size(); i++) {
      FznVar xi = ec.var(x.get(i));
      elementPost(y, xi, sy, Expr.of((long) i + sx), null);
    }
  }

  private void inverse(List<Expr> x, int sx, List<Expr> y, int sy) {
    for (Expr e : x) {
      m.restrict(ec.var(e), Dom.range(sy, (long) sy + y.size() - 1));
    }
    for (Expr e : y) {
      m.restrict(ec.var(e), Dom.range(sx, (long) sx + x.size() - 1));
    }
    m.constraint("jacop_assignment(" + array(x) + "," + array(y) + "," + sx + "," + sy + ")");
  }

  private List<List<Expr>> tuples(Elem e, List<Expr> args, int rest) {
    String t = e.trimmed();
    List<List<Expr>> rows = new ArrayList<>();
    if (!t.startsWith("(")) {
      for (Expr x : items(t, args, rest)) {
        rows.add(List.of(x));
      }
      return rows;
    }
    int i = 0;
    while (i < t.length()) {
      int open = t.indexOf('(', i);
      if (open < 0) {
        break;
      }
      int depth = 0;
      int close = open;
      for (; close < t.length(); close++) {
        char ch = t.charAt(close);
        if (ch == '(') {
          depth++;
        } else if (ch == ')') {
          depth--;
          if (depth == 0) {
            break;
          }
        }
      }
      rows.add(splitTuple(t.substring(open + 1, close), args, rest));
      i = close + 1;
    }
    return rows;
  }

  private List<Expr> splitTuple(String s, List<Expr> args, int rest) {
    List<Expr> out = new ArrayList<>();
    int depth = 0;
    int start = 0;
    for (int i = 0; i <= s.length(); i++) {
      char ch = i < s.length() ? s.charAt(i) : ',';
      if (ch == '(') {
        depth++;
      } else if (ch == ')') {
        depth--;
      } else if (ch == ',' && depth == 0) {
        out.addAll(items(s.substring(start, i), args, rest));
        start = i + 1;
      }
    }
    return out;
  }

  private void noOverlap(Elem c, List<Expr> args, int rest) {
    boolean zeroIgnored = !"false".equals(c.attrs.getOrDefault("zeroIgnored", "true"));
    List<List<Expr>> origins = tuples(c.child("origins"), args, rest);
    List<List<Expr>> lengths = tuples(c.child("lengths"), args, rest);
    int k = origins.get(0).size();
    int n = origins.size();
    if (k == 1) {
      List<Expr> s = new ArrayList<>();
      List<Expr> d = new ArrayList<>();
      long minLength = Long.MAX_VALUE;
      for (int i = 0; i < n; i++) {
        s.add(origins.get(i).get(0));
        d.add(lengths.get(i).get(0));
        minLength = Math.min(minLength, ec.lin(lengths.get(i).get(0)).min());
      }
      if (minLength < 0) {
        throw new XcspException("noOverlap with negative lengths");
      }
      List<Expr> ones = new ArrayList<>();
      List<Expr> zeros = new ArrayList<>();
      for (int i = 0; i < n; i++) {
        ones.add(Expr.of(1));
        zeros.add(Expr.of(0));
      }
      if (zeroIgnored || minLength > 0) {
        m.constraint("jacop_cumulative(" + array(s) + "," + array(d) + "," + array(ones) + ",1)");
      } else {
        m.constraint(
            "jacop_diff2_strict("
                + array(s)
                + ","
                + array(zeros)
                + ","
                + array(d)
                + ","
                + array(ones)
                + ")");
      }
      return;
    }
    if (k == 2) {
      List<Expr> x = new ArrayList<>();
      List<Expr> y = new ArrayList<>();
      List<Expr> dx = new ArrayList<>();
      List<Expr> dy = new ArrayList<>();
      for (int i = 0; i < n; i++) {
        x.add(origins.get(i).get(0));
        y.add(origins.get(i).get(1));
        dx.add(lengths.get(i).get(0));
        dy.add(lengths.get(i).get(1));
      }
      m.constraint(
          (zeroIgnored ? "jacop_list_diff2(" : "jacop_diff2_strict(")
              + array(x)
              + ","
              + array(y)
              + ","
              + array(dx)
              + ","
              + array(dy)
              + ")");
      return;
    }
    List<Expr> pos = new ArrayList<>();
    List<Expr> size = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      pos.addAll(origins.get(i));
      size.addAll(lengths.get(i));
    }
    m.constraint(
        "jacop_diffn_k(" + array(pos) + "," + array(size) + "," + k + "," + (!zeroIgnored) + ")");
  }

  private void cumulative(Elem c, List<Expr> args, int rest) {
    if (c.child("machines") != null) {
      throw new XcspException("cumulative with machines");
    }
    List<Expr> s = list(c, "origins", args, rest);
    List<Expr> d = list(c, "lengths", args, rest);
    List<Expr> h = list(c, "heights", args, rest);
    List<Expr> ends = list(c, "ends", args, rest);
    Condition cond = condition(c, args, rest);
    if (cond == null) {
      throw new XcspException("cumulative without condition");
    }
    // a negative height lowers the load of the tasks it overlaps, which jacop_cumulative does not
    // take
    for (Expr x : h) {
      if (ec.lin(x).min() < 0) {
        throw new XcspException("cumulative with negative heights");
      }
    }
    if (ends != null) {
      for (int i = 0; i < s.size(); i++) {
        ec.post(Expr.op("eq", Expr.op("add", s.get(i), d.get(i)), ends.get(i)));
      }
    }
    String cap;
    switch (cond.op) {
      case "le" -> cap = ec.atom(cond.operand);
      case "lt" -> cap = m.intAtom(ExprCompiler.diff(ec.lin(cond.operand), Lin.constant(1)));
      default -> throw new XcspException("cumulative with condition " + cond.op);
    }
    // the load is 0 at a time no task covers, so the condition holds for 0: a capacity of at least
    // 0
    m.post(
        "ge", ExprCompiler.diff(ec.lin(cond.operand), Lin.constant(cond.op.equals("lt") ? 1 : 0)));
    m.constraint(
        "jacop_cumulative(" + array(s) + "," + array(d) + "," + array(h) + "," + cap + ")");
  }

  private void circuit(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    Elem l = c.child("list");
    int start = Integer.parseInt(l == null ? "0" : l.attrs.getOrDefault(START_INDEX, "0"));
    List<Expr> size = list(c, "size", args, rest);
    int n = xs.size();
    List<FznVar> vs = new ArrayList<>();
    for (Expr x : xs) {
      FznVar v = ec.var(x);
      m.restrict(v, Dom.range(start, (long) start + n - 1));
      vs.add(v);
    }
    // subcircuit with 1-based successors
    List<String> shifted = new ArrayList<>();
    for (FznVar v : vs) {
      Lin s = Lin.of(v);
      s.c = 1L - start;
      shifted.add(m.intAtom(s));
    }
    m.constraint("jacop_subcircuit(" + FznModel.list(shifted) + ")");
    // the number of non-loops: at least 2 (XCSP3 circuit has at least one cycle), and the size
    Lin loops = new Lin();
    for (int i = 0; i < n; i++) {
      loops.add(m.lin(m.valueLit(vs.get(i), (long) i + start).not()), 1);
    }
    m.post("ge", ExprCompiler.diff(loops, Lin.constant(2)));
    if (size != null) {
      m.post("eq", ExprCompiler.diff(loops, ec.lin(size.get(0))));
    }
  }

  /** A transition (from, value, to) of an automaton or MDD. */
  record Transition(String from, long value, String to) {}

  private List<Transition> transitions(Elem c) {
    String t = c.child("transitions").trimmed();
    List<Transition> out = new ArrayList<>();
    int i = 0;
    while (i < t.length()) {
      int open = t.indexOf('(', i);
      if (open < 0) {
        break;
      }
      int close = t.indexOf(')', open);
      String[] p = t.substring(open + 1, close).split(",");
      String v = p[1].trim();
      Integer sym = symbols.get(v);
      out.add(new Transition(p[0].trim(), sym != null ? sym : bound(v), p[2].trim()));
      i = close + 1;
    }
    return out;
  }

  private void mdd(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    Elem key = c.child("transitions");
    String[] params = mddCache.get(key);
    if (params == null) {
      List<Transition> ts = cachedTransitions(c);
      // a label beyond JaCoP's range cannot be written: it is left out, which marks the domains
      // cut when a variable may take it
      Dom beyond = Dom.EMPTY;
      for (Transition t : ts) {
        if (t.value < FznModel.MIN || t.value > FznModel.MAX) {
          beyond = beyond.union(Dom.value(t.value));
        }
      }
      mddBeyond.put(key, beyond);
      params = mddParams(key, ts);
      mddCache.put(key, params);
      transitionCache.remove(key);
    }
    checkMddDepth(key, xs);
    Dom beyond = mddBeyond.get(key);
    for (Expr x : xs) {
      if (x.kind == Expr.Kind.INT && (x.value < FznModel.MIN || x.value > FznModel.MAX)) {
        // a constant beyond the range cannot be written and meets no label written: no path is
        // left, while one with a label left out may be
        m.clipped |= beyond.contains(x.value);
        m.fail();
        return;
      }
    }
    for (Expr x : xs) {
      if (beyond.isEmpty()) {
        break;
      }
      if (x.kind == Expr.Kind.INT) {
        m.clipped |= beyond.contains(x.value);
      } else if (x.kind == Expr.Kind.VAR) {
        m.clipped |= !ec.var(x).dom.intersect(beyond).isEmpty();
      } else {
        m.clipped = true;
      }
    }
    if (params.length == 0) {
      // every label beyond the range: no path is left
      m.fail();
      return;
    }
    m.constraint(
        "jacop_mdd("
            + array(xs)
            + ","
            + params[0]
            + ","
            + params[1]
            + ","
            + params[2]
            + ","
            + params[3]
            + ")");
  }

  private String[] mddParams(Elem key, List<Transition> ts) {
    // nodes: root has no incoming arc, the terminal no outgoing one
    final Map<String, Integer> number = new LinkedHashMap<>();
    Map<String, List<Transition>> out = new HashMap<>();
    Set<String> hasIn = new java.util.HashSet<>();
    for (Transition t : ts) {
      out.computeIfAbsent(t.from, k -> new ArrayList<>()).add(t);
      out.computeIfAbsent(t.to, k -> new ArrayList<>());
      hasIn.add(t.to);
    }
    String root = null;
    String terminal = null;
    for (String s : out.keySet()) {
      if (!hasIn.contains(s)) {
        if (root != null) {
          throw new XcspException("mdd with several roots");
        }
        root = s;
      }
      if (out.get(s).isEmpty()) {
        if (terminal != null) {
          throw new XcspException("mdd with several terminals");
        }
        terminal = s;
      }
    }
    // breadth-first from the root: levels, nodes numbered 1..N, terminal 0
    Map<String, Integer> level = new HashMap<>();
    List<String> order = new ArrayList<>();
    level.put(root, 1);
    order.add(root);
    for (int k = 0; k < order.size(); k++) {
      String s = order.get(k);
      for (Transition t : out.get(s)) {
        if (!level.containsKey(t.to)) {
          level.put(t.to, level.get(s) + 1);
          order.add(t.to);
        }
      }
    }
    mddDepth.put(key, layeredDepth(ts, level, terminal));
    order.remove(terminal);
    for (int k = 0; k < order.size(); k++) {
      number.put(order.get(k), k + 1);
    }
    number.put(terminal, 0);
    String[] params;
    {
      // edges grouped by (from, to) with their value sets
      Map<Long, List<Long>> edges = new java.util.TreeMap<>();
      for (Transition t : ts) {
        long k = ((long) number.get(t.from) << 32) | number.get(t.to);
        edges.computeIfAbsent(k, z -> new ArrayList<>()).add(t.value);
      }
      long[] lv = new long[order.size()];
      for (int k = 0; k < order.size(); k++) {
        lv[k] = level.get(order.get(k));
      }
      StringBuilder from = new StringBuilder("[");
      StringBuilder to = new StringBuilder("[");
      StringBuilder label = new StringBuilder("[");
      boolean first = true;
      int kept = 0;
      for (Map.Entry<Long, List<Long>> e : edges.entrySet()) {
        // labels beyond JaCoP's range left out (mdd marks the domains cut), and with them an edge
        // that has no label left
        long[] v =
            e.getValue().stream()
                .mapToLong(Long::longValue)
                .filter(x -> x >= FznModel.MIN && x <= FznModel.MAX)
                .toArray();
        if (v.length == 0) {
          continue;
        }
        if (!first) {
          from.append(',');
          to.append(',');
          label.append(',');
        }
        first = false;
        kept++;
        from.append(e.getKey() >>> 32);
        to.append(e.getKey() & 0xffffffffL);
        label.append(Dom.of(v, v.length).toFzn());
      }
      if (kept == 0) {
        return new String[0];
      }
      params =
          new String[] {
            m.paramName("MDDlevel"),
            m.paramName("MDDfrom"),
            m.paramName("MDDlabel"),
            m.paramName("MDDto")
          };
      try {
        Writer w = m.params();
        w.write("array [1.." + lv.length + "] of int: " + params[0] + " = " + ints(lv) + ";\n");
        w.write("array [1.." + kept + "] of int: " + params[1] + " = " + from + "];\n");
        w.write("array [1.." + kept + "] of set of int: " + params[2] + " = " + label + "];\n");
        w.write("array [1.." + kept + "] of int: " + params[3] + " = " + to + "];\n");
      } catch (IOException e) {
        throw new UncheckedIOException(e);
      }
    }
    return params;
  }

  // as the reader's other checks of the diagram: ExtensionalSupportMdd would reject it later
  private void checkMddDepth(Elem key, List<Expr> xs) {
    if (mddDepth.get(key) != xs.size()) {
      throw new XcspException("mdd whose paths are not as long as its list");
    }
  }

  // the length of every path of a layered mdd: each transition goes down one level from the root
  private static int layeredDepth(
      List<Transition> ts, Map<String, Integer> level, String terminal) {
    for (Transition t : ts) {
      Integer from = level.get(t.from);
      if (from == null || level.get(t.to) != from + 1) {
        throw new XcspException("mdd with paths of different lengths");
      }
    }
    return level.get(terminal) - 1;
  }

  private final Map<Elem, List<Transition>> transitionCache = new java.util.IdentityHashMap<>();
  private final Map<Elem, String[]> mddCache = new java.util.IdentityHashMap<>();
  private final Map<Elem, Dom> mddBeyond = new java.util.IdentityHashMap<>();
  private final Map<Elem, Integer> mddDepth = new java.util.IdentityHashMap<>();

  private List<Transition> cachedTransitions(Elem c) {
    return transitionCache.computeIfAbsent(c.child("transitions"), k -> transitions(c));
  }

  private void regular(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    List<Transition> ts = cachedTransitions(c);
    String start = c.child("start").trimmed();
    String[] finals = c.child("final").trimmed().split("\\s+");
    Map<String, Integer> states = new LinkedHashMap<>();
    for (Transition t : ts) {
      states.putIfAbsent(t.from, states.size() + 1);
      states.putIfAbsent(t.to, states.size() + 1);
    }
    states.putIfAbsent(start, states.size() + 1);
    for (String f : finals) {
      if (!f.isEmpty()) {
        states.putIfAbsent(f, states.size() + 1);
      }
    }
    // a transition on a value no variable of the list takes is dead, and one beyond JaCoP's range
    // cannot be written: both are left out, the latter marking the domains cut when a variable
    // may take it
    Dom reach = Dom.EMPTY;
    boolean known = true;
    for (Expr x : xs) {
      if (x.kind == Expr.Kind.INT) {
        reach = reach.union(Dom.value(x.value));
      } else if (x.kind == Expr.Kind.VAR) {
        reach = reach.union(ec.var(x).dom);
      } else {
        known = false;
      }
    }
    List<Transition> live = new ArrayList<>();
    for (Transition t : ts) {
      boolean taken = !known || reach.contains(t.value);
      if (taken && (t.value < FznModel.MIN || t.value > FznModel.MAX)) {
        m.clipped = true;
      } else if (taken) {
        live.add(t);
      }
    }
    ts = live;
    // so a variable of the list takes one of the labels left, in JaCoP's range (a value beyond it
    // has no transition left, and was cut above when a variable may take it)
    long[] left = new long[ts.size()];
    for (int k = 0; k < left.length; k++) {
      left[k] = ts.get(k).value;
    }
    for (Expr x : xs) {
      if (x.kind == Expr.Kind.VAR) {
        m.restrict(ec.var(x), Dom.range(FznModel.MIN, FznModel.MAX));
        m.restrict(ec.var(x), Dom.of(left, left.length));
      }
    }
    long lo = Long.MAX_VALUE;
    long hi = Long.MIN_VALUE;
    for (Transition t : ts) {
      lo = Math.min(lo, t.value);
      hi = Math.max(hi, t.value);
    }
    if (lo > hi) {
      // no transition: only the empty word, accepted when the start is final
      if (!xs.isEmpty() || !Arrays.asList(finals).contains(start)) {
        m.fail();
      }
      return;
    }
    // a value without a transition is accepted by no state: the table spans the labels only, not
    // the domains, which may be as wide as the long range
    for (Expr x : xs) {
      Lin l = ec.lin(x);
      m.post("le", ExprCompiler.diff(Lin.constant(lo), l));
      m.post("le", ExprCompiler.diff(l, Lin.constant(hi)));
    }
    int q = states.size();
    // labels spread too widely for a table over their range are renumbered 1..n in order, with
    // x = labels[y] linking each variable to its number
    Map<Long, Long> code = null;
    java.util.TreeSet<Long> labels = new java.util.TreeSet<>();
    for (Transition t : ts) {
      labels.add(t.value);
    }
    // or when the table would be large and mostly empty
    if (hi - lo < 0
        || hi - lo >= 50_000_000L / q
        || (hi - lo + 1) * q > 1_000_000L && labels.size() < (hi - lo + 1) / 16) {
      if (labels.size() >= 50_000_000L / q) {
        throw new XcspException("regular automaton too large");
      }
      code = new HashMap<>();
      long[] values = new long[labels.size()];
      for (long v : labels) {
        values[code.size()] = v;
        code.put(v, code.size() + 1L);
      }
      List<Expr> ys = new ArrayList<>();
      for (Expr x : xs) {
        FznVar y = m.aux(1, values.length);
        m.constraint("array_int_element(" + y.name + "," + ints(values) + "," + ec.atom(x) + ")");
        ys.add(Expr.of(y));
      }
      xs = ys;
      lo = 1;
      hi = values.length;
    }
    Map<Long, List<Integer>> targets = new HashMap<>();
    boolean nfa = false;
    for (Transition t : ts) {
      long value = code == null ? t.value : code.get(t.value);
      long k = (long) states.get(t.from) * (hi - lo + 1) + (value - lo);
      List<Integer> l = targets.computeIfAbsent(k, z -> new ArrayList<>());
      int to = states.get(t.to);
      if (!l.contains(to)) {
        l.add(to);
      }
      nfa |= l.size() > 1;
    }
    StringBuilder f = new StringBuilder("{");
    boolean first = true;
    for (String s : finals) {
      if (s.isEmpty()) {
        continue;
      }
      if (!first) {
        f.append(',');
      }
      first = false;
      f.append(states.get(s));
    }
    f.append('}');
    StringBuilder d = new StringBuilder("[");
    first = true;
    for (int s = 1; s <= q; s++) {
      for (long v = lo; v <= hi; v++) {
        if (!first) {
          d.append(',');
        }
        first = false;
        List<Integer> l = targets.get((long) s * (hi - lo + 1) + (v - lo));
        if (nfa) {
          d.append('{');
          if (l != null) {
            for (int k = 0; k < l.size(); k++) {
              if (k > 0) {
                d.append(',');
              }
              d.append(l.get(k));
            }
          }
          d.append('}');
        } else {
          d.append(l == null ? 0 : l.get(0));
        }
      }
    }
    d.append(']');
    String name = m.paramName("REG");
    try {
      m.params()
          .write(
              "array [1.."
                  + (q * (hi - lo + 1))
                  + "] of "
                  + (nfa ? "set of int" : "int")
                  + ": "
                  + name
                  + " = "
                  + d
                  + ";\n");
    } catch (IOException e) {
      throw new UncheckedIOException(e);
    }
    if (nfa) {
      m.constraint(
          "jacop_regular_nfa("
              + array(xs)
              + ","
              + q
              + ","
              + lo
              + ".."
              + hi
              + ","
              + name
              + ","
              + states.get(start)
              + ","
              + f
              + ",1,"
              + lo
              + ","
              + (hi - lo + 1)
              + ")");
    } else {
      m.constraint(
          "jacop_regular("
              + array(xs)
              + ","
              + q
              + ","
              + (hi - lo + 1)
              + ","
              + name
              + ","
              + states.get(start)
              + ","
              + f
              + ","
              + lo
              + ")");
    }
  }

  private void instantiation(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    List<Expr> vs = list(c, "values", args, rest);
    for (int i = 0; i < xs.size(); i++) {
      ec.post(Expr.op("eq", xs.get(i), vs.get(i)));
    }
  }

  private void precedence(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    List<Expr> vs = list(c, "values", args, rest);
    boolean covered =
        "true".equals(c.child("values") == null ? null : c.child("values").attr("covered"))
            || "true".equals(c.attr("covered"));
    long[] v;
    if (vs == null) {
      Dom all = Dom.EMPTY;
      for (Expr x : xs) {
        all = all.union(ec.var(x).dom);
      }
      v = all.values();
    } else {
      v = constants(vs);
    }
    m.constraint("jacop_value_precede_chain_int(" + ints(v) + "," + array(xs) + ")");
    if (covered && v.length > 0) {
      List<Lit> any = new ArrayList<>();
      for (Expr x : xs) {
        any.add(ec.lit(Expr.op("eq", x, Expr.of(v[v.length - 1]))));
      }
      m.clause(any);
    }
  }

  // the most bins of a binPacking with a single condition given a load each
  private static final long BIN_LIMIT = 100_000;

  private void binPacking(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    long[] sizes = constants(list(c, "sizes", args, rest));
    Condition cond = condition(c, args, rest);
    List<Expr> limits = list(c, "limits", args, rest);
    List<Expr> loads = list(c, "loads", args, rest);
    long lo = Long.MAX_VALUE;
    long hi = Long.MIN_VALUE;
    for (Expr x : xs) {
      FznVar v = ec.var(x);
      lo = Math.min(lo, v.min());
      hi = Math.max(hi, v.max());
    }
    long total = 0;
    // the bin packing constraints and the loads 0..total take no negative size
    boolean negative = false;
    for (long s : sizes) {
      total += s;
      negative |= s < 0;
    }
    // XCSP3-core (SolutionChecker): limits and loads are conditions on the bins 0..k-1, and an
    // item may go to any other bin of its domain, which no condition constrains
    if (loads != null) {
      if (negative || lo < 0 || hi > loads.size() - 1L) {
        for (int b = 0; b < loads.size(); b++) {
          m.post("eq", ExprCompiler.diff(binLoad(xs, sizes, b), ec.lin(loads.get(b))));
        }
        return;
      }
      m.constraint(BIN_PACKING + array(xs) + "," + array(loads) + "," + ints(sizes) + ",0)");
      return;
    }
    Elem conditions = c.child("conditions");
    if (conditions != null) {
      // one condition per bin start..start+m-1, on its load
      long start = Long.parseLong(conditions.attrs.getOrDefault(START_INDEX, "0").trim());
      List<Condition> conds = new ArrayList<>();
      String t = conditions.trimmed();
      for (int open = t.indexOf('('); open >= 0; open = t.indexOf('(', open + 1)) {
        conds.add(condition(t.substring(open, t.indexOf(')', open) + 1), args, rest));
      }
      // XCSP3-core: the conditions hold on the bins start..start+m-1, and an item may go to any
      // other bin of its domain, which no condition constrains
      if (negative || lo < start || hi > start + conds.size() - 1L) {
        for (int b = 0; b < conds.size(); b++) {
          post(binLoad(xs, sizes, start + b), conds.get(b));
        }
        return;
      }
      List<Expr> load = new ArrayList<>();
      for (int b = 0; b < conds.size(); b++) {
        load.add(Expr.of(m.aux(0, total)));
      }
      m.constraint(
          BIN_PACKING + array(xs) + "," + array(load) + "," + ints(sizes) + "," + start + ")");
      for (int b = 0; b < conds.size(); b++) {
        post(ec.lin(load.get(b)), conds.get(b));
      }
      return;
    }
    if (limits != null) {
      if (negative || lo < 0 || hi > limits.size() - 1L) {
        for (int b = 0; b < limits.size(); b++) {
          m.post("le", ExprCompiler.diff(binLoad(xs, sizes, b), ec.lin(limits.get(b))));
        }
        return;
      }
      if (allConstant(limits)) {
        m.constraint(
            "jacop_bin_packing_capacity("
                + array(xs)
                + ","
                + ints(constants(limits))
                + ","
                + ints(sizes)
                + ",0)");
        return;
      }
      List<Expr> load = new ArrayList<>();
      for (int b = 0; b < limits.size(); b++) {
        FznVar l = m.aux(0, total);
        load.add(Expr.of(l));
        m.post("le", ExprCompiler.diff(Lin.of(l), ec.lin(limits.get(b))));
      }
      m.constraint(BIN_PACKING + array(xs) + "," + array(load) + "," + ints(sizes) + ",0)");
      return;
    }
    // the bins the items may take: a bin per value of the span is made only when they fill it
    Dom bins = Dom.EMPTY;
    for (Expr x : xs) {
      bins = bins.union(ec.var(x).dom);
    }
    boolean sparse = hi - lo >= 0 && bins.size() < (hi - lo + 1) / 16;
    if (!xs.isEmpty()
        && !negative
        && (hi - lo < 0 || hi - lo >= BIN_LIMIT || sparse)
        && bins.size() <= xs.size()
        && bins.min() >= FznModel.MIN
        && bins.max() <= FznModel.MAX) {
      // few bins over a wide span: the condition holds on the load of each bin that receives an
      // item, the sum of the sizes of the items placed in it
      for (long b : bins.values()) {
        List<Lit> used = new ArrayList<>();
        for (Expr x : xs) {
          used.add(ec.lit(Expr.op("eq", x, Expr.of(b))));
        }
        m.clause(List.of(m.or(used).not(), condLit(binLoad(xs, sizes, b), cond)));
      }
      return;
    }
    if (xs.isEmpty() || hi - lo < 0 || hi - lo >= BIN_LIMIT || sparse || negative) {
      // too many bins for a load each, or negative sizes: the condition holds on the load of the
      // bin of each item, the sum of the sizes of the items placed with it
      for (int i = 0; i < xs.size(); i++) {
        Lin l = Lin.constant(sizes[i]);
        for (int j = 0; j < xs.size(); j++) {
          if (j != i && sizes[j] != 0) {
            l.add(m.lin(ec.lit(Expr.op("eq", xs.get(j), xs.get(i)))), sizes[j]);
          }
        }
        post(l, cond);
      }
      return;
    }
    if (cond.op.equals("le") || cond.op.equals("lt")) {
      if (cond.operand.kind == Expr.Kind.INT) {
        long cap = cond.operand.value - (cond.op.equals("lt") ? 1 : 0);
        long[] caps = new long[(int) (hi - lo + 1)];
        java.util.Arrays.fill(caps, cap);
        m.constraint(
            "jacop_bin_packing_capacity("
                + array(xs)
                + ","
                + ints(caps)
                + ","
                + ints(sizes)
                + ","
                + lo
                + ")");
        return;
      }
    }
    // the condition holds on each bin that receives an item
    List<Expr> load = new ArrayList<>();
    for (long b = lo; b <= hi; b++) {
      load.add(Expr.of(m.aux(0, total)));
    }
    m.constraint(BIN_PACKING + array(xs) + "," + array(load) + "," + ints(sizes) + "," + lo + ")");
    for (long b = lo; b <= hi; b++) {
      List<Lit> used = new ArrayList<>();
      for (Expr x : xs) {
        used.add(ec.lit(Expr.op("eq", x, Expr.of(b))));
      }
      Lit u = m.or(used);
      Lit ok = condLit(ec.lin(load.get((int) (b - lo))), cond);
      m.clause(List.of(u.not(), ok));
    }
  }

  // the load of bin b, the sum of the sizes of the items placed in it
  private Lin binLoad(List<Expr> xs, long[] sizes, long b) {
    Lin l = new Lin();
    for (int i = 0; i < xs.size(); i++) {
      if (sizes[i] != 0) {
        l.add(m.lin(ec.lit(Expr.op("eq", xs.get(i), Expr.of(b)))), sizes[i]);
      }
    }
    return l;
  }

  private Lit condLit(Lin value, Condition c) {
    if (c.op.equals("in") || c.op.equals("notin")) {
      return ec.lit(Expr.op(c.op, Expr.of(m.var(value)), c.operand));
    }
    return m.lit(c.op, ExprCompiler.diff(value, ec.lin(c.operand)));
  }

  private void knapsack(Elem c, List<Expr> args, int rest) {
    List<Expr> xs = mainList(c, args, rest);
    long[] w = constants(list(c, "weights", args, rest));
    long[] p = constants(list(c, "profits", args, rest));
    List<Elem> conds = c.all("condition");
    Elem limit = c.child("limit");
    Lin weight = new Lin();
    Lin profit = new Lin();
    for (int i = 0; i < xs.size(); i++) {
      weight.add(ec.lin(xs.get(i)), w[i]);
      profit.add(ec.lin(xs.get(i)), p[i]);
    }
    if (limit != null) {
      // XCSP3-core 3.2: <limit> bounds the weight, the condition is on the profit
      m.post(
          "le", ExprCompiler.diff(weight, ec.lin(items(limit.text.toString(), args, rest).get(0))));
      post(profit, condition(conds.get(0).trimmed(), args, rest));
      return;
    }
    if (conds.size() == 2) {
      post(weight, condition(conds.get(0).trimmed(), args, rest));
      post(profit, condition(conds.get(1).trimmed(), args, rest));
      return;
    }
    throw new XcspException("knapsack without limit or two conditions");
  }

  private void slide(Elem c) {
    boolean circular = "true".equals(c.attr("circular"));
    List<Elem> lists = c.all("list");
    Elem template = null;
    for (Elem e : c.children) {
      if (!e.name.equals("list")) {
        template = e;
      }
    }
    List<List<Expr>> ls = new ArrayList<>();
    int[] offsets = new int[lists.size()];
    int[] collects = new int[lists.size()];
    for (int i = 0; i < lists.size(); i++) {
      ls.add(items(lists.get(i).text.toString(), null, 0));
      offsets[i] = Integer.parseInt(lists.get(i).attrs.getOrDefault("offset", "1"));
      collects[i] = Integer.parseInt(lists.get(i).attrs.getOrDefault("collect", "1"));
      if (offsets[i] < 1 || collects[i] < 1) {
        throw new XcspException("slide with an offset or a collect below 1");
      }
    }
    if (lists.size() == 1 && lists.get(0).attr("collect") == null) {
      // without a collect, a window holds the parameters of the template
      collects[0] = maxParameter(template) + 1;
    }
    int[] idx = new int[lists.size()];
    while (true) {
      if (!circular && idx[0] + collects[0] > ls.get(0).size()) {
        break;
      }
      boolean last = idx[0] + offsets[0] >= ls.get(0).size();
      List<Expr> scope = new ArrayList<>();
      for (int i = 0; i < lists.size(); i++) {
        for (int j = 0; j < collects[i]; j++) {
          scope.add(ls.get(i).get((idx[i] + j) % ls.get(i).size()));
        }
        idx[i] += offsets[i];
      }
      post(template, scope, maxParameter(template) + 1);
      if (last) {
        break;
      }
    }
  }

  // ------------------------------------------------------------------ objectives

  private void objectives(XMLStreamReader r) throws XMLStreamException {
    while (true) {
      int ev = r.next();
      if (ev == XMLStreamConstants.END_ELEMENT) {
        return;
      }
      if (ev != XMLStreamConstants.START_ELEMENT) {
        continue;
      }
      Elem e = elem(r);
      if (objective != null) {
        throw new XcspException("several objectives");
      }
      optimization = true;
      minimize = e.name.equals("minimize");
      String t = e.attrs.getOrDefault("type", "expression");
      Lin value;
      if (t.equals("expression")) {
        List<Expr> es = items(e.text.toString(), null, 0);
        if (es.size() != 1) {
          throw new XcspException("objective expression expected");
        }
        value = ec.lin(es.get(0));
      } else {
        List<Expr> xs = mainList(e, null, 0);
        List<Expr> coeffs = list(e, "coeffs", null, 0);
        // every type takes the terms c_i x_i
        List<Expr> terms = new ArrayList<>();
        for (int i = 0; i < xs.size(); i++) {
          terms.add(coeffs == null ? xs.get(i) : Expr.op("mul", coeffs.get(i), xs.get(i)));
        }
        switch (t) {
          case "sum" -> value = sumOf(xs, coeffs);
          case "maximum", "minimum" ->
              value =
                  ec.lin(Expr.op(t.equals("maximum") ? "max" : "min", terms.toArray(new Expr[0])));
          case "nValues" -> value = nValuesOf(terms, null);
          case "product" -> value = ec.lin(Expr.op("mul", terms.toArray(new Expr[0])));
          default -> throw new XcspException("objective of type " + t);
        }
      }
      objective = m.var(value);
    }
  }
}
