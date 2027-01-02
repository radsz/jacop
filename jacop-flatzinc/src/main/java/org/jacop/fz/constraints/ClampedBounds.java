/*
 * ClampedBounds.java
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
 * that modified versions of this work be marked in reasonable ways as
 * different from the original version. This supplement of the license
 * terms is in accordance with Section 7 of GNU Affero General Public
 * License version 3.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.fz.constraints;

import java.math.BigDecimal;
import java.math.MathContext;
import java.math.RoundingMode;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.floats.core.FloatVar;
import org.jacop.fz.ASTConstElem;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.ASTSetLiteral;
import org.jacop.fz.Node;
import org.jacop.fz.SimpleNode;
import org.jacop.set.core.SetVar;

/**
 * Decides whether narrowing declared domains to JaCoP's integer range cut off no solution that
 * matters, so that a completed search may still claim optimality or unsatisfiability.
 *
 * <p>It reads the model's linear constraints (int_lin_eq, int_lin_le, int_eq, int_le, int_lt) as
 * they are written and propagates their bounds in 64-bit arithmetic from the declared domains,
 * which are not narrowed, together with the bound a better solution puts on the objective. This is
 * feasibility-based bound tightening, the bound propagation of MIP presolve (Savelsbergh,
 * Preprocessing and probing techniques for mixed integer programming problems, ORSA Journal on
 * Computing 6(4), 1994). A narrowed variable is harmless when
 *
 * <ul>
 *   <li>the propagated bounds keep it inside JaCoP's range on the side that was cut, or leave no
 *       solution at all;
 *   <li>it occurs in no constraint and is not the objective, so any of its values can replace a cut
 *       one;
 *   <li>it occurs only in int_lin_le rows that it satisfies better the further it goes towards the
 *       cut side, and the end of JaCoP's range already satisfies each of them for every value the
 *       propagated bounds leave to the other variables of the row (which are not moved): a cut
 *       value can then be replaced by the end of the range. This is the dual reasoning of MIP
 *       presolve on variable locks (Achterberg, Constraint Integer Programming, PhD thesis, TU
 *       Berlin, 2007).
 * </ul>
 *
 * When every narrowed variable is harmless, every solution of the model as declared (with the
 * objective so bounded) maps to a solution of the narrowed model with the same objective value.
 */
public final class ClampedBounds {

  // bounds at or beyond this magnitude count as infinite
  public static final long INF = Long.MAX_VALUE / 4;

  // the most rounds of bound propagation over all rows
  private static final int MAX_ROUNDS = 64;

  private final Map<IntVar, Integer> ids = new IdentityHashMap<>();
  private final List<IntVar> vars = new ArrayList<>();
  private long[] declaredLow = new long[16];
  private long[] declaredHigh = new long[16];
  private final Function<IntVar, long[]> declared;

  // linear rows: sum(coefficient * var) <= rhs, or = rhs when equal
  private final List<long[]> coefficients = new ArrayList<>();
  private final List<int[]> rowVars = new ArrayList<>();
  private final List<long[]> rhs = new ArrayList<>();
  private final BitSet equal = new BitSet();

  // the narrowed variables, by id, and how they occur
  private final List<Integer> clamped = new ArrayList<>();
  // ids of narrowed variables -> number of constraints that are not linear rows
  private final Map<Integer, int[]> otherOccurrences = new HashMap<>();
  // ids of narrowed variables -> rows they occur in
  private final Map<Integer, List<Integer>> rowsOf = new HashMap<>();
  // ids of narrowed variables -> their domains as narrowed: a domain declared as a list keeps
  // only its values within the range, which need not include the end of the range
  private final Map<Integer, IntDomain> narrowedDomains = new HashMap<>();

  // functional constraints whose result is bounded by its arguments: {kind, result, args...}, or
  // for an element over constants {ELEMENT_CONST, result, low, high}
  private final List<long[]> functions = new ArrayList<>();
  // the narrowed products posted saturated
  private final Set<IntVar> saturated;
  // the pairs of variables a declaration makes equal (var int: y = x), by id: the equality is no
  // constraint item, and without it a variable declared without bounds equal to a bounded one
  // looked cut off
  private final List<int[]> declaredEqual = new ArrayList<>();
  private static final int TIMES = 0;
  private static final int MAX = 1;
  private static final int MIN = 2;
  private static final int ABS = 3;
  private static final int DIV = 4;
  private static final int MOD = 5;
  private static final int ELEMENT_CONST = 6;
  private static final int HULL = 7;
  private static final int POW = 8;
  // the intersection of the bounds of the arguments
  private static final int MEET = 9;

  // the float variables int2float makes equal to an integer variable, by the integer's id
  private final Map<FloatVar, Integer> intImages = new IdentityHashMap<>();
  // the float rows as read: {coefficients, terms (FloatVar or Double), rhs, kind}, resolved once
  // every int2float is known
  private final List<Object[]> floatRowsRead = new ArrayList<>();
  // float rows over integer images: sum(a * x) <= b (both directions when equal), exact values
  private final List<BigDecimal[]> floatCoefficients = new ArrayList<>();
  private final List<int[]> floatRowVars = new ArrayList<>();
  private final List<BigDecimal> floatRhs = new ArrayList<>();
  private final BitSet floatEqual = new BitSet();

  // the reified equalities of the model: each control variable maps to the pairs of variables
  // whose equality it reifies, read to bound a variable that an if-then-else makes equal to one of
  // several values
  private final Map<IntVar, List<IntVar[]>> equalityReifications = new IdentityHashMap<>();
  // the conditions and branches of the Boolean if-then-else constraints whose result is true
  private final List<IntVar[][]> trueIfThenElses = new ArrayList<>();

  /**
   * Collects the linear rows of the model and the occurrences of its narrowed variables.
   *
   * @param support the support of the FlatZinc front end
   * @param astTree the root of the parsed model
   * @param narrowed the narrowed variables, after aliases
   * @param declared the declared bounds {low, high} of a variable, as written in the model
   * @param saturated the narrowed products posted saturated (XmulYeqZSaturated), which lose no
   *     solution: they are left out; read when the narrowing is checked, as the products are posted
   *     after the rows are read
   */
  public ClampedBounds(
      Support support,
      SimpleNode astTree,
      List<IntVar> narrowed,
      Function<IntVar, long[]> declared,
      Set<IntVar> saturated) {
    this.declared = declared;
    this.saturated = saturated;
    for (IntVar v : narrowed) {
      int id = id(v);
      if (!otherOccurrences.containsKey(id)) {
        clamped.add(id);
        otherOccurrences.put(id, new int[1]);
        rowsOf.put(id, new ArrayList<>());
        narrowedDomains.put(id, v.dom().cloneLight());
      }
    }
    support.forEachConstraint(astTree, node -> collect(support, node));
    for (IntVar[] pair : support.dictionary.declaredEqualities()) {
      declaredEqual.add(new int[] {id(pair[0]), id(pair[1])});
    }
    for (Object[] row : floatRowsRead) {
      floatRow((double[]) row[0], (Object[]) row[1], (Double) row[2], (Boolean) row[3]);
    }
    for (IntVar[][] ite : trueIfThenElses) {
      chosenValue(ite[0], ite[1]);
    }
    resolveClauses();
  }

  /**
   * Bounds a variable that a Boolean if-then-else with a true result makes equal to one of several
   * values. The if-then-else makes the branch of its first true condition true. When a condition is
   * fixed true and every branch that can be chosen reifies the equality of one variable with some
   * value, every solution gives the variable one of those values, so it lies in their hull.
   *
   * @param c the conditions
   * @param x the branches
   */
  private void chosenValue(IntVar[] c, IntVar[] x) {
    List<List<IntVar[]>> chosen = new ArrayList<>();
    boolean total = false;
    for (int i = 0; i < c.length && i < x.length && !total; i++) {
      if (c[i].singleton(0) || x[i].singleton(0)) {
        continue; // never chosen, or chosen only in no solution
      }
      List<IntVar[]> pairs = equalityReifications.get(x[i]);
      if (pairs == null || x[i].singleton(1)) {
        return;
      }
      chosen.add(pairs);
      total = c[i].singleton(1);
    }
    if (!total || chosen.isEmpty()) {
      return;
    }
    for (IntVar[] first : chosen.getFirst()) {
      for (IntVar v : first) {
        if (v.singleton()) {
          continue;
        }
        IntVar[] values = new IntVar[chosen.size()];
        for (int i = 0; i < chosen.size() && values != null; i++) {
          values[i] = otherSide(chosen.get(i), v);
          if (values[i] == null) {
            values = null;
          }
        }
        if (values != null) {
          functions.add(withArgs(HULL, v, values));
        }
      }
    }
  }

  // the other side of a reified equality over v, or null
  private static IntVar otherSide(List<IntVar[]> pairs, IntVar v) {
    for (IntVar[] p : pairs) {
      if (p[0] == v && p[1] != v) {
        return p[1];
      }
      if (p[1] == v && p[0] != v) {
        return p[0];
      }
    }
    return null;
  }

  // the declared bounds of a variable, as the rows read them (within -INF..INF)
  private long[] declaredOf(IntVar v) {
    int id = id(v);
    return new long[] {declaredLow[id], declaredHigh[id]};
  }

  private int id(IntVar v) {
    Integer id = ids.get(v);
    if (id == null) {
      id = vars.size();
      ids.put(v, id);
      vars.add(v);
      if (id == declaredLow.length) {
        declaredLow = Arrays.copyOf(declaredLow, 2 * id);
        declaredHigh = Arrays.copyOf(declaredHigh, 2 * id);
      }
      long[] b = declared.apply(v);
      declaredLow[id] = Math.max(-INF, b[0]);
      declaredHigh[id] = Math.min(INF, b[1]);
    }
    return id;
  }

  private void collect(Support support, ASTConstElem node) {
    int row = coefficients.size();
    boolean linear = row(support, node);
    if (!linear) {
      functionBefore(support, node);
      function(support, node);
      functionAfter(support, node);
      graphMatchFunction(support, node);
    }
    List<IntVar> occurring = new ArrayList<>();
    occurrences(support, node, occurring);
    for (IntVar v : occurring) {
      Integer id = ids.get(v);
      if (id == null || !otherOccurrences.containsKey(id)) {
        continue;
      }
      if (linear) {
        List<Integer> rows = rowsOf.get(id);
        if (rows.isEmpty() || rows.getLast() != row) {
          rows.add(row);
        }
      } else {
        otherOccurrences.get(id)[0]++;
      }
    }
  }

  private static final String INT_TIMES = "int_times";

  // a row over variable ids, which a literal states: sum(c * x) <= b, or = b when eq
  private record Condition(long[] c, int[] x, long b, boolean eq) {

    @Override
    public boolean equals(Object o) {
      return o instanceof Condition other
          && b == other.b
          && eq == other.eq
          && Arrays.equals(c, other.c)
          && Arrays.equals(x, other.x);
    }

    @Override
    public int hashCode() {
      return 31 * (31 * (31 * Arrays.hashCode(c) + Arrays.hashCode(x)) + Long.hashCode(b))
          + Boolean.hashCode(eq);
    }

    @Override
    public String toString() {
      return Arrays.toString(c) + " * " + Arrays.toString(x) + (eq ? " = " : " <= ") + b;
    }
  }

  // the rows each value of a Boolean states (reifications and implications), by the Boolean:
  // the rows for false first, then those for true
  private final Map<IntVar, List<Condition>[]> conditions = new IdentityHashMap<>();
  // the Booleans a bool_not makes the negation of a Boolean, and those a bool_eq makes equal
  private final Map<IntVar, List<IntVar>> negations = new IdentityHashMap<>();
  private final Map<IntVar, List<IntVar>> equals = new IdentityHashMap<>();
  // the clauses of the model, each {Booleans, values}: some Boolean takes its value
  private final List<Object[]> clauses = new ArrayList<>();

  // a variable that some literal of a clause bounds in each: z lies in the hull of the bounds the
  // rows of each literal give it: z, then the rows of the first literal, of the second and so on
  private record Disjunction(int z, Condition[][] literals) {

    @Override
    public boolean equals(Object o) {
      return o instanceof Disjunction other
          && z == other.z
          && Arrays.deepEquals(literals, other.literals);
    }

    @Override
    public int hashCode() {
      return 31 * z + Arrays.deepHashCode(literals);
    }

    @Override
    public String toString() {
      return "x" + z + " in the hull of " + Arrays.deepToString(literals);
    }
  }

  private final List<Disjunction> disjunctions = new ArrayList<>();

  // the row the reification node states when its Boolean takes the value, or null: the
  // coefficients, the variables, the right-hand side and whether it is an equality
  private static Object[] conditionRow(Support support, ASTConstElem node, long value) {
    String name = node.getName();
    boolean imp = name.endsWith("_imp");
    if (imp && value == 0) {
      return null; // an implication states nothing when its Boolean is false
    }
    boolean lin = name.startsWith("int_lin_");
    String op = name.substring(lin ? 8 : 4, name.lastIndexOf('_'));
    long[] c;
    IntVar[] x;
    long b;
    if (lin) {
      int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
      x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
      if (a == null || a.length != x.length) {
        return null;
      }
      c = new long[a.length];
      for (int i = 0; i < a.length; i++) {
        c[i] = a[i];
      }
      b = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    } else {
      // x - y against 0
      x =
          new IntVar[] {
            support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0)),
            support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1))
          };
      c = new long[] {1, -1};
      b = 0;
    }
    boolean holds = value == 1;
    switch (op) {
      case "eq", "ne" -> {
        // eq when true, ne when false: the equality holds when the value matches
        if (holds != op.equals("eq")) {
          return null;
        }
        return new Object[] {c, x, b, true};
      }
      case "le", "lt" -> {
        long rhs = op.equals("lt") ? b - 1 : b;
        if (holds) {
          return new Object[] {c, x, rhs, false};
        }
        // sum > rhs: -sum <= -rhs - 1
        long[] negated = new long[c.length];
        for (int i = 0; i < c.length; i++) {
          negated[i] = -c[i];
        }
        return new Object[] {negated, x, -rhs - 1, false};
      }
      default -> {
        return null;
      }
    }
  }

  // the Boolean of a reification node: the last argument
  private static IntVar reificationBoolean(Support support, ASTConstElem node) {
    return support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(node.jjtGetNumChildren() - 1));
  }

  // the row of a reification whose Boolean the declarations fix, or null
  private static Object[] reifiedRow(Support support, ASTConstElem node) {
    IntVar b = reificationBoolean(support, node);
    return b.singleton() ? conditionRow(support, node, b.value()) : null;
  }

  private Condition condition(Object[] r) {
    IntVar[] x = (IntVar[]) r[1];
    int[] ix = new int[x.length];
    for (int i = 0; i < x.length; i++) {
      ix[i] = id(x[i]);
    }
    return new Condition((long[]) r[0], ix, (Long) r[2], (Boolean) r[3]);
  }

  @SuppressWarnings("unchecked")
  private void addCondition(IntVar b, long value, Condition c) {
    conditions
        .computeIfAbsent(b, _ -> new List[] {new ArrayList<>(), new ArrayList<>()})[(int) value]
        .add(c);
  }

  // the rows a reification with an open Boolean states for each value of it
  private void reification(Support support, ASTConstElem node) {
    IntVar b = reificationBoolean(support, node);
    if (b.singleton()) {
      return;
    }
    for (long value = 0; value <= 1; value++) {
      Object[] r = conditionRow(support, node, value);
      if (r != null) {
        addCondition(b, value, condition(r));
      }
    }
  }

  // z in the hull of a constant set, as two rows: z <= max and -z <= -min; nothing for an empty set
  private Condition[] inHull(IntVar z, IntDomain set) {
    if (set.isEmpty()) {
      return new Condition[0];
    }
    int id = id(z);
    return new Condition[] {
      new Condition(new long[] {1}, new int[] {id}, set.max(), false),
      new Condition(new long[] {-1}, new int[] {id}, -(long) set.min(), false)
    };
  }

  private void clause(IntVar[] x, long[] values) {
    clauses.add(new Object[] {x, values});
  }

  private void clause(IntVar[] pos, IntVar[] neg) {
    IntVar[] x = Arrays.copyOf(pos, pos.length + neg.length);
    System.arraycopy(neg, 0, x, pos.length, neg.length);
    long[] values = new long[x.length];
    Arrays.fill(values, 0, pos.length, 1);
    clause(x, values);
  }

  private static void link(Map<IntVar, List<IntVar>> m, IntVar a, IntVar b) {
    m.computeIfAbsent(a, _ -> new ArrayList<>()).add(b);
    m.computeIfAbsent(b, _ -> new ArrayList<>()).add(a);
  }

  // the rows that hold when b takes the value, also through a bool_not or bool_eq partner
  private List<Condition> rowsOfLiteral(IntVar b, long value) {
    List<Condition> rows = new ArrayList<>();
    List<Condition>[] own = conditions.get(b);
    if (own != null) {
      rows.addAll(own[(int) value]);
    }
    for (IntVar w : negations.getOrDefault(b, List.of())) {
      List<Condition>[] c = conditions.get(w);
      if (c != null) {
        rows.addAll(c[1 - (int) value]);
      }
    }
    for (IntVar w : equals.getOrDefault(b, List.of())) {
      List<Condition>[] c = conditions.get(w);
      if (c != null) {
        rows.addAll(c[(int) value]);
      }
    }
    return rows;
  }

  // reads the clauses once every reification is known: the rows of a literal that a clause of one
  // literal makes true are rows of the model, and a variable that every literal of a clause bounds
  // lies in the hull of those bounds
  private void resolveClauses() {
    for (Object[] cl : clauses) {
      IntVar[] x = (IntVar[]) cl[0];
      long[] values = (long[]) cl[1];
      List<IntVar> open = new ArrayList<>();
      List<Long> openValues = new ArrayList<>();
      boolean satisfied = false;
      for (int i = 0; i < x.length && !satisfied; i++) {
        if (x[i].singleton()) {
          // a fixed literal: true leaves nothing to read, false is no alternative
          satisfied = x[i].value() == values[i];
        } else {
          open.add(x[i]);
          openValues.add(values[i]);
        }
      }
      if (satisfied || open.isEmpty()) {
        continue;
      }
      Condition[][] literals = new Condition[open.size()][];
      for (int i = 0; i < open.size(); i++) {
        literals[i] = rowsOfLiteral(open.get(i), openValues.get(i)).toArray(new Condition[0]);
      }
      if (literals.length == 1) {
        for (Condition c : literals[0]) {
          addRow(c.c(), c.x(), c.b(), c.eq());
        }
        continue;
      }
      // the variables every literal has a row over
      Set<Integer> common = mentioned(literals[0]);
      for (int i = 1; i < literals.length && !common.isEmpty(); i++) {
        common.retainAll(mentioned(literals[i]));
      }
      for (int z : common) {
        Condition[][] over = new Condition[literals.length][];
        for (int i = 0; i < literals.length; i++) {
          over[i] =
              Arrays.stream(literals[i])
                  .filter(c -> Arrays.stream(c.x()).anyMatch(v -> v == z))
                  .toArray(Condition[]::new);
        }
        disjunctions.add(new Disjunction(z, over));
      }
    }
  }

  private static Set<Integer> mentioned(Condition[] rows) {
    Set<Integer> s = new java.util.HashSet<>();
    for (Condition c : rows) {
      for (int v : c.x()) {
        s.add(v);
      }
    }
    return s;
  }

  // the bounds {low, high} one row gives z from the bounds of its other variables; unbounded on a
  // side the row does not reach, or when z occurs more than once
  private static long[] rowBound(Condition r, int z, long[] lo, long[] hi) {
    long[] none = {-INF, INF};
    int at = -1;
    for (int i = 0; i < r.x().length; i++) {
      if (r.x()[i] == z) {
        if (at >= 0) {
          return none;
        }
        at = i;
      }
    }
    if (at < 0 || r.c()[at] == 0) {
      return none;
    }
    long minOthers = 0;
    long maxOthers = 0;
    boolean minFinite = true;
    boolean maxFinite = true;
    for (int i = 0; i < r.x().length; i++) {
      if (i == at) {
        continue;
      }
      long tMin = termMin(r.c()[i], lo[r.x()[i]], hi[r.x()[i]]);
      long tMax = termMax(r.c()[i], lo[r.x()[i]], hi[r.x()[i]]);
      minFinite &= tMin > -INF && tMin < INF;
      maxFinite &= tMax > -INF && tMax < INF;
      if (minFinite) {
        minOthers += tMin;
        minFinite = Math.abs(minOthers) <= 2 * INF;
      }
      if (maxFinite) {
        maxOthers += tMax;
        maxFinite = Math.abs(maxOthers) <= 2 * INF;
      }
    }
    long a = r.c()[at];
    long low = -INF;
    long high = INF;
    // a * z <= b - (min of the others)
    if (minFinite) {
      long bound = r.b() - minOthers;
      if (bound < INF && bound > -INF) {
        if (a > 0) {
          high = Math.floorDiv(bound, a);
        } else {
          low = ceilDiv(bound, a);
        }
      }
    }
    // a * z >= b - (max of the others)
    if (r.eq() && maxFinite) {
      long bound = r.b() - maxOthers;
      if (bound < INF && bound > -INF) {
        if (a > 0) {
          low = Math.max(low, ceilDiv(bound, a));
        } else {
          high = Math.min(high, Math.floorDiv(bound, a));
        }
      }
    }
    return new long[] {Math.max(-INF, low), Math.min(INF, high)};
  }

  // narrows each variable of a disjunction to the hull of the bounds its literals give it; false
  // when no literal is possible
  private boolean propagateDisjunctions(long[] lo, long[] hi, boolean[] changed) {
    for (Disjunction d : disjunctions) {
      int z = d.z();
      long low = INF;
      long high = -INF;
      for (Condition[] literal : d.literals()) {
        long l = lo[z];
        long h = hi[z];
        for (Condition c : literal) {
          long[] b = rowBound(c, z, lo, hi);
          l = Math.max(l, b[0]);
          h = Math.min(h, b[1]);
        }
        if (l <= h) {
          low = Math.min(low, l);
          high = Math.max(high, h);
        }
      }
      if (low > high) {
        return false;
      }
      changed[0] |= raise(lo, z, low);
      changed[0] |= lower(hi, z, high);
    }
    return true;
  }

  // adds the constraint as a linear row when it is one
  private boolean row(Support support, ASTConstElem node) {
    String name = node.getName();
    try {
      switch (name) {
        case "int_lin_eq", "int_lin_le" -> {
          int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          if (a == null || a.length != x.length) {
            return false;
          }
          long b = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
          long[] c = new long[a.length];
          for (int i = 0; i < a.length; i++) {
            c[i] = a[i];
          }
          add(c, x, b, "int_lin_eq".equals(name));
          return true;
        }
        case "bool_lin_eq", "bool_lin_le" -> {
          // sum(a * x) = c (<= c) over Booleans, the row sum(a * x) - c = 0 (<= 0); c stays a
          // term, with its declared bounds (a c narrowed to a singleton need not be fixed)
          int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          if (a == null || a.length != x.length) {
            return false;
          }
          long[] coefficient = new long[a.length + 1];
          IntVar[] terms = Arrays.copyOf(x, coefficient.length);
          for (int i = 0; i < a.length; i++) {
            coefficient[i] = a[i];
          }
          coefficient[a.length] = -1;
          terms[a.length] = c;
          add(coefficient, terms, 0, "bool_lin_eq".equals(name));
          return true;
        }
        case "int_eq", "int_le", "int_lt" -> {
          IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          add(
              new long[] {1, -1},
              new IntVar[] {x, y},
              "int_lt".equals(name) ? -1 : 0,
              "int_eq".equals(name));
          return true;
        }
        case "int_eq_reif",
            "int_ne_reif",
            "int_le_reif",
            "int_lt_reif",
            "int_eq_imp",
            "int_ne_imp",
            "int_le_imp",
            "int_lt_imp",
            "int_lin_eq_reif",
            "int_lin_ne_reif",
            "int_lin_le_reif",
            "int_lin_eq_imp",
            "int_lin_ne_imp",
            "int_lin_le_imp" -> {
          // a reification whose Boolean the declarations fix: the row it then states, if any
          Object[] r = reifiedRow(support, node);
          if (r == null) {
            return false;
          }
          add((long[]) r[0], (IntVar[]) r[1], (Long) r[2], (Boolean) r[3]);
          return true;
        }
        case INT_TIMES -> {
          // a product with a factor the declarations fix to c != 0 is the row c * y - z = 0; with
          // 0, or two variables, it is read as a function. Fixed by the declared bounds, not by
          // the store: a factor narrowed to a singleton (var {2, 1000000000}) is not fixed
          IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          long[] bx = declaredOf(x);
          long[] by = declaredOf(y);
          boolean xFixed = bx[0] == bx[1] && bx[0] != 0;
          long[] b = xFixed ? bx : by;
          if (b[0] != b[1] || b[0] == 0 || b[0] < Integer.MIN_VALUE || b[0] > Integer.MAX_VALUE) {
            return false; // no constant factor, 0, or one beyond the coefficients of a row
          }
          add(new long[] {b[0], -1}, new IntVar[] {xFixed ? y : x, z}, 0, true);
          return true;
        }
        case "int_plus" -> {
          // x + y = z, the row x + y - z = 0
          IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          add(new long[] {1, 1, -1}, new IntVar[] {x, y, z}, 0, true);
          return true;
        }
        default -> {
          return false;
        }
      }
    } catch (RuntimeException _) {
      // a form this reading does not cover: the constraint counts as an occurrence of any kind
      return false;
    }
  }

  // the images of a graph match are nodes of the graph mapped to: those of the pattern for
  // graph_match, numbered from the min index, and those of the target otherwise, numbered from
  // the first target node, as the successors of a circuit are
  private void graphMatchFunction(Support support, ASTConstElem node) {
    String name = node.getName();
    boolean match = name.equals("jacop_graph_match") || name.equals("jacop_digraph_match");
    boolean isomorphism = name.equals("jacop_graph_isomorphism");
    if (!match
        && !isomorphism
        && !name.equals("jacop_sub_graph_match")
        && !name.equals("jacop_sub_digraph_match")) {
      return;
    }
    try {
      int[] types = support.getIntArray((SimpleNode) node.jjtGetChild(match ? 3 : 2));
      IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(4));
      int first = isomorphism || match ? 5 : 6;
      long low = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(first));
      for (IntVar v : x) {
        functions.add(new long[] {ELEMENT_CONST, id(v), low, low + types.length - 1});
      }
    } catch (RuntimeException _) {
      // a form this reading does not cover: no bound is taken from it
    }
  }

  // notes a constraint that bounds a result by its arguments (interval arithmetic, forwards only)
  private void function(Support support, ASTConstElem node) {
    String name = node.getName();
    try {
      switch (name) {
        case INT_TIMES, "int_max", "int_min", "int_div", "int_mod", "int_pow" -> {
          IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          int kind =
              switch (name) {
                case INT_TIMES -> TIMES;
                case "int_max" -> MAX;
                case "int_min" -> MIN;
                case "int_div" -> DIV;
                case "int_pow" -> POW;
                default -> MOD;
              };
          functions.add(new long[] {kind, id(z), id(x), id(y)});
        }
        case "int_abs" -> {
          IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          functions.add(new long[] {ABS, id(z), id(x)});
        }
        case "jacop_maximum", "jacop_minimum" -> {
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          functions.add(withArgs(name.endsWith("maximum") ? MAX : MIN, z, x));
        }
        case "array_int_element" -> {
          int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(1));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          if (a != null && a.length > 0) {
            functions.add(
                new long[] {
                  ELEMENT_CONST,
                  id(z),
                  Arrays.stream(a).min().getAsInt(),
                  Arrays.stream(a).max().getAsInt()
                });
          }
        }
        case "array_var_int_element" -> {
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          functions.add(withArgs(HULL, z, x));
        }
        case "int_eq_reif" -> {
          IntVar u = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar v = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          equalityReifications.computeIfAbsent(b, _ -> new ArrayList<>()).add(new IntVar[] {u, v});
          reification(support, node);
        }
        case "int_ne_reif",
            "int_le_reif",
            "int_lt_reif",
            "int_eq_imp",
            "int_le_imp",
            "int_lt_imp",
            "int_lin_eq_reif",
            "int_lin_ne_reif",
            "int_lin_le_reif",
            "int_lin_eq_imp",
            "int_lin_le_imp" ->
            reification(support, node);
        case "set_in", "set_in_reif", "set_in_imp" -> {
          // z in a set: within the hull of its elements, always (set_in) or when the Boolean is
          // true
          IntDomain set = setUpperBound(support, node, 1);
          if (set != null) {
            IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
            IntVar b =
                name.equals("set_in")
                    ? null
                    : support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
            boolean holds = b == null || b.singleton(1);
            if (holds && set.isEmpty()) {
              functions.add(new long[] {ELEMENT_CONST, id(z), 1, 0}); // no value at all
            } else if (holds) {
              functions.add(new long[] {ELEMENT_CONST, id(z), set.min(), set.max()});
            } else if (!b.singleton()) {
              for (Condition c : inHull(z, set)) {
                addCondition(b, 1, c);
              }
            }
          }
        }
        case "bool_clause" ->
            clause(
                support.getVarArray((SimpleNode) node.jjtGetChild(0)),
                support.getVarArray((SimpleNode) node.jjtGetChild(1)));
        case "array_bool_or" -> {
          IntVar r = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          if (r.singleton(1)) {
            clause(support.getVarArray((SimpleNode) node.jjtGetChild(0)), new IntVar[0]);
          }
        }
        case "array_bool_and" -> {
          IntVar r = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          if (r.singleton(1)) {
            for (IntVar x : support.getVarArray((SimpleNode) node.jjtGetChild(0))) {
              clause(new IntVar[] {x}, new IntVar[0]);
            }
          }
        }
        case "bool_or", "bool_xor" -> {
          // a or b, which a xor b implies, when the result is true (or absent: bool_xor(a, b))
          IntVar a = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          boolean holds =
              node.jjtGetNumChildren() == 2
                  ? name.equals("bool_xor")
                  : support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2)).singleton(1);
          if (holds) {
            clause(new IntVar[] {a, b}, new IntVar[0]);
          }
        }
        case "bool_eq", "bool_not" -> {
          IntVar a = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          boolean not = name.equals("bool_not");
          if (node.jjtGetNumChildren() != 2) {
            break;
          }
          if (a.singleton() || b.singleton()) {
            // the other one is fixed: a clause of one literal
            IntVar open = a.singleton() ? b : a;
            long value = (a.singleton() ? a : b).value();
            clause(new IntVar[] {open}, new long[] {not ? 1 - value : value});
          } else {
            link(not ? negations : equals, a, b);
            if (not) {
              clause(new IntVar[] {a, b}, new IntVar[0]);
              clause(new IntVar[0], new IntVar[] {a, b});
            }
          }
        }
        case "jacop_if_then_else_bool" -> {
          IntVar[] c = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          if (y.singleton(1)) {
            trueIfThenElses.add(new IntVar[][] {c, x});
          }
        }
        case "jacop_table_int" -> {
          // each variable takes a value of its column of the tuples
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          int[] t = support.getIntArray((SimpleNode) node.jjtGetChild(1));
          if (t != null && x.length > 0 && t.length > 0 && t.length % x.length == 0) {
            for (int i = 0; i < x.length; i++) {
              long low = Long.MAX_VALUE;
              long high = Long.MIN_VALUE;
              for (int j = i; j < t.length; j += x.length) {
                low = Math.min(low, t[j]);
                high = Math.max(high, t[j]);
              }
              functions.add(new long[] {ELEMENT_CONST, id(x[i]), low, high});
            }
          }
        }
        case "jacop_count_values" -> {
          // each counter counts some of the variables: it lies within 0..n
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          IntVar[] counter = support.getVarArray((SimpleNode) node.jjtGetChild(2));
          for (IntVar c : counter) {
            functions.add(new long[] {ELEMENT_CONST, id(c), 0, x.length});
          }
        }
        case "int2float" -> {
          IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          ASTScalarFlatExpr y = (ASTScalarFlatExpr) node.jjtGetChild(1);
          FloatVar f = y.getType() == 2 ? support.dictionary.getFloatVariable(y.getIdent()) : null;
          if (f != null && !intImages.containsKey(f)) {
            intImages.put(f, id(x));
          }
        }
        case "float_lin_le", "float_lin_lt", "float_lin_eq" -> {
          // read without creating variables for the constants; a strict row is read as a <= row
          double[] a = support.getFloatArray((SimpleNode) node.jjtGetChild(0));
          Object[] terms = floatTerms(support, (SimpleNode) node.jjtGetChild(1));
          ASTScalarFlatExpr bound = (ASTScalarFlatExpr) node.jjtGetChild(2);
          // a literal or a parameter (getFloat of an unknown array element gives no value)
          double b = Double.NaN;
          if (bound.getType() == 5) {
            b = bound.getFloat();
          } else if (bound.getType() == 2) {
            b = support.dictionary.getFloat(bound.getIdent());
          }
          if (a != null && terms != null && a.length == terms.length) {
            floatRowsRead.add(new Object[] {a, terms, b, "float_lin_eq".equals(name)});
          }
        }
        case "jacop_circuit", "jacop_subcircuit", "jacop_circuit_offset" -> {
          // successors: the indices offset..offset+n-1 of the nodes
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          long offset =
              name.equals("jacop_circuit_offset")
                  ? support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1))
                  : 1;
          for (IntVar v : x) {
            functions.add(new long[] {ELEMENT_CONST, id(v), offset, offset + x.length - 1});
          }
        }
        case "jacop_member_int" -> {
          // y is one of x
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          if (x.length > 0) {
            functions.add(withArgs(HULL, y, x));
          }
        }
        case "jacop_all_equal_int" -> {
          // every one of x lies within the bounds of all
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          for (IntVar v : x) {
            functions.add(withArgs(MEET, v, x));
          }
        }
        case "jacop_sort" -> {
          // y is x sorted: each of one array is one of the other
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          if (x.length == y.length && x.length > 0) {
            for (int i = 0; i < x.length; i++) {
              functions.add(withArgs(HULL, y[i], x));
              functions.add(withArgs(HULL, x[i], y));
            }
          }
        }
        case "jacop_if_then_else_int" -> {
          // y is the branch of the first true condition: when a condition is the constant true,
          // one of the branches up to it that may be chosen
          IntVar[] c = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          List<IntVar> chosen = new ArrayList<>();
          for (int i = 0; i < c.length && i < x.length; i++) {
            if (c[i].singleton(0)) {
              continue;
            }
            chosen.add(x[i]);
            if (c[i].singleton(1)) {
              functions.add(withArgs(HULL, y, chosen.toArray(new IntVar[0])));
              break;
            }
          }
        }
        case "bool2int" -> {
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          functions.add(new long[] {ELEMENT_CONST, id(z), 0, 1});
        }
        case "jacop_count", "jacop_count_var", "jacop_among" -> {
          // the number of positions of x that hold some value: 0..n
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          functions.add(new long[] {ELEMENT_CONST, id(z), 0, x.length});
        }
        case "jacop_nvalue" -> {
          // the number of distinct values of x: 0..n
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          functions.add(new long[] {ELEMENT_CONST, id(z), 0, x.length});
        }
        case "jacop_gcc" -> {
          // each counter counts the positions of x that hold its value: 0..n
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          for (IntVar c : support.getVarArray((SimpleNode) node.jjtGetChild(1))) {
            functions.add(new long[] {ELEMENT_CONST, id(c), 0, x.length});
          }
        }
        case "jacop_maximum_arg_int",
            "jacop_minimum_arg_int",
            "jacop_maximum_arg_bool",
            "jacop_minimum_arg_bool" -> {
          // an index of x, which starts at the offset
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          long offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
          if (x.length > 0) {
            functions.add(new long[] {ELEMENT_CONST, id(z), offset, offset + x.length - 1});
          }
        }
        case "jacop_bin_packing" -> {
          // a load is the sum of the weights of some items: within the sums of the negative and
          // of the positive weights
          IntVar[] load = support.getVarArray((SimpleNode) node.jjtGetChild(1));
          int[] w = support.getIntArray((SimpleNode) node.jjtGetChild(2));
          if (w != null) {
            long negative = 0;
            long positive = 0;
            for (int wi : w) {
              negative += Math.min(0, wi);
              positive += Math.max(0, wi);
            }
            for (IntVar l : load) {
              functions.add(new long[] {ELEMENT_CONST, id(l), negative, positive});
            }
          }
        }
        case "jacop_subcircuit_cost" -> {
          // the sum over the nodes of the cost of the arc a node takes, or nothing for a node left
          // out: each term lies within its row of costs or is 0
          IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
          int[] d = support.getIntArray((SimpleNode) node.jjtGetChild(1));
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          int n = x.length;
          if (d != null && (long) n * n == d.length) {
            long low = 0;
            long high = 0;
            for (int i = 0; i < n; i++) {
              long rowLow = 0;
              long rowHigh = 0;
              for (int j = 0; j < n; j++) {
                rowLow = Math.min(rowLow, d[i * n + j]);
                rowHigh = Math.max(rowHigh, d[i * n + j]);
              }
              low += rowLow;
              high += rowHigh;
            }
            functions.add(new long[] {ELEMENT_CONST, id(z), low, high});
          }
        }
        case "set_card" -> {
          // at most the elements of the set's declared universe
          IntDomain universe = setUpperBound(support, node, 0);
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
          if (universe != null) {
            functions.add(new long[] {ELEMENT_CONST, id(z), 0, universe.getSize()});
          }
        }
        default -> {
          // no bound on a result
        }
      }
    } catch (RuntimeException _) {
      // a form this reading does not cover: no bound is taken from it
    }
  }

  // the readings of the constraints whose bounds come before those of function(), which reads the
  // rest of them
  private void functionBefore(Support support, ASTConstElem node) {
    String name = node.getName();
    try {
      switch (name) {
        case "jacop_bin_packing" -> binPackingBins(support, node);
        case "jacop_subcircuit_cost" -> subcircuitSuccessors(support, node);
        default -> {
          // read by function() alone, or no bound
        }
      }
    } catch (RuntimeException _) {
      // a form this reading does not cover: no bound is taken from it
    }
  }

  // the readings of the constraints that function() does not read, and the bounds that follow
  // those it reads
  private void functionAfter(Support support, ASTConstElem node) {
    String name = node.getName();
    try {
      switch (name) {
        case "array_int_element",
            "array_var_int_element",
            "array_bool_element",
            "array_var_bool_element",
            "jacop_array_var_int_element_nonshifted",
            "jacop_array_var_bool_element_nonshifted" ->
            elementFunction(support, node, name);
        case "jacop_path",
            "jacop_dpath",
            "jacop_bounded_path",
            "jacop_bounded_dpath",
            "jacop_reachable",
            "jacop_dreachable",
            "jacop_tree",
            "jacop_dtree",
            "jacop_steiner",
            "jacop_dsteiner",
            "jacop_wst",
            "jacop_dwst" ->
            graphBounds(support, node, name);
        case "jacop_regular",
            "jacop_regular_set",
            "jacop_regular_nfa",
            "jacop_cost_regular",
            "jacop_mdd",
            "jacop_cost_mdd",
            "jacop_stretch" ->
            symbolBounds(support, node, name);
        case "jacop_knapsack" -> knapsackRows(support, node);
        case "jacop_same", "jacop_used_by", "jacop_sort_permutation" ->
            permutationFunction(support, node, name);
        case "jacop_member_bool" -> memberBoolFunction(support, node);
        case "jacop_assignment" -> assignmentFunction(support, node);
        case "jacop_int_set_channel" -> intSetChannelFunction(support, node);
        case "jacop_cumulatives", "jacop_cumulatives_optional" -> machineFunction(support, node);
        case "jacop_short_table_int" -> shortTableFunction(support, node);
        case "jacop_increasing",
            "jacop_strictly_increasing",
            "jacop_decreasing",
            "jacop_strictly_decreasing" ->
            monotoneRows(support, node, name);
        case "jacop_among_var" -> amongVarFunction(support, node);
        case "jacop_softalldiff" -> softAlldiffFunction(support, node);
        case "jacop_cardinality_matrix", "jacop_symmetric_gcc" ->
            cardinalityMatrixFunction(support, node, name);
        case "jacop_sum_set" -> sumSetFunction(support, node);
        case "jacop_gcc" -> gccValues(support, node);
        case "jacop_bin_packing_capacity" -> binPackingCapacityFunction(support, node);
        case "jacop_weighted_subcircuits" -> weightedSubcircuitsFunction(support, node);
        case "jacop_count_var_le", "jacop_count_var_ge" -> countRelationBound(support, node, name);
        case "jacop_chance_table", "jacop_prob_mdd" -> probabilityBound(support, node, name);
        default -> {
          // read by function() alone, or no bound
        }
      }
    } catch (RuntimeException _) {
      // a form this reading does not cover: no bound is taken from it
    }
  }

  // an element's index is an index of its array, which starts at 1 (at the fourth argument for
  // the nonshifted forms); the result of a nonshifted element of variables is one of them
  private void elementFunction(Support support, ASTConstElem node, String name) {
    switch (name) {
      case "array_int_element", "array_bool_element" -> {
        int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(1));
        elementIndex(support, node, a == null ? -1 : a.length, 1);
      }
      case "array_var_int_element", "array_var_bool_element" ->
          elementIndex(
              support, node, support.getVarArray((SimpleNode) node.jjtGetChild(1)).length, 1);
      default -> {
        // the array starts at the index given as the fourth argument
        IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
        long first = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
        if (name.startsWith("jacop_array_var_int") && x.length > 0) {
          IntVar z = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
          functions.add(withArgs(HULL, z, x));
        }
        elementIndex(support, node, x.length, first);
      }
    }
  }

  // W = sum(w * x) and P = sum(p * x): rows for the bounds, while the constraint still counts as
  // an occurrence of its variables (Knapsack may demand more of x)
  private void knapsackRows(Support support, ASTConstElem node) {
    int[] w = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    int[] p = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar capacity = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    IntVar profit = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(4));
    if (w != null && p != null && w.length == x.length && p.length == x.length) {
      IntVar[] terms = Arrays.copyOf(x, x.length + 1);
      long[] a = new long[x.length + 1];
      long[] b = new long[x.length + 1];
      for (int i = 0; i < x.length; i++) {
        a[i] = w[i];
        b[i] = p[i];
      }
      a[x.length] = -1;
      b[x.length] = -1;
      terms[x.length] = capacity;
      add(a, terms, 0, true);
      terms = Arrays.copyOf(terms, terms.length);
      terms[x.length] = profit;
      add(b, terms, 0, true);
    }
  }

  // y holds values of x (a permutation of them for same and sort_permutation, which also gives x
  // values of y); z of sort_permutation is a permutation of the indices of x
  private void permutationFunction(Support support, ASTConstElem node, String name) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    boolean permutation = !name.equals("jacop_used_by");
    if (x.length > 0 && y.length > 0) {
      for (IntVar v : y) {
        functions.add(withArgs(HULL, v, x));
      }
      for (int i = 0; i < x.length && permutation; i++) {
        functions.add(withArgs(HULL, x[i], y));
      }
    }
    if (name.equals("jacop_sort_permutation")) {
      IntVar[] z = support.getVarArray((SimpleNode) node.jjtGetChild(2));
      long offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
      for (IntVar v : z) {
        functions.add(new long[] {ELEMENT_CONST, id(v), offset, offset + x.length - 1});
      }
    }
  }

  // y is one of the Booleans of x
  private void memberBoolFunction(Support support, ASTConstElem node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    if (x.length > 0) {
      functions.add(withArgs(HULL, y, x));
    }
  }

  // f maps the indices of f to those of invf and invf back: f[i] = j <-> invf[j] = i
  private void assignmentFunction(Support support, ASTConstElem node) {
    IntVar[] f = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] inverse = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    long indexF = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    long indexInverse = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    for (IntVar v : f) {
      functions.add(
          new long[] {ELEMENT_CONST, id(v), indexInverse, indexInverse + inverse.length - 1});
    }
    for (IntVar v : inverse) {
      functions.add(new long[] {ELEMENT_CONST, id(v), indexF, indexF + f.length - 1});
    }
  }

  // x[i] = j <-> i in y[j]: x takes indices of y
  private void intSetChannelFunction(Support support, ASTConstElem node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int sets = support.getSetVarArray((SimpleNode) node.jjtGetChild(1)).length;
    long offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    for (IntVar v : x) {
      functions.add(new long[] {ELEMENT_CONST, id(v), offset, offset + sets - 1});
    }
  }

  // the machines of cumulatives are those of the bounds, numbered from the min machine
  private void machineFunction(Support support, ASTConstElem node) {
    IntVar[] machine = support.getVarArray((SimpleNode) node.jjtGetChild(3));
    int machines = support.getVarArray((SimpleNode) node.jjtGetChild(4)).length;
    long first = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(6));
    for (IntVar v : machine) {
      functions.add(new long[] {ELEMENT_CONST, id(v), first, first + machines - 1});
    }
  }

  // a variable takes a value of its column of the tuples, unless the column has a star
  private void shortTableFunction(Support support, ASTConstElem node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] t = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    long star = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    if (t != null && x.length > 0 && t.length > 0 && t.length % x.length == 0) {
      for (int i = 0; i < x.length; i++) {
        long low = Long.MAX_VALUE;
        long high = Long.MIN_VALUE;
        boolean starred = false;
        for (int j = i; j < t.length; j += x.length) {
          starred |= t[j] == star;
          low = Math.min(low, t[j]);
          high = Math.max(high, t[j]);
        }
        if (!starred) {
          functions.add(new long[] {ELEMENT_CONST, id(x[i]), low, high});
        }
      }
    }
  }

  // the rows x[i] - x[i+1] <= 0 (or -1), reversed when decreasing; the constraint still counts as
  // an occurrence of its variables
  private void monotoneRows(Support support, ASTConstElem node, String name) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    boolean increasing = name.endsWith("increasing");
    long b = name.contains("strictly") ? -1 : 0;
    for (int i = 0; i + 1 < x.length; i++) {
      add(
          new long[] {1, -1},
          increasing ? new IntVar[] {x[i], x[i + 1]} : new IntVar[] {x[i + 1], x[i]},
          b,
          false);
    }
  }

  // count(x, y) + k <= c (le) or c + k <= count(x, y) (ge), with the count within 0..n: c is at
  // least k or at most n - k
  private void countRelationBound(Support support, ASTConstElem node, String name) {
    long n = support.getVarArray((SimpleNode) node.jjtGetChild(0)).length;
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    long k = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    functions.add(
        name.endsWith("_le")
            ? new long[] {ELEMENT_CONST, id(c), k, INF}
            : new long[] {ELEMENT_CONST, id(c), -INF, n - k});
  }

  // the probability p of chance_table is the sum of the weights of the scenarios that hold, that
  // of prob_mdd floor(scale * Pr) with Pr at most 1 (ProbMdd refuses a node whose probabilities
  // pass 1): within the sums of the negative and of the positive weights, or 0..scale
  private void probabilityBound(Support support, ASTConstElem node, String name) {
    IntVar p = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(8));
    if (name.equals("jacop_prob_mdd")) {
      long scale = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(7));
      functions.add(new long[] {ELEMENT_CONST, id(p), 0, scale});
      return;
    }
    int[] prob = support.getIntArray((SimpleNode) node.jjtGetChild(7));
    if (prob != null) {
      long[] sums = signedSums(prob);
      functions.add(new long[] {ELEMENT_CONST, id(p), sums[0], sums[1]});
    }
  }

  // the number of positions of x that hold one of the values of v: 0..n
  private void amongVarFunction(Support support, ASTConstElem node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar n = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    functions.add(new long[] {ELEMENT_CONST, id(n), 0, x.length});
  }

  // the violation counts the equal pairs (decomposition based, 0..n(n-1)/2), or the variables to
  // change (variable based, 0..n-1)
  private void softAlldiffFunction(Support support, ASTConstElem node) {
    long n = support.getVarArray((SimpleNode) node.jjtGetChild(0)).length;
    IntVar d = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    boolean pairs = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2)) != 0;
    functions.add(
        new long[] {ELEMENT_CONST, id(d), 0, pairs ? n * (n - 1) / 2 : Math.max(0, n - 1)});
  }

  // counts over the rows and the columns of the matrix x with the given columns: a row count is
  // within 0..columns, a column count within 0..rows
  private void cardinalityMatrixFunction(Support support, ASTConstElem node, String name) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    long columns = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int first = name.equals("jacop_cardinality_matrix") ? 3 : 2;
    if (columns > 0 && x.length % columns == 0) {
      for (IntVar c : support.getVarArray((SimpleNode) node.jjtGetChild(first))) {
        functions.add(new long[] {ELEMENT_CONST, id(c), 0, columns});
      }
      for (IntVar c : support.getVarArray((SimpleNode) node.jjtGetChild(first + 1))) {
        functions.add(new long[] {ELEMENT_CONST, id(c), 0, x.length / columns});
      }
    }
  }

  // the sum of the weights of some of the values: within the sums of the negative and of the
  // positive weights
  private void sumSetFunction(Support support, ASTConstElem node) {
    int[] w = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar total = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
    if (w != null) {
      long[] sums = signedSums(w);
      functions.add(new long[] {ELEMENT_CONST, id(total), sums[0], sums[1]});
    }
  }

  // the gcc is closed, so x takes the counted values index..index+m-1 (function() bounds the
  // counters)
  private void gccValues(Support support, ASTConstElem node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] counter = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    long index = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    for (IntVar v : x) {
      functions.add(new long[] {ELEMENT_CONST, id(v), index, index + counter.length - 1});
    }
  }

  // the bins of the items are those of the capacities, from the min bin
  private void binPackingCapacityFunction(Support support, ASTConstElem node) {
    IntVar[] bin = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] capacity = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    long first = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    if (capacity != null) {
      for (IntVar b : bin) {
        functions.add(new long[] {ELEMENT_CONST, id(b), first, first + capacity.length - 1});
      }
    }
  }

  // the bins of the items are those of the loads, from the min bin (function() bounds the loads)
  private void binPackingBins(Support support, ASTConstElem node) {
    IntVar[] load = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    long first = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    for (IntVar b : support.getVarArray((SimpleNode) node.jjtGetChild(0))) {
      functions.add(new long[] {ELEMENT_CONST, id(b), first, first + load.length - 1});
    }
  }

  // the successors of subcircuit_cost are nodes 1..n (function() bounds the cost)
  private void subcircuitSuccessors(Support support, ASTConstElem node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    for (IntVar v : x) {
      functions.add(new long[] {ELEMENT_CONST, id(v), 1, x.length});
    }
  }

  // next: nodes offset..offset+n-1; tour: 0 for a node left out or one of the tours; cost: the
  // cost of the arc of each node (its loop when left out), so within the sums of the least and the
  // largest costs of the rows; a tour's cost: some of those terms
  private void weightedSubcircuitsFunction(Support support, ASTConstElem node) {
    IntVar[] next = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] tour = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int[] d = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    IntVar[] tourCost = support.getVarArray((SimpleNode) node.jjtGetChild(3));
    IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(4));
    long offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(5));
    int n = next.length;
    for (IntVar v : next) {
      functions.add(new long[] {ELEMENT_CONST, id(v), offset, offset + n - 1});
    }
    for (IntVar v : tour) {
      functions.add(new long[] {ELEMENT_CONST, id(v), 0, tourCost.length});
    }
    long[] all = rowSums(d, n, false);
    long[] some = rowSums(d, n, true);
    if (all != null && n > 0) {
      functions.add(new long[] {ELEMENT_CONST, id(cost), all[0], all[1]});
      for (IntVar c : tourCost) {
        functions.add(new long[] {ELEMENT_CONST, id(c), some[0], some[1]});
      }
    }
  }

  // the nodes (source, target, root) of the graph built-ins are nodes of the graph, numbered from
  // the base (1..N for the spanning trees), and a weight is the sum of the weights of some edges
  private void graphBounds(Support support, ASTConstElem node, String name) {
    boolean spanning = name.endsWith("wst");
    boolean weighted = spanning || name.contains("bounded") || name.contains("steiner");
    int edgeStart = spanning ? 1 : 0;
    // the arguments after from, to (and w)
    int next = edgeStart + (weighted ? 3 : 2);
    int nodeVars =
        switch (name) {
          case "jacop_path", "jacop_dpath", "jacop_bounded_path", "jacop_bounded_dpath" -> 2;
          case "jacop_steiner", "jacop_wst" -> 0;
          default -> 1;
        };
    long first;
    long nodes;
    if (spanning) {
      first = 1;
      nodes = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(0));
    } else {
      first = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(node.jjtGetNumChildren() - 1));
      nodes = support.getVarArray((SimpleNode) node.jjtGetChild(next + nodeVars)).length;
    }
    for (int i = 0; i < nodeVars; i++) {
      IntVar v = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(next + i));
      functions.add(new long[] {ELEMENT_CONST, id(v), first, first + nodes - 1});
    }
    if (weighted) {
      int[] w = support.getIntArray((SimpleNode) node.jjtGetChild(edgeStart + 2));
      // K follows the node and edge arrays (only the edge array for the spanning trees)
      int k = next + nodeVars + (spanning ? 1 : 2);
      IntVar weight = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(k));
      if (w != null) {
        long[] sums = signedSums(w);
        functions.add(new long[] {ELEMENT_CONST, id(weight), sums[0], sums[1]});
      }
    }
  }

  // the variables of an automaton, a decision diagram or a stretch take its symbols (the labels
  // of the diagram, the values of the stretch); a cost of a word is the sum of one cost per letter
  private void symbolBounds(Support support, ASTConstElem node, String name) {
    IntVar[] x =
        support.getVarArray((SimpleNode) node.jjtGetChild(name.equals("jacop_stretch") ? 3 : 0));
    long[] symbols = symbolRange(support, node, name);
    if (symbols == null || x.length == 0) {
      return; // no values of a stretch, or the empty word: no letter, and the cost is 0 or none
    }
    for (IntVar v : x) {
      functions.add(new long[] {ELEMENT_CONST, id(v), symbols[0], symbols[1]});
    }
    if (name.startsWith("jacop_cost_")) {
      boolean regular = name.equals("jacop_cost_regular");
      int[] c = support.getIntArray((SimpleNode) node.jjtGetChild(regular ? 6 : 4));
      IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(regular ? 7 : 6));
      if (c != null && c.length > 0) {
        long n = x.length;
        functions.add(
            new long[] {
              ELEMENT_CONST,
              id(cost),
              n * Arrays.stream(c).min().getAsInt(),
              n * Arrays.stream(c).max().getAsInt()
            });
      }
    }
  }

  // the least and the largest symbol of an automaton, a decision diagram or a stretch; null for a
  // stretch without values
  private static long[] symbolRange(Support support, ASTConstElem node, String name) {
    return switch (name) {
      case "jacop_regular" -> {
        long low = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(6));
        yield new long[] {low, low + support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2)) - 1};
      }
      case "jacop_cost_regular" ->
          new long[] {1, support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2))};
      case "jacop_regular_set" -> regularSetRange(support.getSetLiteral(node, 2));
      case "jacop_regular_nfa" -> regularNfaRange(support, node);
      case "jacop_stretch" -> stretchRange(support.getIntArray((SimpleNode) node.jjtGetChild(0)));
      default -> diagramRange(support.getSetArray((SimpleNode) node.jjtGetChild(3)));
    };
  }

  private static long[] regularSetRange(IntDomain symbols) {
    return symbols.isEmpty() ? new long[] {1, 0} : new long[] {symbols.min(), symbols.max()};
  }

  private static long[] regularNfaRange(Support support, ASTConstElem node) {
    IntDomain symbols = support.getSetLiteral(node, 2);
    long first = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(7));
    long columns = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(8));
    if (symbols.isEmpty()) {
      return new long[] {first, first - 1};
    }
    return new long[] {
      Math.max(first, symbols.min()), Math.min(first + columns - 1, symbols.max())
    };
  }

  private static long[] stretchRange(int[] values) {
    if (values == null || values.length == 0) {
      return null;
    }
    return new long[] {
      Arrays.stream(values).min().getAsInt(), Arrays.stream(values).max().getAsInt()
    };
  }

  // the diagrams: the hull of the labels of the edges
  private static long[] diagramRange(IntDomain[] labels) {
    long low = Long.MAX_VALUE;
    long high = Long.MIN_VALUE;
    for (IntDomain label : labels) {
      if (!label.isEmpty()) {
        low = Math.min(low, label.min());
        high = Math.max(high, label.max());
      }
    }
    return low > high ? new long[] {1, 0} : new long[] {low, high};
  }

  // the sums over the rows of an n x n matrix of their least and of their largest entries, each
  // taken with 0 when zero is set (a row that may add nothing); null when d is no such matrix
  private static long[] rowSums(int[] d, int n, boolean zero) {
    if (d == null || (long) n * n != d.length) {
      return null;
    }
    long low = 0;
    long high = 0;
    for (int i = 0; i < n; i++) {
      long rowLow = zero || n == 0 ? 0 : Long.MAX_VALUE;
      long rowHigh = zero || n == 0 ? 0 : Long.MIN_VALUE;
      for (int j = 0; j < n; j++) {
        rowLow = Math.min(rowLow, d[i * n + j]);
        rowHigh = Math.max(rowHigh, d[i * n + j]);
      }
      low += rowLow;
      high += rowHigh;
    }
    return new long[] {low, high};
  }

  // the sums of the negative and of the positive weights, which bound a sum of some of them
  private static long[] signedSums(int[] w) {
    long negative = 0;
    long positive = 0;
    for (int wi : w) {
      negative += Math.min(0, wi);
      positive += Math.max(0, wi);
    }
    return new long[] {negative, positive};
  }

  // an element's index (the first argument) is an index of its array of n entries, which starts at
  // first: an index beyond it makes the element false
  private void elementIndex(Support support, ASTConstElem node, int n, long first) {
    if (n < 0) {
      return;
    }
    IntVar index = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    functions.add(
        n == 0
            ? new long[] {ELEMENT_CONST, id(index), 1, 0}
            : new long[] {ELEMENT_CONST, id(index), first, first + n - 1});
  }

  // the elements a set argument may hold: a constant set, or the upper bound of a set variable as
  // declared (read before any constraint is posted; a set declared over elements beyond JaCoP's
  // range disables every claim); null for a form not read here
  private static IntDomain setUpperBound(Support support, SimpleNode parent, int index) {
    SimpleNode node = (SimpleNode) parent.jjtGetChild(index);
    if (node instanceof ASTSetLiteral) {
      return support.getSetLiteral(parent, index);
    }
    if (!(node instanceof ASTScalarFlatExpr e)) {
      return null;
    }
    if (e.getType() == 2) {
      SetVar v = support.dictionary.getSetVariable(e.getIdent());
      return v == null ? support.dictionary.getSet(e.getIdent()) : v.domain.lub();
    }
    if (e.getType() == 3) {
      int i = e.getInt();
      SetVar[] a = support.dictionary.getSetVariableArrayOrNull(e.getIdent());
      if (a != null) {
        return i >= 0 && i < a.length ? a[i].domain.lub() : null;
      }
      IntDomain[] c = support.dictionary.getSetArray(e.getIdent());
      return c != null && i >= 0 && i < c.length ? c[i] : null;
    }
    return null;
  }

  // the terms of a float array argument, each a FloatVar or a Double constant; null for a form
  // this reading does not cover
  private static Object[] floatTerms(Support support, SimpleNode node) {
    if (node instanceof ASTScalarFlatExpr e) {
      FloatVar[] array =
          e.getType() == 2 ? support.dictionary.getVariableFloatArray(e.getIdent()) : null;
      return array == null ? null : Arrays.copyOf(array, array.length, Object[].class);
    }
    Object[] terms = new Object[node.jjtGetNumChildren()];
    for (int i = 0; i < terms.length; i++) {
      if (!(node.jjtGetChild(i) instanceof ASTScalarFlatExpr e)) {
        return null;
      }
      switch (e.getType()) {
        case 5 -> terms[i] = e.getFloat();
        case 2 -> {
          FloatVar v = support.dictionary.getFloatVariable(e.getIdent());
          terms[i] = v != null ? v : (Object) support.dictionary.getFloat(e.getIdent());
        }
        case 3 -> {
          FloatVar[] array = support.dictionary.getVariableFloatArray(e.getIdent());
          if (array == null || e.getInt() < 0 || e.getInt() >= array.length) {
            return null;
          }
          terms[i] = array[e.getInt()];
        }
        default -> {
          return null;
        }
      }
    }
    return terms;
  }

  // keeps a float row whose every term is a constant or the image of an integer variable
  private void floatRow(double[] a, Object[] terms, double b, boolean eq) {
    if (!Double.isFinite(b)) {
      return;
    }
    BigDecimal right = BigDecimal.valueOf(b);
    List<BigDecimal> c = new ArrayList<>();
    List<Integer> x = new ArrayList<>();
    for (int i = 0; i < a.length; i++) {
      if (!Double.isFinite(a[i])) {
        return;
      }
      if (a[i] == 0) {
        continue;
      }
      Integer image = terms[i] instanceof FloatVar f ? intImages.get(f) : null;
      if (terms[i] instanceof Double d && Double.isFinite(d)) {
        right = right.subtract(BigDecimal.valueOf(a[i]).multiply(BigDecimal.valueOf(d)));
      } else if (image != null) {
        c.add(BigDecimal.valueOf(a[i]));
        x.add(image);
      } else {
        return; // a float variable of its own: its bounds are not read
      }
    }
    floatCoefficients.add(c.toArray(new BigDecimal[0]));
    floatRowVars.add(x.stream().mapToInt(Integer::intValue).toArray());
    floatRhs.add(right);
    floatEqual.set(floatRhs.size() - 1, eq);
  }

  // the slack a bound from a float row is widened by, relative to the magnitudes summed: the rows
  // hold the doubles written for decimal constants, and float propagation accepts values within
  // its precision of a bound
  private static final BigDecimal SLACK = new BigDecimal("1e-6");
  private static final BigDecimal BIG_INF = BigDecimal.valueOf(INF);

  // bound propagation over the float rows: each integer x of a row with coefficient a gets
  // a * x <= b - (min of the other terms), widened outwards; false when some bounds cross
  private boolean propagateFloatRows(long[] lo, long[] hi, boolean[] changed) {
    for (int r = 0; r < floatRhs.size(); r++) {
      BigDecimal[] c = floatCoefficients.get(r);
      int[] x = floatRowVars.get(r);
      for (int direction = 0; direction < (floatEqual.get(r) ? 2 : 1); direction++) {
        // direction 1 reads the equal row as -sum(a * x) <= -b
        BigDecimal b = direction == 0 ? floatRhs.get(r) : floatRhs.get(r).negate();
        for (int i = 0; i < x.length; i++) {
          BigDecimal ai = direction == 0 ? c[i] : c[i].negate();
          BigDecimal others = BigDecimal.ZERO;
          BigDecimal magnitude = b.abs();
          boolean finite = true;
          for (int j = 0; j < x.length && finite; j++) {
            if (j == i) {
              continue;
            }
            BigDecimal aj = direction == 0 ? c[j] : c[j].negate();
            long v = aj.signum() > 0 ? lo[x[j]] : hi[x[j]];
            if (v <= -INF || v >= INF) {
              finite = false;
            } else {
              BigDecimal term = aj.multiply(BigDecimal.valueOf(v));
              others = others.add(term);
              magnitude = magnitude.add(term.abs());
            }
          }
          if (!finite) {
            continue;
          }
          // ai * x <= b - others + slack
          BigDecimal bound = b.subtract(others).add(SLACK.multiply(magnitude.add(BigDecimal.ONE)));
          if (ai.signum() > 0) {
            // rounded up, then down to an integer: never below the exact bound's floor
            BigDecimal q = bound.divide(ai, new MathContext(40, RoundingMode.CEILING));
            BigDecimal f = q.setScale(0, RoundingMode.FLOOR);
            if (f.compareTo(BIG_INF) < 0) {
              changed[0] |= lower(hi, x[i], f.max(BIG_INF.negate()).longValue());
            }
          } else {
            // dividing by a negative coefficient turns the bound into a lower one
            BigDecimal q = bound.divide(ai, new MathContext(40, RoundingMode.FLOOR));
            BigDecimal f = q.setScale(0, RoundingMode.CEILING);
            if (f.compareTo(BIG_INF.negate()) > 0) {
              changed[0] |= raise(lo, x[i], f.min(BIG_INF).longValue());
            }
          }
          if (lo[x[i]] > hi[x[i]]) {
            return false;
          }
        }
      }
    }
    return true;
  }

  private long[] withArgs(int kind, IntVar z, IntVar[] x) {
    long[] f = new long[2 + x.length];
    f[0] = kind;
    f[1] = id(z);
    for (int i = 0; i < x.length; i++) {
      f[2 + i] = id(x[i]);
    }
    return f;
  }

  // narrows the results of the functional constraints to the bounds of their arguments; false when
  // some bounds cross
  private boolean propagateFunctions(long[] lo, long[] hi, boolean[] changed) {
    for (long[] f : functions) {
      int z = (int) f[1];
      long[] bounds = forwards(f, lo, hi);
      changed[0] |= raise(lo, z, Math.max(-INF, bounds[0]));
      changed[0] |= lower(hi, z, Math.min(INF, bounds[1]));
      if (lo[z] > hi[z]
          || !backwards(f, lo, hi, changed)
          || !productBackwards(f, lo, hi, changed)) {
        return false;
      }
    }
    return true;
  }

  // the bounds of the result of a functional constraint by those of its arguments
  private static long[] forwards(long[] f, long[] lo, long[] hi) {
    return switch ((int) f[0]) {
      case TIMES -> productBounds(f, lo, hi);
      case MEET -> meetBounds(f, lo, hi);
      case MAX, MIN, HULL -> extremeBounds(f, lo, hi);
      case ABS -> absBounds(lo[(int) f[2]], hi[(int) f[2]]);
      case DIV -> {
        // |x div y| <= |x|
        int x = (int) f[2];
        long m = Math.max(Math.abs(lo[x]), Math.abs(hi[x]));
        yield new long[] {-m, m};
      }
      case MOD -> {
        // |x mod y| <= |x| and < |y|
        int x = (int) f[2];
        int y = (int) f[3];
        long m =
            Math.min(
                Math.max(Math.abs(lo[x]), Math.abs(hi[x])),
                Math.max(Math.abs(lo[y]), Math.abs(hi[y])));
        yield new long[] {-m, m};
      }
      case POW -> power(lo[(int) f[2]], hi[(int) f[2]], lo[(int) f[3]], hi[(int) f[3]]);
      default -> new long[] {f[2], f[3]};
    };
  }

  private static long[] productBounds(long[] f, long[] lo, long[] hi) {
    int x = (int) f[2];
    int y = (int) f[3];
    long[] p = {
      multiply(lo[x], lo[y]), multiply(lo[x], hi[y]), multiply(hi[x], lo[y]), multiply(hi[x], hi[y])
    };
    long low = Arrays.stream(p).min().getAsLong();
    long high = Arrays.stream(p).max().getAsLong();
    if (x == y && lo[x] <= 0 && hi[x] >= 0) {
      low = 0; // a square
    }
    return new long[] {low, high};
  }

  private static long[] meetBounds(long[] f, long[] lo, long[] hi) {
    long low = -INF;
    long high = INF;
    for (int i = 2; i < f.length; i++) {
      low = Math.max(low, lo[(int) f[i]]);
      high = Math.min(high, hi[(int) f[i]]);
    }
    return new long[] {low, high};
  }

  private static long[] extremeBounds(long[] f, long[] lo, long[] hi) {
    boolean max = f[0] == MAX;
    boolean min = f[0] == MIN;
    long low = max ? -INF : INF;
    long high = min ? INF : -INF;
    for (int i = 2; i < f.length; i++) {
      int x = (int) f[i];
      if (max) {
        low = Math.max(low, lo[x]);
        high = Math.max(high, hi[x]);
      } else if (min) {
        low = Math.min(low, lo[x]);
        high = Math.min(high, hi[x]);
      } else {
        low = Math.min(low, lo[x]);
        high = Math.max(high, hi[x]);
      }
    }
    return new long[] {low, high};
  }

  private static long[] absBounds(long low, long high) {
    long m = Math.max(Math.abs(low), Math.abs(high));
    if (low > 0) {
      return new long[] {low, m};
    }
    return new long[] {high < 0 ? -high : 0, m};
  }

  // narrows the factors of a product by its result (backwards reads the other functions): x * x =
  // z puts x within -r..r for r = floor(sqrt(max z)) when max z is finite (below INF); x * y = z
  // with z != 0 makes both factors nonzero, so each is at most |z| in magnitude (INF when z is
  // unbounded, which bounds nothing); false when some bounds cross
  private static boolean productBackwards(long[] f, long[] lo, long[] hi, boolean[] changed) {
    if (f[0] != TIMES) {
      return true;
    }
    int z = (int) f[1];
    int x = (int) f[2];
    int y = (int) f[3];
    if (x == y) {
      return squareBackwards(x, z, lo, hi, changed);
    }
    if (lo[z] > 0 || hi[z] < 0) {
      long m = Math.max(Math.abs(lo[z]), Math.abs(hi[z]));
      changed[0] |= lower(hi, x, m) | lower(hi, y, m);
      changed[0] |= raise(lo, x, -m) | raise(lo, y, -m);
      return lo[x] <= hi[x] && lo[y] <= hi[y];
    }
    return true;
  }

  private static boolean squareBackwards(int x, int z, long[] lo, long[] hi, boolean[] changed) {
    if (hi[z] < 0) {
      return false;
    }
    if (hi[z] >= INF) {
      return true; // an unbounded square bounds no factor
    }
    long r = (long) Math.sqrt((double) hi[z]);
    while (r * r > hi[z]) {
      r--;
    }
    while ((r + 1) * (r + 1) <= hi[z]) {
      r++;
    }
    changed[0] |= lower(hi, x, r);
    changed[0] |= raise(lo, x, -r);
    return lo[x] <= hi[x];
  }

  // narrows the arguments of a functional constraint by its result: each argument of a maximum
  // is at most the result and the only one that can reach it is the maximum (dually for a
  // minimum), |x| = z puts x within -z..z, and x div d = z with a constant d != 0 puts x within
  // d * z -+ (|d| - 1); false when some bounds cross
  private static boolean backwards(long[] f, long[] lo, long[] hi, boolean[] changed) {
    int z = (int) f[1];
    switch ((int) f[0]) {
      case MAX, MIN -> {
        boolean max = f[0] == MAX;
        int reaching = 0;
        int last = -1;
        for (int i = 2; i < f.length; i++) {
          int x = (int) f[i];
          changed[0] |= max ? lower(hi, x, hi[z]) : raise(lo, x, lo[z]);
          if (max ? hi[x] >= lo[z] : lo[x] <= hi[z]) {
            reaching++;
            last = x;
          }
          if (lo[x] > hi[x]) {
            return false;
          }
        }
        if (reaching == 1) {
          changed[0] |= max ? raise(lo, last, lo[z]) : lower(hi, last, hi[z]);
          return lo[last] <= hi[last];
        }
        return true;
      }
      case ABS -> {
        int x = (int) f[2];
        changed[0] |= lower(hi, x, hi[z]);
        changed[0] |= raise(lo, x, -hi[z]);
        return lo[x] <= hi[x];
      }
      case DIV -> {
        int x = (int) f[2];
        int y = (int) f[3];
        long d = lo[y];
        if (d != hi[y] || d == 0 || x == z || x == y || y == z) {
          return true;
        }
        long r = Math.abs(d) - 1;
        long a = multiply(d, lo[z]);
        long b = multiply(d, hi[z]);
        changed[0] |= raise(lo, x, Math.max(-INF, add(Math.min(a, b), -r)));
        changed[0] |= lower(hi, x, Math.min(INF, add(Math.max(a, b), r)));
        return lo[x] <= hi[x];
      }
      default -> {
        return true;
      }
    }
  }

  // a row over ids, added after the constraints are read: its variables count as occurring in a
  // constraint that is no row, which the reification or clause that states it is
  private void addRow(long[] c, int[] ix, long b, boolean eq) {
    coefficients.add(c);
    rowVars.add(ix);
    rhs.add(new long[] {b});
    equal.set(coefficients.size() - 1, eq);
  }

  private void add(long[] c, IntVar[] x, long b, boolean eq) {
    int[] ix = new int[x.length];
    for (int i = 0; i < x.length; i++) {
      ix[i] = id(x[i]);
    }
    coefficients.add(c);
    rowVars.add(ix);
    rhs.add(new long[] {b});
    equal.set(coefficients.size() - 1, eq);
  }

  // every variable a constraint names, also through arrays; more than it uses is safe
  private void occurrences(Support support, Node node, List<IntVar> out) {
    if (node instanceof ASTScalarFlatExpr e && (e.getType() == 2 || e.getType() == 3)) {
      IntVar[] array = support.dictionary.getDeclaredVariableArray(e.getIdent());
      if (array != null && e.getType() == 3 && e.getInt() >= 0 && e.getInt() < array.length) {
        // an element names itself only: the whole array made n constraints over the elements of
        // an array of n variables load in quadratic time
        out.add(array[e.getInt()]);
      } else if (array != null) {
        out.addAll(Arrays.asList(array));
      } else {
        IntVar v = support.dictionary.getVariable(e);
        if (v != null) {
          out.add(v);
        }
      }
    }
    for (int i = 0; i < node.jjtGetNumChildren(); i++) {
      occurrences(support, node.jjtGetChild(i), out);
    }
  }

  /**
   * Tells whether the narrowing cut off no solution of the model whose objective is within the
   * given bounds.
   *
   * @param objective the variable of the objective, or null
   * @param low the least value of the objective of the solutions that matter
   * @param high the largest value of the objective of the solutions that matter
   * @return true if every such solution maps to a solution of the narrowed model with the same
   *     objective value.
   */
  public boolean harmless(IntVar objective, long low, long high) {
    if (keptWithinRange()) {
      // bounds on the objective only narrow the propagated bounds further
      return true;
    }
    int n = vars.size();
    long[] lo = Arrays.copyOf(declaredLow, n);
    long[] hi = Arrays.copyOf(declaredHigh, n);
    Integer objectiveId = objective == null ? null : ids.get(objective);
    if (objectiveId != null) {
      lo[objectiveId] = Math.max(lo[objectiveId], Math.max(-INF, low));
      hi[objectiveId] = Math.min(hi[objectiveId], Math.min(INF, high));
    } else if (objective != null && (low > -INF || high < INF)) {
      // the objective occurs in no row: its own declared bound decides
      long[] b = declared.apply(objective);
      if (Math.max(b[0], low) > Math.min(b[1], high)) {
        return true;
      }
    }
    if (!propagate(lo, hi)) {
      return true; // no solution of the model has such an objective
    }
    List<Integer> moved = new ArrayList<>();
    for (int id : clamped) {
      if (saturated.contains(vars.get(id))) {
        continue;
      }
      boolean cutLow = declaredLow[id] < IntDomain.MIN_INT;
      boolean cutHigh = declaredHigh[id] > IntDomain.MAX_INT;
      boolean lowKept = !cutLow || lo[id] >= IntDomain.MIN_INT;
      boolean highKept = !cutHigh || hi[id] <= IntDomain.MAX_INT;
      if (!lowKept || !highKept) {
        moved.add(id);
      }
    }
    for (int id : moved) {
      if (!movable(id, objectiveId, lo, hi, moved) && !freeFactor(id, objectiveId, lo, hi)) {
        return false;
      }
    }
    return true;
  }

  /**
   * A narrowed variable c cut on its high side that matters only through a product p = f * c with f
   * >= 0, while p stays within the range: in a solution with c beyond the range, f >= 1 would give
   * c <= f * c = p <= MAX_INT, so f = 0 and p = 0 whatever c is, and c can take its least value
   * instead. Rules: c is not the objective, is cut on its high side only (lo[c] within the range),
   * occurs in no constraint but that int_times (with f and p other variables) and rows over c and
   * fixed variables (which its least value satisfies), f has lo[f] >= 0 and stays within the range,
   * and p stays within the range.
   */
  private boolean freeFactor(int c, Integer objectiveId, long[] lo, long[] hi) {
    if (objectiveId != null && objectiveId == c || otherOccurrences.get(c)[0] != 1) {
      return false;
    }
    if (lo[c] < IntDomain.MIN_INT || lo[c] > IntDomain.MAX_INT || hi[c] <= IntDomain.MAX_INT) {
      return false;
    }
    if (narrowedDomains.get(c).max() < lo[c]) {
      return false; // a list domain with no value from the least one within the range
    }
    for (int r : rowsOf.get(c)) {
      long[] a = coefficients.get(r);
      int[] x = rowVars.get(r);
      long sum = 0;
      for (int i = 0; i < x.length; i++) {
        if (x[i] != c && lo[x[i]] != hi[x[i]]) {
          return false; // a row over c and a variable that is not fixed
        }
        // c takes its least value, the other variables are fixed
        long term = multiply(a[i], lo[x[i]]);
        sum += term;
        if (Math.abs(term) >= INF || Math.abs(sum) > 2 * INF) {
          return false; // beyond what is summed exactly
        }
      }
      long b = rhs.get(r)[0];
      if (equal.get(r) ? sum != b : sum > b) {
        return false; // the least value of c does not satisfy the row
      }
    }
    long[] product = null;
    for (long[] f : functions) {
      for (int i = 1; i < f.length && f[0] != ELEMENT_CONST; i++) {
        if (f[i] == c) {
          if (product != null || f[0] != TIMES || i == 1) {
            return false; // c in another function, or the result of one
          }
          product = f;
        }
      }
    }
    if (product == null) {
      return false;
    }
    int p = (int) product[1];
    int factor = product[2] == c ? (int) product[3] : (int) product[2];
    if (product[2] == product[3] || p == factor || p == c) {
      return false;
    }
    return lo[factor] >= 0
        && hi[factor] <= IntDomain.MAX_INT
        && lo[p] >= IntDomain.MIN_INT
        && hi[p] <= IntDomain.MAX_INT;
  }

  // whether the rows and functions keep every narrowed variable within JaCoP's range, whatever
  // the objective; computed once, as the solver asks again at every better solution
  private volatile Boolean keptWithinRange;

  private boolean keptWithinRange() {
    Boolean kept = keptWithinRange;
    if (kept == null) {
      long[] lo = Arrays.copyOf(declaredLow, vars.size());
      long[] hi = Arrays.copyOf(declaredHigh, vars.size());
      kept = true;
      if (propagate(lo, hi)) {
        for (int id : clamped) {
          if (!saturated.contains(vars.get(id))
              && (lo[id] < IntDomain.MIN_INT || hi[id] > IntDomain.MAX_INT)) {
            kept = false;
            break;
          }
        }
      }
      keptWithinRange = kept;
    }
    return kept;
  }

  /**
   * Tells whether the rows keep every narrowed variable within JaCoP's range, so that the narrowing
   * cut off no solution at all. A solution whose cut values harmless() moves to the end of the
   * range is another solution, which an enumeration of all solutions misses.
   *
   * @return true if no solution of the model has a value beyond the range.
   */
  public boolean noSolutionCut() {
    long[] lo = Arrays.copyOf(declaredLow, vars.size());
    long[] hi = Arrays.copyOf(declaredHigh, vars.size());
    if (!propagate(lo, hi)) {
      return true;
    }
    for (int id : clamped) {
      if (lo[id] < IntDomain.MIN_INT || hi[id] > IntDomain.MAX_INT) {
        return false;
      }
    }
    return true;
  }

  // a narrowed variable whose cut values can be replaced by the end of JaCoP's range
  private boolean movable(int id, Integer objectiveId, long[] lo, long[] hi, List<Integer> moved) {
    if (objectiveId != null && objectiveId == id || otherOccurrences.get(id)[0] > 0) {
      return false;
    }
    boolean cutLow = lo[id] < IntDomain.MIN_INT;
    boolean cutHigh = hi[id] > IntDomain.MAX_INT;
    if (cutLow && cutHigh) {
      // moving one way breaks the rows the other way needs
      return rowsOf.get(id).isEmpty();
    }
    // the value the cut ones move to, which the variable's own bounds must allow
    long to = cutHigh ? IntDomain.MAX_INT : IntDomain.MIN_INT;
    if (to < lo[id] || to > hi[id]) {
      return false;
    }
    if (!rowsOf.get(id).isEmpty() && !narrowedDomains.get(id).contains((int) to)) {
      // a list domain without the end of the range: no value of it need satisfy the rows
      return false;
    }
    for (int r : rowsOf.get(id)) {
      if (equal.get(r)) {
        return false;
      }
      long[] c = coefficients.get(r);
      int[] x = rowVars.get(r);
      long a = 0;
      long rest = 0;
      for (int i = 0; i < x.length; i++) {
        if (x[i] == id) {
          a = add(a, c[i]);
        } else {
          if (moved.contains(x[i])) {
            return false; // another variable of the row moves too
          }
          long term = termMax(c[i], lo[x[i]], hi[x[i]]);
          rest += term;
          if (term >= INF || Math.abs(rest) > 2 * INF) {
            return false; // the other terms reach no bound summed exactly
          }
        }
      }
      // moving towards the cut side must not raise the row: a <= 0 when cut high, a >= 0 when low
      if (cutHigh ? a > 0 : a < 0) {
        return false;
      }
      if (multiply(a, to) + rest > rhs.get(r)[0]) {
        return false;
      }
    }
    return true;
  }

  // bound propagation over the rows; false when some bounds cross
  private boolean propagate(long[] lo, long[] hi) {
    int rows = coefficients.size();
    for (int round = 0; round < MAX_ROUNDS; round++) {
      boolean changed = false;
      for (int r = 0; r < rows; r++) {
        long[] c = coefficients.get(r);
        int[] x = rowVars.get(r);
        long b = rhs.get(r)[0];
        int k = x.length;
        // sums of the finite term bounds and the number of infinite ones
        // exact sums while they stay within 2 * INF; a sum beyond that counts as infinite, since a
        // sum clamped to INF minus one of its terms is no bound on the other terms
        long minSum = 0;
        long maxSum = 0;
        int minInf = 0;
        int maxInf = 0;
        long[] tMin = new long[k];
        long[] tMax = new long[k];
        for (int i = 0; i < k; i++) {
          tMin[i] = termMin(c[i], lo[x[i]], hi[x[i]]);
          tMax[i] = termMax(c[i], lo[x[i]], hi[x[i]]);
          if (tMin[i] <= -INF) {
            minInf++;
          } else if (minInf < k + 1) {
            minSum += tMin[i];
            if (Math.abs(minSum) > 2 * INF) {
              minInf = k + 1;
            }
          }
          if (tMax[i] >= INF) {
            maxInf++;
          } else if (maxInf < k + 1) {
            maxSum += tMax[i];
            if (Math.abs(maxSum) > 2 * INF) {
              maxInf = k + 1;
            }
          }
        }
        for (int i = 0; i < k; i++) {
          if (c[i] == 0) {
            continue;
          }
          // c[i] * x[i] <= b - (min of the other terms)
          int othersInf = minInf - (tMin[i] <= -INF ? 1 : 0);
          if (othersInf == 0) {
            long others = tMin[i] <= -INF ? minSum : minSum - tMin[i];
            long bound = b - others;
            if (bound < INF && bound > -INF) {
              changed |=
                  c[i] > 0
                      ? lower(hi, x[i], Math.floorDiv(bound, c[i]))
                      : raise(lo, x[i], ceilDiv(bound, c[i]));
            }
          }
          if (equal.get(r)) {
            // c[i] * x[i] >= b - (max of the other terms)
            int othersMaxInf = maxInf - (tMax[i] >= INF ? 1 : 0);
            if (othersMaxInf == 0) {
              long others = tMax[i] >= INF ? maxSum : maxSum - tMax[i];
              long bound = b - others;
              if (bound < INF && bound > -INF) {
                changed |=
                    c[i] > 0
                        ? raise(lo, x[i], ceilDiv(bound, c[i]))
                        : lower(hi, x[i], Math.floorDiv(bound, c[i]));
              }
            }
          }
          if (lo[x[i]] > hi[x[i]]) {
            return false;
          }
        }
      }
      for (int[] p : declaredEqual) {
        boolean raisedFirst = raise(lo, p[0], lo[p[1]]);
        boolean loweredFirst = lower(hi, p[0], hi[p[1]]);
        boolean raisedSecond = raise(lo, p[1], lo[p[0]]);
        boolean loweredSecond = lower(hi, p[1], hi[p[0]]);
        changed |= raisedFirst || loweredFirst || raisedSecond || loweredSecond;
        if (lo[p[0]] > hi[p[0]]) {
          return false;
        }
      }
      boolean[] functionChanged = {false};
      if (!propagateFunctions(lo, hi, functionChanged)
          || !propagateFloatRows(lo, hi, functionChanged)
          || !propagateDisjunctions(lo, hi, functionChanged)) {
        return false;
      }
      if (!changed && !functionChanged[0]) {
        break;
      }
    }
    return true;
  }

  private static boolean lower(long[] hi, int v, long bound) {
    if (bound < hi[v]) {
      hi[v] = bound;
      return true;
    }
    return false;
  }

  private static boolean raise(long[] lo, int v, long bound) {
    if (bound > lo[v]) {
      lo[v] = bound;
      return true;
    }
    return false;
  }

  private static long ceilDiv(long a, long b) {
    return -Math.floorDiv(-a, b);
  }

  // saturating sum of two values within [-INF, INF]
  static long add(long a, long b) {
    long s = a + b; // no overflow: both are at most INF = Long.MAX_VALUE / 4 in magnitude
    return Math.clamp(s, -INF, INF);
  }

  // saturating product
  // bounds of x^e for x in xLow..xHigh and a fixed exponent e >= 0; unbounded otherwise
  private static long[] power(long xLow, long xHigh, long eLow, long eHigh) {
    if (eLow != eHigh || eLow < 0 || eLow > 64) {
      return new long[] {-INF, INF};
    }
    long low = 1;
    long high = 1;
    long a = Math.max(Math.abs(xLow), Math.abs(xHigh));
    for (int i = 0; i < eLow; i++) {
      high = multiply(high, a);
    }
    if (eLow == 0) {
      return new long[] {1, 1};
    }
    if (eLow % 2 == 0) {
      // even: from the value nearest zero to the largest magnitude
      long near = xLow <= 0 && xHigh >= 0 ? 0 : Math.min(Math.abs(xLow), Math.abs(xHigh));
      for (int i = 0; i < eLow; i++) {
        low = multiply(low, near);
      }
      return new long[] {low, high};
    }
    // odd: increasing
    low = xLow;
    high = xHigh;
    for (int i = 1; i < eLow; i++) {
      low = multiply(low, xLow);
      high = multiply(high, xHigh);
    }
    return new long[] {low, high};
  }

  static long multiply(long a, long b) {
    if (a == 0 || b == 0) {
      return 0;
    }
    long p;
    try {
      p = Math.multiplyExact(a, b);
    } catch (ArithmeticException _) {
      return (a > 0) == (b > 0) ? INF : -INF;
    }
    if (Math.abs(a) >= INF || Math.abs(b) >= INF) {
      return (a > 0) == (b > 0) ? INF : -INF;
    }
    return Math.clamp(p, -INF, INF);
  }

  private static long termMin(long c, long lo, long hi) {
    return multiply(c, c >= 0 ? lo : hi);
  }

  private static long termMax(long c, long lo, long hi) {
    return multiply(c, c >= 0 ? hi : lo);
  }
}
