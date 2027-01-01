/*
 * XcspReaderTest.java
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

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.TimeUnit;
import java.util.function.Predicate;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.jacop.fz.Fz2jacop;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

/**
 * Checks the native XCSP3 reader construct by construct: each small instance is read, solved for
 * all solutions and compared with the solutions of the relation enumerated over the variables.
 */
@Timeout(120)
class XcspReaderTest {

  @TempDir Path tmp;

  private static final Pattern INT = Pattern.compile("-?\\d+|true|false");

  /** Variables x0..x(n-1) with the domain lo..hi each. */
  private static String vars(int n, int lo, int hi) {
    return "<array id=\"x\" size=\"[" + n + "]\"> " + lo + ".." + hi + " </array>";
  }

  private void check(
      String variables, String constraints, int n, int lo, int hi, Predicate<int[]> relation)
      throws IOException {
    int[][] doms = new int[n][];
    for (int i = 0; i < n; i++) {
      doms[i] = new int[hi - lo + 1];
      for (int v = lo; v <= hi; v++) {
        doms[i][v - lo] = v;
      }
    }
    check(variables, constraints, doms, relation);
  }

  private void check(String variables, String constraints, int[][] doms, Predicate<int[]> relation)
      throws IOException {
    String xml =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
            + variables
            + "</variables><constraints>"
            + constraints
            + "</constraints></instance>";
    Set<String> expected = new TreeSet<>();
    enumerate(doms, new int[doms.length], 0, relation, expected);
    Set<String> actual = solve(xml);
    assertEquals(expected, actual, "solutions of\n" + xml);
  }

  private static void enumerate(
      int[][] doms, int[] t, int i, Predicate<int[]> relation, Set<String> out) {
    if (i == doms.length) {
      if (relation.test(t)) {
        out.add(Arrays.toString(t));
      }
      return;
    }
    for (int v : doms[i]) {
      t[i] = v;
      enumerate(doms, t, i + 1, relation, out);
    }
  }

  private Set<String> solve(String xml) throws IOException {
    Path in = tmp.resolve("model.xml");
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(in, xml, StandardCharsets.UTF_8);
    PrintStream originalOut = System.out;
    ByteArrayOutputStream read = new ByteArrayOutputStream();
    try {
      System.setOut(new PrintStream(read, true, StandardCharsets.UTF_8));
      Xcsp2jacop.run(new String[] {"--fzn", fzn.toString(), "--fzn-only", in.toString()});
    } finally {
      System.setOut(originalOut);
    }
    assertTrue(Files.exists(fzn), "no FlatZinc model: " + read.toString(StandardCharsets.UTF_8));
    ByteArrayOutputStream captured = new ByteArrayOutputStream();
    try {
      System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
      new Fz2jacop().callMain(new String[] {"-a", fzn.toString()});
    } finally {
      System.setOut(originalOut);
    }
    List<String> lines = captured.toString(StandardCharsets.UTF_8).lines().toList();
    Set<String> solutions = new TreeSet<>();
    if (lines.contains("=====UNSATISFIABLE=====")) {
      return solutions;
    }
    assertTrue(
        lines.contains("=========="),
        "search did not complete: " + lines + "\n" + Files.readString(fzn));
    List<Integer> current = new ArrayList<>();
    for (String line : lines) {
      String l = line.trim();
      if (l.equals("----------")) {
        solutions.add(current.toString());
        current.clear();
      } else if (l.contains("=") && !l.startsWith("=") && !l.startsWith("%")) {
        String value = l.substring(l.indexOf('=') + 1);
        if (value.contains("[")) {
          value = value.substring(value.indexOf('['));
        }
        Matcher m = INT.matcher(value);
        while (m.find()) {
          String g = m.group();
          current.add(g.equals("true") ? 1 : g.equals("false") ? 0 : Integer.parseInt(g));
        }
      }
    }
    return solutions;
  }

  @Test
  void unaryBounds() throws IOException {
    // ge(x,1) of a variable 0..3 posted alone and inside a disjunction
    check(
        vars(2, 0, 3),
        "<intension> ge(x[0],1) </intension><intension> or(eq(x[0],3),ge(x[1],2)) </intension>",
        2,
        0,
        3,
        t -> t[0] >= 1 && (t[0] == 3 || t[1] >= 2));
    check(
        vars(2, -3, 3),
        "<intension> or(gt(mul(-2,x[0]),3),le(mul(3,x[1]),-4)) </intension>",
        2,
        -3,
        3,
        t -> -2 * t[0] > 3 || 3 * t[1] <= -4);
    check(
        vars(2, -3, 3),
        "<intension> ge(mul(-2,x[0]),3) </intension><intension> lt(add(x[1],x[1]),-1) </intension>",
        2,
        -3,
        3,
        t -> -2 * t[0] >= 3 && 2 * t[1] < -1);
  }

  @Test
  void arithmetic() throws IOException {
    check(
        vars(3, -3, 3),
        "<intension> eq(x[2],mod(x[0],x[1])) </intension>",
        3,
        -3,
        3,
        t -> t[1] != 0 && t[2] == t[0] % t[1]);
    check(
        vars(3, -3, 3),
        "<intension> eq(x[2],div(x[0],x[1])) </intension>",
        3,
        -3,
        3,
        t -> t[1] != 0 && t[2] == t[0] / t[1]);
    check(
        vars(3, -3, 3),
        "<intension> eq(dist(x[0],x[1]),abs(x[2])) </intension>",
        3,
        -3,
        3,
        t -> Math.abs(t[0] - t[1]) == Math.abs(t[2]));
    check(
        vars(3, -2, 3),
        "<intension> le(add(mul(x[0],x[1]),sqr(x[2])),2) </intension>",
        3,
        -2,
        3,
        t -> t[0] * t[1] + t[2] * t[2] <= 2);
    check(
        vars(3, -2, 3),
        "<intension> eq(x[0],max(x[1],x[2],1)) </intension>",
        3,
        -2,
        3,
        t -> t[0] == Math.max(Math.max(t[1], t[2]), 1));
    check(
        vars(3, -2, 3),
        "<intension> eq(x[0],if(lt(x[1],x[2]),x[1],add(x[2],1))) </intension>",
        3,
        -2,
        3,
        t -> t[0] == (t[1] < t[2] ? t[1] : t[2] + 1));
    check(
        vars(2, -2, 2),
        "<intension> eq(pow(x[0],2),add(x[1],2)) </intension>",
        2,
        -2,
        2,
        t -> t[0] * t[0] == t[1] + 2);
  }

  @Test
  void logic() throws IOException {
    check(
        vars(3, 0, 2),
        "<intension> imp(eq(x[0],1),and(ne(x[1],x[2]),in(x[2],set(0,2)))) </intension>",
        3,
        0,
        2,
        t -> t[0] != 1 || t[1] != t[2] && (t[2] == 0 || t[2] == 2));
    check(
        vars(3, 0, 2),
        "<intension> xor(eq(x[0],1),lt(x[1],x[2]),notin(x[0],set(2))) </intension>",
        3,
        0,
        2,
        t -> (t[0] == 1 ^ t[1] < t[2] ^ t[0] != 2));
    check(
        vars(3, 0, 2),
        "<intension> iff(eq(x[0],1),lt(x[1],x[2])) </intension>",
        3,
        0,
        2,
        t -> t[0] == 1 == t[1] < t[2]);
    check(
        vars(3, 0, 1),
        "<intension> eq(add(x[0],x[1]),x[2]) </intension>",
        3,
        0,
        1,
        t -> t[0] + t[1] == t[2]);
    check(
        vars(3, 0, 1),
        "<intension> or(x[0],not(x[1]),and(x[2],x[0])) </intension>",
        3,
        0,
        1,
        t -> t[0] == 1 || t[1] == 0);
    check(
        vars(3, 0, 2),
        "<intension> eq(x[0],x[1],x[2]) </intension>",
        3,
        0,
        2,
        t -> t[0] == t[1] && t[1] == t[2]);
  }

  @Test
  void naryComparisonsInLiterals() throws IOException {
    // RotatingRostering of XCSP 2025
    check(
        vars(4, 0, 2),
        "<intension> imp(eq(x[0],x[1],x[2]),ne(x[0],x[3])) </intension>",
        4,
        0,
        2,
        t -> !(t[0] == t[1] && t[1] == t[2]) || t[0] != t[3]);
    check(
        vars(4, 0, 2),
        "<group><intension> imp(eq(%0,%1,%2),ne(%0,%3)) </intension><args> x[0] x[1] x[2] x[3] </args>"
            + "<args> x[1] x[2] x[3] x[0] </args></group>",
        4,
        0,
        2,
        t ->
            (!(t[0] == t[1] && t[1] == t[2]) || t[0] != t[3])
                && (!(t[1] == t[2] && t[2] == t[3]) || t[1] != t[0]));
  }

  /**
   * A domain beyond JaCoP's integer range is cut, so no UNSATISFIABLE is claimed; an OPTIMUM only
   * when the objective alone lost values worse than its solutions.
   */
  @Test
  void clippedDomainsClaimNoProof() throws IOException {
    String csp =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0..9999999999 </var></variables>"
            + "<constraints><intension> gt(x,1000000000) </intension></constraints></instance>";
    assertTrue(competitionOutput(csp).contains("s UNKNOWN"), competitionOutput(csp));
    String cop =
        "<instance format=\"XCSP3\" type=\"COP\"><variables><var id=\"x\"> 0..9999999999 </var></variables>"
            + "<constraints><intension> lt(x,5000000000) </intension></constraints><objectives><minimize> x </minimize></objectives></instance>";
    String out = competitionOutput(cop);
    assertTrue(out.contains("s OPTIMUM FOUND") && out.contains("o 0"), out);
  }

  private String competitionOutput(String xml) throws IOException {
    Path in = tmp.resolve("model.xml");
    Files.writeString(in, xml, StandardCharsets.UTF_8);
    PrintStream originalOut = System.out;
    ByteArrayOutputStream captured = new ByteArrayOutputStream();
    try {
      System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
      Xcsp2jacop.run(new String[] {"-t", "10000", in.toString()});
    } finally {
      System.setOut(originalOut);
    }
    return captured.toString(StandardCharsets.UTF_8);
  }

  @Test
  void extension() throws IOException {
    check(
        vars(3, 0, 2),
        "<extension><list> x[] </list><supports> (0,*,1)(2,1,*)(1,1,1) </supports></extension>",
        3,
        0,
        2,
        t ->
            t[0] == 0 && t[2] == 1
                || t[0] == 2 && t[1] == 1
                || t[0] == 1 && t[1] == 1 && t[2] == 1);
    // rows outside the domains are dropped and the domains narrowed to the columns
    check(
        vars(3, 0, 3),
        "<intension> eq(x[0],1) </intension><group><extension><list> %0 %1 </list>"
            + "<supports> (0,1)(1,2)(1,3)(2,0)(3,3)(2,*) </supports>"
            + "</extension><args> x[0] x[1] </args><args> x[1] x[2] </args></group>",
        3,
        0,
        3,
        t -> t[0] == 1 && (t[1] == 2 || t[1] == 3) && (t[1] == 2 || t[2] == 3));
    check(
        vars(3, 0, 2),
        "<extension><list> x[] </list><conflicts> (0,*,1)(2,1,2) </conflicts></extension>",
        3,
        0,
        2,
        t -> !(t[0] == 0 && t[2] == 1) && !(t[0] == 2 && t[1] == 1 && t[2] == 2));
    check(
        vars(2, 0, 5),
        "<extension><list> x[0] </list><supports> 1 3..4 </supports></extension>",
        2,
        0,
        5,
        t -> t[0] == 1 || t[0] == 3 || t[0] == 4);
  }

  @Test
  void sumsAndCounts() throws IOException {
    check(
        vars(4, 0, 3),
        "<sum><list> x[] </list><coeffs> 1x2 2 -1 </coeffs><condition> (in,2..4) </condition></sum>",
        4,
        0,
        3,
        t -> t[0] + t[1] + 2 * t[2] - t[3] >= 2 && t[0] + t[1] + 2 * t[2] - t[3] <= 4);
    check(
        vars(4, 0, 3),
        "<count><list> x[0..2] </list><values> 1 2 </values><condition> (eq,x[3]) </condition></count>",
        4,
        0,
        3,
        t ->
            (t[0] == 1 || t[0] == 2 ? 1 : 0)
                    + (t[1] == 1 || t[1] == 2 ? 1 : 0)
                    + (t[2] == 1 || t[2] == 2 ? 1 : 0)
                == t[3]);
    check(
        vars(4, 0, 3),
        "<count><list> eq(x[0],add(x[1],1)) lt(x[2],x[1]) </list><values> 1 </values><condition> (eq,x[3]) </condition></count>",
        4,
        0,
        3,
        t -> (t[0] == t[1] + 1 ? 1 : 0) + (t[2] < t[1] ? 1 : 0) == t[3]);
    check(
        vars(4, 0, 3),
        "<nValues><list> x[0..2] </list><condition> (eq,x[3]) </condition></nValues>",
        4,
        0,
        3,
        t -> Arrays.stream(t, 0, 3).distinct().count() == t[3]);
    check(
        vars(4, 0, 2),
        "<cardinality><list> x[0..2] </list><values closed=\"true\"> 0 1 </values><occurs> x[3] 1 </occurs></cardinality>",
        4,
        0,
        2,
        t ->
            Arrays.stream(t, 0, 3).allMatch(v -> v <= 1)
                && Arrays.stream(t, 0, 3).filter(v -> v == 0).count() == t[3]
                && Arrays.stream(t, 0, 3).filter(v -> v == 1).count() == 1);
  }

  @Test
  void globals() throws IOException {
    check(
        vars(3, 0, 2),
        "<allDifferent> x[] </allDifferent>",
        3,
        0,
        2,
        t -> t[0] != t[1] && t[1] != t[2] && t[0] != t[2]);
    check(
        vars(3, 0, 2),
        "<allDifferent><list> x[] </list><except> 0 </except></allDifferent>",
        3,
        0,
        2,
        t ->
            (t[0] == 0 || t[1] == 0 || t[0] != t[1])
                && (t[1] == 0 || t[2] == 0 || t[1] != t[2])
                && (t[0] == 0 || t[2] == 0 || t[0] != t[2]));
    check(
        vars(3, 0, 2),
        "<ordered><list> x[] </list><operator> le </operator></ordered>",
        3,
        0,
        2,
        t -> t[0] <= t[1] && t[1] <= t[2]);
    check(
        vars(4, 0, 2),
        "<maximum><list> x[0..2] </list><condition> (eq,x[3]) </condition></maximum>",
        4,
        0,
        2,
        t -> Math.max(t[0], Math.max(t[1], t[2])) == t[3]);
    check(
        vars(4, 0, 2),
        "<element><list startIndex=\"0\"> x[0..2] </list><index> x[3] </index><value> 1 </value></element>",
        4,
        0,
        2,
        t -> t[t[3]] == 1);
    check(
        vars(4, 0, 3),
        "<element><list> x[0..2] </list><value> x[3] </value></element>",
        4,
        0,
        3,
        t -> t[0] == t[3] || t[1] == t[3] || t[2] == t[3]);
    check(
        vars(4, 0, 1),
        "<lex><list> x[0..1] </list><list> x[2..3] </list><operator> lt </operator></lex>",
        4,
        0,
        1,
        t -> t[0] < t[2] || t[0] == t[2] && t[1] < t[3]);
    check(
        vars(6, 0, 2),
        "<lex><list> x[0..1] </list><list> x[2..3] </list><list> x[4..5] </list><operator> le </operator></lex>",
        6,
        0,
        2,
        t -> Arrays.compare(t, 0, 2, t, 2, 4) <= 0 && Arrays.compare(t, 2, 4, t, 4, 6) <= 0);
    check(
        "<array id=\"y\" size=\"[2][3]\"> 0..1 </array>",
        "<lex><matrix> y[][] </matrix><operator> lt </operator></lex>",
        6,
        0,
        1,
        t ->
            Arrays.compare(t, 0, 3, t, 3, 6) < 0
                && Arrays.compare(new int[] {t[0], t[3]}, new int[] {t[1], t[4]}) < 0
                && Arrays.compare(new int[] {t[1], t[4]}, new int[] {t[2], t[5]}) < 0);
    check(vars(3, 0, 2), "<circuit> x[] </circuit>", 3, 0, 2, XcspReaderTest::subcircuit);
    check(
        vars(4, 0, 1),
        "<channel><list> x[0..1] </list><list> x[2..3] </list></channel>",
        4,
        0,
        1,
        t -> t[t[0] + 2] == 0 && t[t[1] + 2] == 1);
    check(
        vars(4, 0, 1),
        "<regular><list> x[] </list><transitions> (a,0,a)(a,1,b)(b,0,a) </transitions><start> a </start><final> a b </final></regular>",
        4,
        0,
        1,
        t -> !(t[0] == 1 && t[1] == 1) && !(t[1] == 1 && t[2] == 1) && !(t[2] == 1 && t[3] == 1));
    check(
        vars(3, 0, 1),
        "<mdd><list> x[] </list><transitions> (r,0,n)(r,1,m)(n,1,t1)(m,0,t1)(t1,0,t)(t1,1,t) </transitions></mdd>",
        3,
        0,
        1,
        t -> t[0] != t[1]);
    check(
        vars(3, 0, 2),
        "<instantiation><list> x[0] x[2] </list><values> 1 0 </values></instantiation>",
        3,
        0,
        2,
        t -> t[0] == 1 && t[2] == 0);
  }

  @Test
  void halfReifiedClauses() throws IOException {
    // literals only in clauses are half reified; the same comparison is also used fully
    check(
        vars(3, 0, 2),
        "<intension> or(lt(x[0],x[1]),eq(add(x[1],x[2]),3),ne(x[0],x[2])) </intension>"
            + "<intension> imp(ge(x[0],x[1]),gt(x[2],sub(x[0],x[1]))) </intension>"
            + "<intension> iff(lt(x[0],x[1]),ne(x[1],x[2])) </intension>",
        3,
        0,
        2,
        t ->
            (t[0] < t[1] || t[1] + t[2] == 3 || t[0] != t[2])
                && (t[0] < t[1] || t[2] > t[0] - t[1])
                && (t[0] < t[1]) == (t[1] != t[2]));
  }

  @Test
  void halfReifiedUnaryLiterals() throws IOException {
    check(
        vars(3, -2, 3),
        "<intension> or(ne(x[0],1),eq(x[1],0),gt(mul(-3,x[2]),-4)) </intension>"
            + "<intension> or(eq(x[0],1),le(x[1],-1),ne(x[2],2)) </intension>"
            + "<intension> or(lt(x[0],0),ge(mul(2,x[1]),3)) </intension>",
        3,
        -2,
        3,
        t ->
            (t[0] != 1 || t[1] == 0 || -3 * t[2] > -4)
                && (t[0] == 1 || t[1] <= -1 || t[2] != 2)
                && (t[0] < 0 || 2 * t[1] >= 3));
  }

  @Test
  void halfReifiedSums() throws IOException {
    // WordDesign of XCSP 2023: comparisons in a sum bounded on one side
    check(
        vars(4, 0, 2),
        "<sum><list> ne(x[0],x[1]) ne(x[1],x[2]) eq(x[2],x[3]) lt(x[0],x[3]) </list><coeffs> 1 2 -1 1 </coeffs>"
            + "<condition> (ge,2) </condition></sum>"
            + "<sum><list> eq(x[0],x[2]) gt(x[1],x[3]) </list><condition> (le,1) </condition></sum>",
        4,
        0,
        2,
        t ->
            (t[0] != t[1] ? 1 : 0)
                        + 2 * (t[1] != t[2] ? 1 : 0)
                        - (t[2] == t[3] ? 1 : 0)
                        + (t[0] < t[3] ? 1 : 0)
                    >= 2
                && (t[0] == t[2] ? 1 : 0) + (t[1] > t[3] ? 1 : 0) <= 1);
  }

  @Test
  void matrixElement() throws IOException {
    // a constant matrix (SEDF of XCSP 2025) and one of variables
    check(
        vars(3, 0, 3),
        "<element><matrix> (1,2,3)(2,0,1) </matrix><index> x[0] x[1] </index><value> x[2] </value></element>",
        3,
        0,
        3,
        t -> t[0] <= 1 && t[1] <= 2 && new int[][] {{1, 2, 3}, {2, 0, 1}}[t[0]][t[1]] == t[2]);
    check(
        vars(4, 0, 2),
        "<element><matrix startRowIndex=\"1\"> (x[2],1)(2,x[3]) </matrix><index> x[0] x[1] </index>"
            + "<condition> (ge,2) </condition></element>",
        4,
        0,
        2,
        t -> t[0] >= 1 && t[1] <= 1 && new int[][] {{t[2], 1}, {2, t[3]}}[t[0] - 1][t[1]] >= 2);
  }

  @Test
  void scheduling() throws IOException {
    check(
        vars(3, 0, 3),
        "<noOverlap><origins> x[] </origins><lengths> 2 1 1 </lengths></noOverlap>",
        3,
        0,
        3,
        t ->
            disjoint(t[0], 2, t[1], 1) && disjoint(t[0], 2, t[2], 1) && disjoint(t[1], 1, t[2], 1));
    check(
        vars(3, 0, 3),
        "<cumulative><origins> x[] </origins><lengths> 2 1 2 </lengths><heights> 1 2 1 </heights><condition> (le,2) </condition></cumulative>",
        3,
        0,
        3,
        t -> cumulative(t, new int[] {2, 1, 2}, new int[] {1, 2, 1}, 2));
  }

  @Test
  void groupsAndSlides() throws IOException {
    check(
        vars(4, 0, 3),
        "<group><intension> lt(%0,%1) </intension><args> x[0] x[1] </args><args> x[2] x[3] </args></group>",
        4,
        0,
        3,
        t -> t[0] < t[1] && t[2] < t[3]);
    check(
        vars(4, 0, 3),
        "<slide><list> x[] </list><intension> ne(%0,%1) </intension></slide>",
        4,
        0,
        3,
        t -> t[0] != t[1] && t[1] != t[2] && t[2] != t[3]);
    check(
        vars(3, 0, 2),
        "<slide circular=\"true\"><list> x[] </list><intension> ne(%0,%1) </intension></slide>",
        3,
        0,
        2,
        t -> t[0] != t[1] && t[1] != t[2] && t[2] != t[0]);
    check(
        vars(4, 0, 2),
        "<group><sum><list> %... </list><condition> (eq,%0) </condition></sum><args> x[0] x[1] x[2] </args></group>",
        4,
        0,
        2,
        t -> t[1] + t[2] == t[0]);
  }

  private static boolean disjoint(int s1, int d1, int s2, int d2) {
    return s1 + d1 <= s2 || s2 + d2 <= s1;
  }

  private static boolean cumulative(int[] s, int[] d, int[] h, int cap) {
    for (int time = -10; time < 20; time++) {
      int load = 0;
      for (int i = 0; i < s.length; i++) {
        if (s[i] <= time && time < s[i] + d[i]) {
          load += h[i];
        }
      }
      if (load > cap) {
        return false;
      }
    }
    return true;
  }

  // XCSP3 circuit: a subcircuit with at least one node not a loop
  private static boolean subcircuit(int[] t) {
    int nonLoop = -1;
    for (int i = 0; i < t.length; i++) {
      if (t[i] != i) {
        nonLoop = i;
      }
    }
    if (nonLoop < 0) {
      return false;
    }
    int len = 0;
    int i = nonLoop;
    do {
      i = t[i];
      len++;
    } while (i != nonLoop && len <= t.length);
    int moved = 0;
    for (int k = 0; k < t.length; k++) {
      if (t[k] != k) {
        moved++;
      }
    }
    return i == nonLoop && len == moved;
  }

  /**
   * An XCSP3 identifier may be a name the translation generates for the output array or a table:
   * the generated names keep clear of it, so the one solution is printed with the right values.
   */
  @Test
  void identifiersOfGeneratedNamesKeepTheirValues() throws IOException {
    String xml =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"XCSP_ARRAY_0_\"> 0..3 </var>"
            + "<array id=\"x\" size=\"[2]\"> 0..3 </array><var id=\"T_XCSP_0_\"> 0..3 </var></variables>"
            + "<constraints><intension> lt(XCSP_ARRAY_0_,x[0]) </intension>"
            + "<extension><list> x[0] x[1] T_XCSP_0_ </list><supports> (1,2,3)(2,0,1)(3,3,3) </supports></extension>"
            + "<intension> ne(x[1],T_XCSP_0_) </intension><intension> eq(XCSP_ARRAY_0_,1) </intension>"
            + "</constraints></instance>";
    String out = competitionOutput(xml);
    assertTrue(out.contains("s SATISFIABLE") && out.contains("<values> 1 2 0 1 </values>"), out);
  }

  /**
   * A matrix element whose column index has no value in the column range is unsatisfiable: the
   * constant matrix was read as a table over the index domains as they were, out of the matrix.
   */
  @Test
  void matrixElementWithAnIndexOutOfRangeIsUnsatisfiable() throws IOException {
    String xml =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables><array id=\"x\" size=\"[3]\"> 0..1 </array>"
            + "</variables><constraints><element><matrix startColIndex=\"2\"> (-2) </matrix>"
            + "<index> x[0] x[1] </index><value> x[2] </value></element></constraints></instance>";
    String out = competitionOutput(xml);
    assertTrue(out.contains("s UNSATISFIABLE"), out);
  }

  /**
   * The power of a base that can only be 0 is 1 when the exponent is 0: the result was given the
   * domain 0..0, so the instance was unsatisfiable.
   */
  @Test
  void powerOfZeroToTheZeroIsOne() throws IOException {
    String xml =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0 1 3 </var></variables>"
            + "<constraints><intension> eq(pow(0,x),1) </intension></constraints></instance>";
    String out = competitionOutput(xml);
    assertTrue(out.contains("s SATISFIABLE") && out.contains("<values> 0 </values>"), out);
  }

  /**
   * The tuples of a table over symbolic variables hold symbols: the letters were dropped as
   * separators, so supports became a table without rows (unsatisfiable) and conflicts were
   * entailed.
   */
  @Test
  void symbolicTablesReadTheirSymbols() throws IOException {
    String vars =
        "<var id=\"p\" type=\"symbolic\"> r g b </var><var id=\"q\" type=\"symbolic\"> g b </var>";
    String supports =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
            + vars
            + "</variables><constraints><extension><list> p q </list><supports> (r,g)(g,b) </supports>"
            + "</extension><intension> eq(p,g) </intension></constraints></instance>";
    String out = competitionOutput(supports);
    assertTrue(out.contains("s SATISFIABLE") && out.contains("<values> g b </values>"), out);
    String conflicts =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
            + vars
            + "</variables><constraints><extension><list> p q </list><conflicts> (r,*)(g,g)(b,*) </conflicts>"
            + "</extension></constraints></instance>";
    out = competitionOutput(conflicts);
    assertTrue(out.contains("s SATISFIABLE") && out.contains("<values> g b </values>"), out);
    String unary =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
            + vars
            + "</variables><constraints><extension><list> p </list><conflicts> r g </conflicts>"
            + "</extension></constraints></instance>";
    out = competitionOutput(unary);
    assertTrue(out.contains("s SATISFIABLE") && out.contains("<values> b "), out);
  }

  /**
   * The except of an allDifferent over lists holds tuples: it was first read as a list of values,
   * and the instance was rejected as unsupported.
   */
  @Test
  void allDifferentListsExceptTuples() throws IOException {
    check(
        vars(4, 0, 1),
        "<allDifferent><list> x[0] x[1] </list><list> x[2] x[3] </list>"
            + "<except> (0,0)(1,0) </except></allDifferent>",
        4,
        0,
        1,
        t -> t[0] != t[2] || t[1] != t[3] || t[0] == 0 && t[1] == 0 || t[0] == 1 && t[1] == 0);
  }

  /**
   * The except of an allDifferent over lists holds tuples as long as the lists: a tuple of another
   * arity reached the FlatZinc front end, which rejected it with "%% Error" and s UNKNOWN.
   */
  @Test
  void allDifferentListsExceptOfAnotherArityIsUnsupported() throws IOException {
    for (String except : new String[] {"(0,0,0)", "(0)(1)", "0 1", "(0,*)"}) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                  + vars(4, 0, 1)
                  + "</variables><constraints><allDifferent><list> x[0] x[1] </list>"
                  + "<list> x[2] x[3] </list><except> "
                  + except
                  + " </except></allDifferent></constraints></instance>");
      assertTrue(out.contains("s UNSUPPORTED"), except + ": " + out);
    }
    check(
        vars(4, 0, 1),
        "<allDifferent><list> x[0] x[1] </list><list> x[2] x[3] </list>"
            + "<except> (0,0)(1,1) </except></allDifferent>",
        4,
        0,
        1,
        t -> t[0] != t[2] || t[1] != t[3] || t[0] == t[1]);
  }

  /**
   * Lex over two lists of different lengths was answered (the two-list branch returned before the
   * length check), while three such lists were s UNSUPPORTED.
   */
  @Test
  void lexOverTwoListsOfDifferentLengthsIsUnsupported() throws IOException {
    for (String op : new String[] {"lt", "le", "gt", "ge"}) {
      for (String lists :
          new String[] {
            "<list> x[0] x[1] </list><list> x[2] </list>",
            "<list> x[0] </list><list> x[1] x[2] </list>",
            "<list> </list><list> x[2] </list>"
          }) {
        String out =
            competitionOutput(
                "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                    + vars(4, 0, 1)
                    + "</variables><constraints><lex>"
                    + lists
                    + "<operator> "
                    + op
                    + " </operator></lex></constraints></instance>");
        assertTrue(out.contains("s UNSUPPORTED"), op + " " + lists + ": " + out);
      }
    }
  }

  /**
   * An ordered with lengths needs one length less than variables and an operator lt, le, gt or ge:
   * extra lengths were dropped and any operator (ne) was accepted.
   */
  @Test
  void orderedWithLengthsChecksTheirNumberAndTheOperator() throws IOException {
    String[][] cases = {
      {"x[0] x[1] x[2]", "1 1 1", "le"},
      {"x[0] x[1] x[2]", "1", "le"},
      {"x[0] x[1]", "0", "ne"},
      {"x[0] x[1]", "0", "eq"},
      {"x[0]", "0", "le"}
    };
    for (String[] c : cases) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                  + vars(3, 0, 2)
                  + "</variables><constraints><ordered><list> "
                  + c[0]
                  + " </list><lengths> "
                  + c[1]
                  + " </lengths><operator> "
                  + c[2]
                  + " </operator></ordered></constraints></instance>");
      assertTrue(out.contains("s UNSUPPORTED"), Arrays.toString(c) + ": " + out);
    }
    check(
        vars(3, 0, 3),
        "<ordered><list> x[] </list><lengths> 1 2 </lengths><operator> le </operator></ordered>",
        3,
        0,
        3,
        t -> t[0] + 1 <= t[1] && t[1] + 2 <= t[2]);
    check(
        vars(3, 0, 3),
        "<ordered><list> x[] </list><lengths> 0 1 </lengths><operator> gt </operator></ordered>",
        3,
        0,
        3,
        t -> t[0] > t[1] && t[1] + 1 > t[2]);
  }

  /**
   * A tuple of a symbolic table with a symbol that no domain has can never match: it made the
   * instance s UNSUPPORTED ("bad integer"), and is now dropped from supports and conflicts alike.
   */
  @Test
  void symbolicTableRowsWithASymbolOfNoDomainAreDropped() throws IOException {
    String vars = "<array id=\"x\" size=\"[2]\" type=\"symbolic\"> a b </array>";
    int[][] doms = {{0, 1}, {0, 1}};
    String[] tables = {
      "<conflicts> (a,c)(a,a) </conflicts>",
      "<conflicts> (*,c)(a,a) </conflicts>",
      "<conflicts> (c,*) </conflicts>",
      "<supports> (a,c)(b,b)(a,b) </supports>",
      "<supports> (*,c)(b,*) </supports>",
      "<supports> (c,c) </supports>",
      "<supports> (c,*)(*,a) </supports>"
    };
    List<Predicate<int[]>> relations =
        List.of(
            t -> t[0] != 0 || t[1] != 0,
            t -> t[0] != 0 || t[1] != 0,
            t -> true,
            t -> t[1] == 1,
            t -> t[0] == 1,
            t -> false,
            t -> t[1] == 0);
    for (int k = 0; k < tables.length; k++) {
      check(
          vars,
          "<extension><list> x[0] x[1] </list>" + tables[k] + "</extension>",
          doms,
          relations.get(k));
    }
    // unary tables, as values and as tuples
    check(
        vars,
        "<extension><list> x[0] </list><supports> a c </supports></extension>",
        doms,
        t -> t[0] == 0);
    check(
        vars,
        "<extension><list> x[0] </list><conflicts> (c)(b) </conflicts></extension>",
        doms,
        t -> t[0] == 0);
    // malformed tables stay unsupported: a tuple that is never closed, an empty side of a range
    // and a range of symbols (not XCSP3) with an end of no domain
    for (String[] c :
        new String[][] {
          {"x[0] x[1]", "<conflicts> (a,c </conflicts>"},
          {"x[0]", "<supports> ..1 </supports>"},
          {"x[0]", "<supports> a..zz </supports>"},
          {"x[0]", "<conflicts> zz..a </conflicts>"}
        }) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                  + vars
                  + "</variables><constraints><extension><list> "
                  + c[0]
                  + " </list>"
                  + c[1]
                  + "</extension></constraints></instance>");
      assertTrue(
          out.contains("c bad integer '") && out.contains("s UNSUPPORTED"), c[1] + ": " + out);
    }
    // a letter in a table of integer variables stays unsupported
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                + "<var id=\"y\" type=\"symbolic\"> a b </var>"
                + vars(2, 0, 1)
                + "</variables><constraints><extension><list> x[0] x[1] </list>"
                + "<conflicts> (0,c) </conflicts></extension></constraints></instance>");
    assertTrue(out.contains("s UNSUPPORTED"), out);
  }

  /**
   * The coefficients of a product or nValues objective multiply its terms, as those of a sum,
   * minimum or maximum do: they were ignored, so the optimum was the one of the plain terms.
   */
  @Test
  void productAndNValuesObjectivesTakeTheirCoefficients() throws IOException {
    String product =
        "<instance format=\"XCSP3\" type=\"COP\"><variables><array id=\"x\" size=\"[2]\"> 0..2 </array>"
            + "</variables><constraints></constraints><objectives><minimize type=\"product\">"
            + "<list> x[] </list><coeffs> -1 2 </coeffs></minimize></objectives></instance>";
    String out = competitionOutput(product);
    assertTrue(out.contains("o -8\ns OPTIMUM FOUND"), out);
    String values =
        "<instance format=\"XCSP3\" type=\"COP\"><variables><array id=\"x\" size=\"[2]\"> -1 1 </array>"
            + "</variables><constraints><intension> ne(x[0],x[1]) </intension></constraints>"
            + "<objectives><minimize type=\"nValues\"><list> x[] </list><coeffs> 1 -1 </coeffs>"
            + "</minimize></objectives></instance>";
    out = competitionOutput(values);
    assertTrue(out.contains("o 1\ns OPTIMUM FOUND"), out);
  }

  /**
   * Both branches of an integer if are evaluated, as the XCSP3 solution checker evaluates an
   * intension (a division by zero in either branch rejects the tuple): a condition known when the
   * intension was read dropped the other branch, so x[0] = 0 was accepted after eq(x[1],1) and
   * rejected without it.
   */
  @Test
  void anIfWithAKnownConditionKeepsTheOtherBranchDefined() throws IOException {
    String ite = "<intension> eq(if(ge(x[1],1),1,div(x[0],x[0])),1) </intension>";
    check(vars(2, 0, 1), ite, 2, 0, 1, t -> t[0] != 0);
    check(
        vars(2, 0, 1),
        "<intension> eq(x[1],1) </intension>" + ite,
        2,
        0,
        1,
        t -> t[0] != 0 && t[1] == 1);
  }

  /**
   * An XCSP3 circuit has at least one cycle, also with a size: the size branch posted only that the
   * number of nodes that are not loops equals the size, so a size that may be 0 accepted the tuple
   * of loops only.
   */
  @Test
  void aCircuitWithASizeHasACycle() throws IOException {
    check(
        vars(4, 0, 3),
        "<circuit><list> x[0..2] </list><size> x[3] </size></circuit>",
        4,
        0,
        3,
        t -> {
          int moved = 0;
          for (int i = 0; i < 3; i++) {
            moved += t[i] == i ? 0 : 1;
          }
          return t[0] <= 2
              && t[1] <= 2
              && t[2] <= 2
              && subcircuit(Arrays.copyOf(t, 3))
              && moved == t[3];
        });
  }

  /**
   * The collect of the single list of a slide gives the size of each window: it was replaced by the
   * highest parameter of the template, so a template of %... collected no variable and the slide
   * posted nothing.
   */
  @Test
  void aSlideOfOneListCollectsAsManyVariablesAsItsCollect() throws IOException {
    check(
        vars(4, 0, 2),
        "<slide><list collect=\"2\"> x[0..3] </list><allDifferent> %... </allDifferent></slide>",
        4,
        0,
        2,
        t -> t[0] != t[1] && t[1] != t[2] && t[2] != t[3]);
  }

  @Test
  void extremumWithIndexOfAListWithoutTags() throws IOException {
    // the list of an extremum with an index read its startIndex from a missing list element
    String variables = vars(3, 0, 2) + "<var id=\"y\"> 0..2 </var>";
    String[] ranks = {"any", "first"};
    for (String rank : ranks) {
      check(
          variables,
          "<maximum> x[] <index rank=\"" + rank + "\"> y </index></maximum>",
          4,
          0,
          2,
          // y is printed before the array x
          t -> {
            int max = Math.max(t[1], Math.max(t[2], t[3]));
            if (rank.equals("any")) {
              return t[1 + t[0]] == max;
            }
            int first = t[1] == max ? 0 : t[2] == max ? 1 : 2;
            return t[0] == first;
          });
    }
  }

  @Test
  void clippedDomainsBoundedByTheRowsProveOptimality() throws IOException {
    // the rows keep x and y within JaCoP's range: the optimum 48 is proved
    String bounded =
        "<instance format=\"XCSP3\" type=\"COP\"><variables><var id=\"x\"> 0..999999999 </var>"
            + "<var id=\"y\"> 0..999999999 </var></variables><constraints>"
            + "<intension> le(add(x,y),100) </intension><intension> ge(sub(x,y),3) </intension>"
            + "</constraints><objectives><maximize> y </maximize></objectives></instance>";
    String out = competitionOutput(bounded);
    assertTrue(out.contains("s OPTIMUM FOUND") && out.contains("o 48"), out);
    // the optimum 10^9 lies beyond the range: the best solution found is no proved optimum
    String beyond =
        "<instance format=\"XCSP3\" type=\"COP\"><variables><var id=\"x\"> 0..9999999999 </var>"
            + "<var id=\"y\"> 0..10 </var></variables><constraints>"
            + "<intension> le(x,mul(y,100000000)) </intension>"
            + "</constraints><objectives><maximize> x </maximize></objectives></instance>";
    out = competitionOutput(beyond);
    assertTrue(out.contains("s SATISFIABLE") && !out.contains("OPTIMUM"), out);
  }

  /**
   * The load of a cumulative is 0 at a time no task covers, so its condition holds for 0: a task of
   * height 0 took no resource and a capacity below 0 (or 0 with lt) was accepted.
   */
  @Test
  void aCumulativeHasACapacityOfAtLeastZero() throws IOException {
    String variables = vars(2, 0, 2) + "<var id=\"c\"> -2..1 </var>";
    String[] ops = {"le", "lt"};
    for (String op : ops) {
      check(
          variables,
          "<cumulative><origins> x[] </origins><lengths> 2 1 </lengths><heights> 0 0 </heights>"
              + "<condition> ("
              + op
              + ",c) </condition></cumulative>",
          3,
          -2,
          2,
          // c is printed before the array x
          t ->
              t[0] >= -2
                  && t[0] <= 1
                  && t[1] >= 0
                  && t[2] >= 0
                  && (op.equals("le") ? t[0] >= 0 : t[0] > 0));
    }
  }

  /**
   * A binPacking with one condition per bin puts the load of bin b under the b-th condition: the
   * reader looked only for a single condition and stopped on a NullPointerException. Bin 2 has no
   * condition (XCSP3-core 3.2, semantics 43).
   */
  @Test
  void binPackingWithAConditionPerBin() throws IOException {
    int[] sizes = {2, 1, 1};
    check(
        vars(3, 0, 2),
        "<binPacking><list> x[] </list><sizes> 2 1 1 </sizes>"
            + "<conditions> (le,2) (in,1..2) </conditions></binPacking>",
        3,
        0,
        2,
        t -> {
          int[] load = new int[3];
          for (int i = 0; i < 3; i++) {
            load[t[i]] += sizes[i];
          }
          return load[0] <= 2 && load[1] >= 1 && load[1] <= 2;
        });
  }

  /**
   * Variables named show and show_cond, keywords of JaCoP's FlatZinc parser, keep their names in
   * the XCSP model but get others in the FlatZinc model: the parser stopped at them.
   */
  @Test
  void variablesNamedLikeKeywordsOfTheParser() throws IOException {
    check(
        "<var id=\"show\"> 0..2 </var><var id=\"show_cond\"> 0..2 </var>",
        "<intension> lt(show,show_cond) </intension>",
        2,
        0,
        2,
        t -> t[0] < t[1]);
  }

  /**
   * An instance whose reading stops, here on an unsupported constraint, leaves no temporary file of
   * the model behind: the files of the constraints and parameters were kept in the directory.
   */
  @Test
  void readingStoppedLeavesNoTemporaryFile() throws IOException {
    Path in = tmp.resolve("model.xml");
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(
        in,
        "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0..3 </var></variables>"
            + "<constraints><intension> le(x,2) </intension><unknownConstraint> x </unknownConstraint>"
            + "</constraints></instance>",
        StandardCharsets.UTF_8);
    PrintStream originalOut = System.out;
    ByteArrayOutputStream captured = new ByteArrayOutputStream();
    try {
      System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
      Xcsp2jacop.run(new String[] {"--fzn", fzn.toString(), "--fzn-only", in.toString()});
    } finally {
      System.setOut(originalOut);
    }
    assertTrue(captured.toString(StandardCharsets.UTF_8).contains("s UNSUPPORTED"));
    try (var files = Files.list(tmp)) {
      List<String> left =
          files.map(f -> f.getFileName().toString()).filter(f -> f.startsWith("xcsp")).toList();
      assertEquals(List.of(), left);
    }
  }

  /**
   * The options of the front end are read as the FlatZinc options are: --fzn=FILE keeps the model,
   * and --time-out=T starts the watchdog that answers at the time limit (here moved to just after
   * the start by a negative margin). The raw arguments were read: --fzn=FILE went on to the
   * FlatZinc solver and was ignored, and --time-out gave no watchdog, so the run went on to the end
   * of its 60 s time-out.
   */
  @Test
  void optionsWithAnEqualsSignOrLongNamesAreRead() throws Exception {
    Path in = tmp.resolve("model.xml");
    Path fzn = tmp.resolve("kept.fzn");
    Files.writeString(
        in,
        "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0..3 </var></variables>"
            + "<constraints><intension> le(x,2) </intension></constraints></instance>",
        StandardCharsets.UTF_8);
    PrintStream originalOut = System.out;
    try {
      System.setOut(new PrintStream(new ByteArrayOutputStream(), true, StandardCharsets.UTF_8));
      assertEquals(0, Xcsp2jacop.run(new String[] {"--fzn=" + fzn, "--fzn-only", in.toString()}));
    } finally {
      System.setOut(originalOut);
    }
    assertTrue(Files.exists(fzn));
    // a dense knapsack: a first solution at once, no proof of the optimum for minutes
    int n = 60;
    StringBuilder vs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      vs.append(" x").append(i);
    }
    StringBuilder cop = new StringBuilder("<instance format=\"XCSP3\" type=\"COP\"><variables>");
    for (int i = 0; i < n; i++) {
      cop.append("<var id=\"x").append(i).append("\"> 0..20 </var>");
    }
    cop.append("</variables><constraints>");
    for (int r = 0; r < n; r++) {
      StringBuilder w = new StringBuilder();
      long sum = 0;
      for (int i = 0; i < n; i++) {
        int c = 1 + (i * 37 + r * 11 + i * r) % 49;
        w.append(' ').append(c);
        sum += c;
      }
      cop.append("<sum><list>")
          .append(vs)
          .append(" </list><coeffs>")
          .append(w)
          .append(" </coeffs><condition> (le,")
          .append(sum * 5)
          .append(") </condition></sum>");
    }
    StringBuilder w = new StringBuilder();
    for (int i = 0; i < n; i++) {
      w.append(' ').append(1 + i * 23 % 49);
    }
    cop.append("</constraints><objectives><maximize type=\"sum\"><list>")
        .append(vs)
        .append(" </list><coeffs>")
        .append(w)
        .append(" </coeffs></maximize></objectives></instance>");
    Path hard = tmp.resolve("hard.xml");
    Files.writeString(hard, cop, StandardCharsets.UTF_8);
    for (String timeOut : new String[] {"--time-out=60000", "--time-out"}) {
      List<String> command =
          new ArrayList<>(
              List.of(
                  Path.of(System.getProperty("java.home"), "bin", "java").toString(),
                  "-Dorg.jacop.fz.xcsp.watchdogMargin=-59000",
                  "-cp",
                  System.getProperty("java.class.path"),
                  "org.jacop.fz.xcsp.Xcsp2jacop",
                  "--lcg",
                  "off",
                  timeOut));
      if (!timeOut.contains("=")) {
        command.add("60000");
      }
      command.add(hard.toString());
      Process p =
          new ProcessBuilder(command)
              .redirectError(tmp.resolve("hard.err").toFile())
              .redirectOutput(tmp.resolve("hard.out").toFile())
              .start();
      boolean ended = p.waitFor(20, TimeUnit.SECONDS);
      if (!ended) {
        p.destroyForcibly().waitFor();
      }
      assertTrue(ended, timeOut + ": no watchdog");
      String out = Files.readString(tmp.resolve("hard.out"));
      assertTrue(out.contains("\ns "), out);
    }
  }

  /**
   * An instance that xz cannot read, missing or not compressed, is an error of the input, s UNKNOWN
   * as for a missing plain file: the exit status of xz was not looked at, and the empty or cut XML
   * it gave was reported as an unsupported instance.
   */
  @Test
  void anInputThatXzCannotReadIsUnknown() throws IOException {
    Path broken = tmp.resolve("broken.xml.xz");
    Files.writeString(broken, "<instance format=\"XCSP3\" type=\"CSP\">", StandardCharsets.UTF_8);
    for (Path in : new Path[] {broken, tmp.resolve("missing.xml.xz")}) {
      PrintStream originalOut = System.out;
      ByteArrayOutputStream captured = new ByteArrayOutputStream();
      try {
        System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
        assertEquals(1, Xcsp2jacop.run(new String[] {in.toString()}));
      } finally {
        System.setOut(originalOut);
      }
      String out = captured.toString(StandardCharsets.UTF_8);
      assertTrue(out.endsWith("s UNKNOWN\n"), out);
    }
  }

  /**
   * --fzn without its file name took the instance as the FlatZinc file: the instance was read and
   * then written over by its FlatZinc translation.
   */
  @Test
  void fznWithoutItsFileNameDoesNotWriteOverTheInstance() throws IOException {
    Path in = tmp.resolve("model.xml");
    String instance =
        "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0..3 </var></variables>"
            + "<constraints><intension> le(x,2) </intension></constraints></instance>";
    Files.writeString(in, instance, StandardCharsets.UTF_8);
    PrintStream originalOut = System.out;
    ByteArrayOutputStream captured = new ByteArrayOutputStream();
    int status;
    try {
      System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
      status = Xcsp2jacop.run(new String[] {"--fzn", in.toString()});
    } finally {
      System.setOut(originalOut);
    }
    String out = captured.toString(StandardCharsets.UTF_8);
    assertEquals(instance, Files.readString(in, StandardCharsets.UTF_8), out);
    assertEquals(1, status, out);
    assertTrue(out.contains("c option --fzn: no file name before the instance " + in), out);
  }

  /**
   * The long forms --all and --all-solutions on an optimisation instance were not seen when -a was
   * added for the intermediate solutions, so the solver read -a twice and reported that -a was
   * ignored for a number of solutions (-n) that was never given.
   */
  @Test
  void longFormsOfAllSolutionsAreSeen() throws IOException {
    Path in = tmp.resolve("model.xml");
    Files.writeString(
        in,
        "<instance format=\"XCSP3\" type=\"COP\"><variables><var id=\"x\"> 0..3 </var></variables>"
            + "<constraints><intension> le(x,2) </intension></constraints>"
            + "<objectives><maximize> x </maximize></objectives></instance>",
        StandardCharsets.UTF_8);
    for (String all : new String[] {"-a", "--all", "--all-solutions"}) {
      PrintStream originalOut = System.out;
      PrintStream originalErr = System.err;
      ByteArrayOutputStream captured = new ByteArrayOutputStream();
      ByteArrayOutputStream errors = new ByteArrayOutputStream();
      try {
        System.setOut(new PrintStream(captured, true, StandardCharsets.UTF_8));
        System.setErr(new PrintStream(errors, true, StandardCharsets.UTF_8));
        assertEquals(0, Xcsp2jacop.run(new String[] {all, in.toString()}));
      } finally {
        System.setOut(originalOut);
        System.setErr(originalErr);
      }
      String out = captured.toString(StandardCharsets.UTF_8);
      assertTrue(out.contains("s OPTIMUM FOUND"), all + ": " + out);
      String err = errors.toString(StandardCharsets.UTF_8);
      assertTrue(!err.contains("Option -a ignored"), all + ": " + err);
    }
  }

  /**
   * An array with startIndex="1" names its first cell x[1] in references, in the domains given by
   * "for" and in the solution: its cells were numbered from 0, so x[1] was the second cell and the
   * last index was out of the bounds.
   */
  @Test
  void arraysWithAStartIndexNumberTheirCellsFromIt() throws IOException {
    check(
        "<array id=\"x\" size=\"[3]\" startIndex=\"1\"> 0..2 </array>"
            + "<array id=\"y\" size=\"[2][2]\" startIndex=\"1\">"
            + "<domain for=\"y[1][]\"> 1..2 </domain><domain for=\"others\"> 0..2 </domain></array>",
        "<intension> lt(x[1],x[2]) </intension>"
            + "<intension> eq(x[3],add(x[1],1)) </intension>"
            + "<sum><list> y[2][] </list><condition> (eq,x[3]) </condition></sum>"
            + "<intension> gt(y[1][2],y[1][1]) </intension>",
        new int[][] {{0, 1, 2}, {0, 1, 2}, {0, 1, 2}, {1, 2}, {1, 2}, {0, 1, 2}, {0, 1, 2}},
        t -> t[0] < t[1] && t[2] == t[0] + 1 && t[5] + t[6] == t[2] && t[4] > t[3]);
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                + "<array id=\"x\" size=\"[3]\" startIndex=\"1\"> 0..2 </array></variables>"
                + "<constraints><intension> eq(x[1],2) </intension>"
                + "<intension> eq(x[3],1) </intension></constraints></instance>");
    assertTrue(out.contains("s SATISFIABLE") && out.contains("x[1] x[2] x[3]"), out);
  }

  /**
   * A reified, half-reified or soft constraint, or a cumulative over several machines, is reported
   * unsupported: the attributes and the machines were not read, so the hard single-resource
   * constraint was posted, which printed non-solutions and claimed UNSATISFIABLE on satisfiable
   * instances.
   */
  @Test
  void reifiedSoftAndMultiMachineConstraintsAreUnsupported() throws IOException {
    String[] constraints = {
      "<intension reifiedBy=\"b\"> gt(x,1) </intension><intension> le(x,1) </intension>",
      "<intension hreifiedFrom=\"b\"> gt(x,1) </intension><intension> le(x,1) </intension>",
      "<intension hreifiedTo=\"b\"> gt(x,1) </intension><intension> le(x,1) </intension>",
      "<group><intension reifiedBy=\"%0\"> gt(x,%1) </intension><args> b 1 </args></group>"
          + "<intension> le(x,1) </intension>",
      "<intension type=\"soft\" violationCost=\"3\"> gt(x,1) </intension>"
          + "<intension> le(x,1) </intension>",
      "<cumulative><origins> x b </origins><lengths> 2 1 </lengths><heights> 1 1 </heights>"
          + "<machines> b b </machines><conditions> (le,0) (le,1) </conditions></cumulative>"
    };
    for (String c : constraints) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0..3 </var>"
                  + "<var id=\"b\"> 0 1 </var></variables><constraints>"
                  + c
                  + "</constraints></instance>");
      assertTrue(out.contains("s UNSUPPORTED"), c + ": " + out);
    }
    // a hard constraint that says so is posted
    check(
        "<var id=\"x\"> 0..3 </var>",
        "<intension violable=\"false\"> gt(x,1) </intension>",
        new int[][] {{0, 1, 2, 3}},
        t -> t[0] > 1);
  }

  /**
   * A matrix given as an array reference that leaves out the last dimension, x[0..1] of a 2 x 3
   * array, has rows of the whole last dimension: the row length was taken from the range of the
   * first dimension.
   */
  @Test
  void aMatrixReferenceWithoutItsLastDimensionHasWholeRows() throws IOException {
    check(
        "<array id=\"x\" size=\"[2][3]\"> 0..2 </array>",
        "<allDifferent><matrix> x[0..1] </matrix></allDifferent>",
        6,
        0,
        2,
        t ->
            t[0] != t[1]
                && t[0] != t[2]
                && t[1] != t[2]
                && t[3] != t[4]
                && t[3] != t[5]
                && t[4] != t[5]
                && t[0] != t[3]
                && t[1] != t[4]
                && t[2] != t[5]);
  }

  /**
   * ne of more than two operands is pairwise different, as the XCSP3 tools evaluate it, at the top
   * level and inside a formula: it was read as not all equal.
   */
  @Test
  void naryNeIsPairwiseDifferent() throws IOException {
    check(
        vars(4, 0, 2),
        "<intension> ne(x[0],x[1],x[2]) </intension>"
            + "<intension> or(ne(x[1],x[2],x[3]),eq(x[0],0)) </intension>",
        4,
        0,
        2,
        t ->
            t[0] != t[1]
                && t[0] != t[2]
                && t[1] != t[2]
                && (t[1] != t[2] && t[1] != t[3] && t[2] != t[3] || t[0] == 0));
  }

  /**
   * A cardinality whose values and occurrences are all variables (distribute) takes pairwise
   * different values, as the XCSP3 semantics requires: two equal values could share the
   * occurrences.
   */
  @Test
  void cardinalityOfVariablesHasDifferentValues() throws IOException {
    check(
        vars(3, 0, 2)
            + "<var id=\"v\"> 0..2 </var><var id=\"w\"> 0..2 </var>"
            + "<var id=\"n\"> 0..3 </var><var id=\"o\"> 0..3 </var>",
        "<cardinality><list> x[] </list><values> v w </values><occurs> n o </occurs></cardinality>",
        // the single variables v w n o come before the array in the output
        new int[][] {
          {0, 1, 2}, {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2}, {0, 1, 2}, {0, 1, 2}
        },
        t -> {
          int n = 0;
          int o = 0;
          for (int i = 4; i < 7; i++) {
            n += t[i] == t[0] ? 1 : 0;
            o += t[i] == t[1] ? 1 : 0;
          }
          return t[0] != t[1] && n == t[2] && o == t[3];
        });
  }

  /**
   * The startIndex of the conditions of a binPacking numbers the bins: the first condition was
   * always put on bin 0. Bins 0 and 3 have no condition (XCSP3-core 3.2, semantics 43).
   */
  @Test
  void binPackingConditionsWithAStartIndex() throws IOException {
    int[] sizes = {2, 1, 1};
    check(
        vars(3, 0, 3),
        "<binPacking><list> x[] </list><sizes> 2 1 1 </sizes>"
            + "<conditions startIndex=\"1\"> (le,2) (in,1..2) </conditions></binPacking>",
        3,
        0,
        3,
        t -> {
          int[] load = new int[4];
          for (int i = 0; i < 3; i++) {
            load[t[i]] += sizes[i];
          }
          return load[1] <= 2 && load[2] >= 1 && load[2] <= 2;
        });
  }

  /**
   * An overflow or a malformed construct that the reader does not check ends with s UNSUPPORTED:
   * the exception went out of the front end with a stack trace and no status line.
   */
  @Test
  void exceptionsWhileReadingAreUnsupported() throws IOException {
    String[] constraints = {
      "<intension> le(mul(y,4611686018427387904,4),0) </intension>",
      "<cumulative><origins> x[0] x[1] </origins><lengths> 1 1 </lengths>"
          + "<heights> 1 1 </heights></cumulative>",
      "<allDifferent><matrix> (x[0],x[1],x[2])(x[3],x[4]) </matrix></allDifferent>",
      "<instantiation><list> x[0] x[1] </list><values> 1 </values></instantiation>"
    };
    for (String c : constraints) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                  + vars(5, 0, 2)
                  + "<var id=\"y\"> 0..1 </var></variables><constraints>"
                  + c
                  + "</constraints></instance>");
      assertTrue(out.contains("s UNSUPPORTED"), c + ": " + out);
    }
  }

  /**
   * A slide with an offset or a collect below 1 is unsupported: an offset of 0 never reached the
   * end of the list and built windows until memory ran out.
   */
  @Test
  @Timeout(20)
  void aSlideWithAnOffsetOfZeroIsUnsupported() throws IOException {
    for (String list : new String[] {"<list offset=\"0\">", "<list collect=\"0\">"}) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                  + vars(2, 0, 2)
                  + "</variables><constraints><slide circular=\"true\">"
                  + list
                  + " x[] </list><list> x[] </list><intension> ne(%0,%1) </intension></slide>"
                  + "</constraints></instance>");
      assertTrue(out.contains("s UNSUPPORTED"), list + ": " + out);
    }
  }

  /**
   * A table written without parentheses on two variables is unsupported, as other arities that do
   * not match: it restricted the first variable only.
   */
  @Test
  void aUnaryTableOnSeveralVariablesIsUnsupported() throws IOException {
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                + vars(2, 0, 3)
                + "</variables><constraints><extension><list> x[0] x[1] </list>"
                + "<supports> 1 2 </supports></extension></constraints></instance>");
    assertTrue(out.contains("s UNSUPPORTED"), out);
  }

  /**
   * A matrix written as tuples of different lengths is unsupported: the columns were taken from the
   * first row, so a longer later row lost its tail silently.
   */
  @Test
  void matrixRowsOfDifferentLengthsAreUnsupported() throws IOException {
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                + vars(5, 0, 2)
                + "</variables><constraints><allDifferent><matrix> (x[3],x[4])(x[0],x[1],x[2]) "
                + "</matrix></allDifferent></constraints></instance>");
    assertTrue(out.contains("s UNSUPPORTED"), out);
  }

  /**
   * The XCSP3 solution checker evaluates the second operand of a binary or, and or imp only when
   * the first does not decide the result, so a division or a modulo there is guarded by the first
   * operand: it was posted at the top level, which removed the divisor 0 from every tuple. An n-ary
   * or, an if and the first operand are evaluated in full (a division by zero rejects the tuple).
   */
  @Test
  void aPartialOperationGuardedByTheFirstOperandOfABinaryOrAndImpKeepsTheOtherTuples()
      throws IOException {
    int[][] doms = {{0, 1, 2, 3}, {-1, 0, 1, 2}, {0, 1, 2}};
    String vars = "<var id=\"x\"> 0..3 </var><var id=\"y\"> -1..2 </var><var id=\"z\"> 0..2 </var>";
    check(
        vars,
        "<intension> or(eq(y,0),eq(mod(x,y),1)) </intension>",
        doms,
        t -> t[1] == 0 || t[0] % t[1] == 1);
    check(
        vars,
        "<intension> imp(ne(y,0),eq(div(x,y),z)) </intension>",
        doms,
        t -> t[1] == 0 || t[0] / t[1] == t[2]);
    check(
        vars,
        "<intension> or(and(ne(y,0),eq(div(x,y),1)),eq(z,0)) </intension>",
        doms,
        t -> t[1] != 0 && t[0] / t[1] == 1 || t[2] == 0);
    check(
        vars,
        "<intension> not(and(ne(y,0),eq(add(div(x,y),mod(x,y)),z))) </intension>",
        doms,
        t -> !(t[1] != 0 && t[0] / t[1] + t[0] % t[1] == t[2]));
    check(
        vars,
        "<intension> or(gt(z,1),imp(ne(y,0),eq(div(x,y),z))) </intension>",
        doms,
        t -> t[2] > 1 || t[1] == 0 || t[0] / t[1] == t[2]);
    // the same partial operation guarded and unguarded in one model
    check(
        vars,
        "<intension> or(eq(y,0),eq(div(x,y),z)) </intension>"
            + "<intension> or(eq(z,2),eq(div(x,y),z)) </intension>",
        doms,
        t -> (t[1] == 0 || t[0] / t[1] == t[2]) && (t[2] == 2 || t[1] != 0 && t[0] / t[1] == t[2]));
    // evaluated in full: the first operand, an n-ary or, an if
    check(
        vars,
        "<intension> or(eq(mod(x,y),1),eq(y,0)) </intension>",
        doms,
        t -> t[1] != 0 && t[0] % t[1] == 1);
    check(
        vars,
        "<intension> or(eq(y,0),eq(mod(x,y),1),eq(z,5)) </intension>",
        doms,
        t -> t[1] != 0 && t[0] % t[1] == 1);
    check(
        vars,
        "<intension> eq(z,if(eq(y,0),0,div(x,y))) </intension>",
        doms,
        t -> t[1] != 0 && t[2] == t[0] / t[1]);
  }

  /**
   * An integer that may lie outside 0..1 in a Boolean position is unsupported: it was read as true
   * when not 0, while the XCSP3 checker compares it with 1 (a constraint x holds for x = 1 only) or
   * with the other operands (iff(2,1) is false). An integer within 0..1 stays a Boolean.
   */
  @Test
  void anIntegerOutsideZeroOneInABooleanPositionIsUnsupported() throws IOException {
    String[] constraints = {
      "<intension> iff(x[0],x[1]) </intension>",
      "<intension> x[0] </intension>",
      "<intension> or(x[0],eq(x[1],1)) </intension>",
      "<intension> not(add(x[0],x[1])) </intension>",
      "<intension> 2 </intension>",
      "<intension> and(eq(x[0],1),3) </intension>",
      "<intension> or(sub(x[0],x[1]),eq(x[0],1)) </intension>"
    };
    for (String c : constraints) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                  + vars(2, 0, 2)
                  + "</variables><constraints>"
                  + c
                  + "</constraints></instance>");
      assertTrue(out.contains("s UNSUPPORTED"), c + ": " + out);
    }
    String within = "<var id=\"x\"> 0..1 </var><var id=\"y\"> 0 1 </var><var id=\"z\"> 1 </var>";
    check(
        within,
        "<intension> iff(x,y) </intension><intension> or(z,x) </intension>",
        new int[][] {{0, 1}, {0, 1}, {1}},
        t -> t[0] == t[1]);
    check(
        within,
        "<intension> or(mul(x,y),and(not(x),1)) </intension>",
        new int[][] {{0, 1}, {0, 1}, {1}},
        t -> t[0] * t[1] == 1 || t[0] == 0);
  }

  /**
   * An infinite bound and a star of a unary table leave every value beyond JaCoP's range possible:
   * they were read as the ends of that range, so x = 600000000 in 0..+infinity was unsatisfiable,
   * an unbounded maximum was optimal, and a star narrowed a declared range beyond JaCoP's to it.
   */
  @Test
  void infiniteBoundsAndUnaryStarsKeepValuesBeyondJacopsRange() throws IOException {
    String[] instances = {
      "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0..+infinity </var>"
          + "</variables><constraints><intension> eq(x,600000000) </intension></constraints>"
          + "</instance>",
      "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> -infinity..0 </var>"
          + "<var id=\"y\"> 0..3 </var></variables><constraints>"
          + "<intension> lt(x,sub(-536870900,mul(y,5))) </intension><intension> eq(y,3) </intension>"
          + "</constraints></instance>",
      "<instance format=\"XCSP3\" type=\"COP\"><variables><var id=\"x\"> 0..+infinity </var>"
          + "<var id=\"y\"> 0..3 </var></variables><constraints>"
          + "<intension> ge(x,mul(y,2)) </intension></constraints>"
          + "<objectives><maximize> x </maximize></objectives></instance>",
      "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0..10000000000 </var>"
          + "<var id=\"y\"> 0..3 </var></variables><constraints>"
          + "<extension><list> x </list><supports> (*)(3) </supports></extension>"
          + "<intension> gt(x,add(536870900,mul(y,5))) </intension><intension> eq(y,3) </intension>"
          + "</constraints></instance>"
    };
    for (String xml : instances) {
      String out = competitionOutput(xml);
      assertTrue(
          !out.contains("s UNSATISFIABLE") && !out.contains("s OPTIMUM FOUND"), xml + "\n" + out);
    }
  }

  /**
   * The table of a regular spans the values of its transitions, not the domains of the list: a list
   * over 0..100000000 was unsupported (automaton too large) and one over 0..+infinity overflowed
   * the width of the table and ran out of memory.
   */
  @Test
  void aRegularOverWideDomainsSpansItsLabels() throws IOException {
    String[] domains = {"0..100000000", "0..+infinity", "-infinity..+infinity"};
    for (String d : domains) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> "
                  + d
                  + " </var><var id=\"y\"> "
                  + d
                  + " </var></variables><constraints><regular><list> x y </list>"
                  + "<transitions> (a,1,b)(b,2,c)(b,3,a) </transitions><start> a </start>"
                  + "<final> c </final></regular></constraints></instance>");
      assertTrue(
          out.contains("s SATISFIABLE") && out.contains("<values> 1 2 </values>"), d + ": " + out);
    }
  }

  /**
   * A domain of several wide intervals is written as its bounds with its gaps excluded: its set
   * literal spelled out every value, 3 million values here (24 MB) and gigabytes for domains such
   * as 0 2..+infinity.
   */
  @Test
  void aDomainOfWideIntervalsIsWrittenWithoutEnumeratingItsValues() throws IOException {
    String variables = "<var id=\"x\"> -5 0 2..3000000 </var><var id=\"y\"> 0..4 </var>";
    check(
        variables,
        "<intension> le(x,y) </intension>",
        new int[][] {{-5, -4, -1, 0, 1, 2, 3, 4, 5}, {0, 1, 2, 3, 4}},
        t -> (t[0] == -5 || t[0] == 0 || t[0] >= 2) && t[0] <= t[1]);
    Path in = tmp.resolve("wide.xml");
    Path fzn = tmp.resolve("wide.fzn");
    Files.writeString(
        in,
        "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
            + variables
            + "</variables><constraints><intension> le(x,y) </intension></constraints></instance>",
        StandardCharsets.UTF_8);
    PrintStream originalOut = System.out;
    try {
      System.setOut(new PrintStream(new ByteArrayOutputStream(), true, StandardCharsets.UTF_8));
      Xcsp2jacop.run(new String[] {"--fzn", fzn.toString(), "--fzn-only", in.toString()});
    } finally {
      System.setOut(originalOut);
    }
    assertTrue(Files.size(fzn) < 10_000, "FlatZinc model of " + Files.size(fzn) + " bytes");
  }

  /**
   * A binPacking with a single condition over bins as wide as the domains of its list puts the
   * condition on the bin of each item: it gave each bin of the range a capacity, an array whose
   * length was cast to an int (none over 0..+infinity, so no solution) or ran out of memory.
   */
  @Test
  void binPackingWithOneConditionOverWideDomains() throws IOException {
    for (String d : new String[] {"0..+infinity", "0..100000000"}) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> "
                  + d
                  + " </var><var id=\"y\"> "
                  + d
                  + " </var></variables><constraints><binPacking><list> x y </list>"
                  + "<sizes> 3 3 </sizes><condition> (le,4) </condition></binPacking>"
                  + "<intension> le(x,1) </intension></constraints></instance>");
      assertTrue(out.contains("s SATISFIABLE"), d + ": " + out);
    }
    int[] sizes = {2, 1, 1};
    int[] dom = {0, 1, 200000};
    check(
        "<array id=\"x\" size=\"[3]\"> 0 1 200000 </array>",
        "<binPacking><list> x[] </list><sizes> 2 1 1 </sizes><condition> (ge,2) </condition>"
            + "</binPacking>",
        new int[][] {dom, dom, dom},
        t -> {
          for (int i = 0; i < 3; i++) {
            int load = 0;
            for (int j = 0; j < 3; j++) {
              load += t[j] == t[i] ? sizes[j] : 0;
            }
            if (load < 2) {
              return false;
            }
          }
          return true;
        });
  }

  /**
   * A cell of a constant matrix beyond the int range is no value of an element posted as a table:
   * its row took the value of the low 32 bits of the cell, so v = 1 was a solution of v = m[0][0] =
   * 4294967297 and an unsatisfiable instance was reported satisfiable.
   */
  @Test
  void aMatrixCellBeyondTheIntRangeKeepsItsValue() throws IOException {
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"i\"> 0..1 </var>"
                + "<var id=\"j\"> 0..1 </var><var id=\"v\"> 0..+infinity </var></variables>"
                + "<constraints><element><matrix> (4294967297,7)(9,8) </matrix>"
                + "<index> i j </index><value> v </value></element>"
                + "<intension> lt(v,3) </intension></constraints></instance>");
    // the cell beyond JaCoP's range is left out, so unsatisfiability is not claimed either
    assertTrue(out.contains("s UNKNOWN"), out);
  }

  /**
   * A regular whose transition values are spread over a range too wide for a table numbers them in
   * order: it was unsupported (automaton too large).
   */
  @Test
  void aRegularWithWidelySpreadValuesNumbersThem() throws IOException {
    int[] dom = {-100000000, 0, 7, 100000000};
    check(
        "<array id=\"x\" size=\"[3]\"> -100000000 0 7 100000000 </array>",
        "<regular><list> x[] </list><transitions> (a,-100000000,b)(b,100000000,a)(b,7,c)"
            + "(c,0,c)(a,7,c) </transitions><start> a </start><final> c </final></regular>",
        new int[][] {dom, dom, dom},
        t -> {
          String s = "a";
          for (int v : t) {
            s =
                switch (s + v) {
                  case "a-100000000" -> "b";
                  case "b100000000" -> "a";
                  case "b7", "a7" -> "c";
                  case "c0" -> "c";
                  default -> "dead";
                };
          }
          return s.equals("c");
        });
  }

  /** The loads of the bins lo..hi of the items of t with the given sizes. */
  private static int[] binLoads(int[] t, int[] sizes, int lo, int hi) {
    int[] load = new int[hi - lo + 1];
    for (int i = 0; i < sizes.length; i++) {
      if (t[i] >= lo && t[i] <= hi) {
        load[t[i] - lo] += sizes[i];
      }
    }
    return load;
  }

  /**
   * A binPacking with negative sizes keeps the solutions of its loads: the bins were given loads
   * 0..(sum of the sizes), empty when that sum is negative (no solution reported), or passed to the
   * bin packing constraint, which accepts no negative size.
   */
  @Test
  void binPackingWithNegativeSizes() throws IOException {
    int[] sizes = {-2, 1, 2};
    String list = "<list> x[] </list><sizes> -2 1 2 </sizes>";
    check(
        vars(3, 0, 2),
        "<binPacking>" + list + "<condition> (eq,-1) </condition></binPacking>",
        3,
        0,
        2,
        t -> {
          int[] load = binLoads(t, sizes, 0, 2);
          for (int i = 0; i < 3; i++) {
            if (load[t[i]] != -1) {
              return false;
            }
          }
          return true;
        });
    check(
        vars(3, 0, 2),
        "<binPacking>" + list + "<condition> (le,0) </condition></binPacking>",
        3,
        0,
        2,
        t -> {
          int[] load = binLoads(t, sizes, 0, 2);
          for (int i = 0; i < 3; i++) {
            if (load[t[i]] > 0) {
              return false;
            }
          }
          return true;
        });
    check(
        vars(3, 0, 1),
        "<binPacking>" + list + "<loads> -1 2 </loads></binPacking>",
        3,
        0,
        1,
        t -> Arrays.equals(binLoads(t, sizes, 0, 1), new int[] {-1, 2}));
    check(
        vars(3, 0, 1),
        "<binPacking>" + list + "<limits> 0 1 </limits></binPacking>",
        3,
        0,
        1,
        t -> binLoads(t, sizes, 0, 1)[0] <= 0 && binLoads(t, sizes, 0, 1)[1] <= 1);
    check(
        vars(3, 0, 1),
        "<binPacking>" + list + "<conditions> (lt,0) (ge,1) </conditions></binPacking>",
        3,
        0,
        1,
        t -> binLoads(t, sizes, 0, 1)[0] < 0 && binLoads(t, sizes, 0, 1)[1] >= 1);
  }

  /**
   * A binPacking with one condition per bin leaves an item free to go to a bin outside the
   * conditions (XCSP3-core 3.2, semantics 43: for all b in 1..|C|; the XCSP3 solution checker
   * checks the bins startIndex..startIndex+|C|-1 only): the items were restricted to the bins of
   * the conditions, which lost the solutions with an item elsewhere.
   */
  @Test
  void binPackingConditionsLeaveTheOtherBinsFree() throws IOException {
    int[] sizes = {3, 1, 2};
    check(
        vars(3, -1, 3),
        "<binPacking><list> x[] </list><sizes> 3 1 2 </sizes>"
            + "<conditions startIndex=\"1\"> (ge,3) (eq,0) </conditions></binPacking>",
        3,
        -1,
        3,
        t -> binLoads(t, sizes, 1, 2)[0] >= 3 && binLoads(t, sizes, 1, 2)[1] == 0);
  }

  /**
   * A cell of a constant matrix beyond JaCoP's range that the value may take leaves no
   * unsatisfiability claim: its row was left out of the table, so v = m[0][0] = 4294967297 with v
   * >= 10 (or v = 1000000000, a value JaCoP does not hold) was reported unsatisfiable, and with
   * every cell beyond the range too.
   */
  @Test
  void aMatrixCellBeyondJaCoPsRangeClaimsNoUnsatisfiability() throws IOException {
    for (String cell : new String[] {"4294967297", "1000000000", "-1000000000"}) {
      for (String rest : new String[] {"7)(9,8)", cell + ")(" + cell + "," + cell + ")"}) {
        String out =
            competitionOutput(
                "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"i\"> 0..1 </var>"
                    + "<var id=\"j\"> 0..1 </var><var id=\"v\"> -infinity..+infinity </var>"
                    + "</variables><constraints><element><matrix> ("
                    + cell
                    + ","
                    + rest
                    + " </matrix><index> i j </index><value> v </value></element>"
                    + "<intension> ne(v,7) </intension><intension> ne(v,8) </intension>"
                    + "<intension> ne(v,9) </intension></constraints></instance>");
        assertTrue(out.contains("s UNKNOWN"), cell + " " + rest + ": " + out);
      }
    }
  }

  /**
   * A binPacking with limits or loads leaves an item free to go to a bin outside 0..k-1: the XCSP3
   * solution checker reads both as the conditions (le,c) or (eq,l) on the bins 0..k-1, which leave
   * the other bins free; the items were restricted to 0..k-1, so x in 2..3 with limits 3 3 was
   * reported unsatisfiable.
   */
  @Test
  void binPackingLimitsAndLoadsLeaveTheOtherBinsFree() throws IOException {
    int[] sizes = {2, 2};
    String list = "<list> x[] </list><sizes> 2 2 </sizes>";
    check(
        vars(2, 2, 3),
        "<binPacking>" + list + "<limits> 3 3 </limits></binPacking>",
        2,
        2,
        3,
        t -> true);
    check(
        vars(2, 0, 2),
        "<binPacking>" + list + "<limits> 3 3 </limits></binPacking>",
        2,
        0,
        2,
        t -> binLoads(t, sizes, 0, 1)[0] <= 3 && binLoads(t, sizes, 0, 1)[1] <= 3);
    int[][] doms = {{0, 1, 2}, {0, 1, 2}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 4}};
    check(
        vars(2, 0, 2) + "<array id=\"l\" size=\"[2]\"> 0..4 </array>",
        "<binPacking>" + list + "<loads> l[] </loads></binPacking>",
        doms,
        t -> {
          int[] load = binLoads(t, sizes, 0, 1);
          return load[0] == t[2] && load[1] == t[3];
        });
  }

  /**
   * A regular whose labels spread beyond JaCoP's range leaves out the transitions no variable can
   * take: the renumbering wrote the label 3000000000 into array_int_element, which the FlatZinc
   * parser rejects, so a decidable instance was answered UNKNOWN; a label a variable may take still
   * gives no claim of unsatisfiability.
   */
  @Test
  void regularLeavesOutLabelsNoVariableTakes() throws IOException {
    String automaton =
        "<regular><list> x[] </list><transitions> (a,0,a)(a,5,b)(b,5,b)(b,3000000000,a)"
            + " </transitions><start> a </start><final> b </final></regular>";
    check(
        "<array id=\"x\" size=\"[2]\"> 0 5 </array>",
        automaton,
        new int[][] {{0, 5}, {0, 5}},
        t -> t[1] == 5);
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables><array id=\"x\" size=\"[2]\">"
                + " 0 3000000000 </array></variables><constraints>"
                + automaton
                + "</constraints></instance>");
    assertTrue(out.contains("s UNKNOWN"), out);
  }

  /**
   * An element over a list, or a matrix with a variable cell, with an entry beyond JaCoP's range
   * answers when that entry is decidable: the constant went into array_int_element, which the
   * FlatZinc parser rejects, so the answer was UNKNOWN.
   */
  @Test
  void elementListDecidesEntriesBeyondJaCoPsRange() throws IOException {
    String ij = "<var id=\"i\"> 0..1 </var><var id=\"j\"> 0..1 </var>";
    String v = "<var id=\"v\"> 0..9 </var>";
    int[] bit = {0, 1};
    int[] digit = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
    check(
        "<var id=\"i\"> 0..1 </var>" + v,
        "<element><list> 5 -3000000000 </list><index> i </index><value> v </value></element>",
        new int[][] {bit, digit},
        t -> t[0] == 0 && t[1] == 5);
    check(
        "<var id=\"i\"> 0..2 </var>",
        "<element><list> 5 3000000000 1 </list><index> i </index><condition> (gt,7) </condition>"
            + "</element>",
        new int[][] {{0, 1, 2}},
        t -> t[0] == 1);
    check(
        ij + v,
        "<element><matrix> (v,3000000000)(1,2) </matrix><index> i j </index><value> v </value>"
            + "</element>",
        new int[][] {bit, bit, digit},
        t -> t[0] == 0 && t[1] == 0 || t[0] == 1 && t[2] == t[1] + 1);
  }

  /**
   * An element over a constant matrix with a constant value or a condition decides a cell beyond
   * JaCoP's range: the cell was left out with the domains marked cut, so (gt,7) over (5,
   * 3000000000)(1,2) was answered UNKNOWN and (gt,8) over (600000000,7)(9,8) lost i = 0, j = 0.
   */
  @Test
  void elementMatrixDecidesCellsBeyondJaCoPsRange() throws IOException {
    String ij = "<var id=\"i\"> 0..1 </var><var id=\"j\"> 0..1 </var>";
    int[] bit = {0, 1};
    long[][] m = {{5, 3000000000L}, {1, 2}};
    check(
        ij,
        "<element><matrix> (5,3000000000)(1,2) </matrix><index> i j </index>"
            + "<condition> (gt,7) </condition></element>",
        new int[][] {bit, bit},
        t -> m[t[0]][t[1]] > 7);
    check(
        ij,
        "<element><matrix> (5,3000000000)(1,2) </matrix><index> i j </index>"
            + "<value> 3000000000 </value></element>",
        new int[][] {bit, bit},
        t -> m[t[0]][t[1]] == 3000000000L);
    check(
        ij,
        "<element><matrix> (600000000,7)(9,8) </matrix><index> i j </index>"
            + "<condition> (gt,8) </condition></element>",
        new int[][] {bit, bit},
        t -> t[1] == 0);
    check(
        ij + "<var id=\"v\"> 0..9 </var>",
        "<element><matrix> (5,3000000000)(1,2) </matrix><index> i j </index>"
            + "<condition> (gt,v) </condition></element>",
        new int[][] {bit, bit, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}},
        t -> m[t[0]][t[1]] > t[2]);
  }

  /**
   * A binPacking with one condition chooses its decomposition by the number of bins the items may
   * take, not by their span: 3 items over {0, 99998} made a load variable and a clause for each of
   * the 99999 values between (7 s), and 400 items over {0, 200000} a reified equality for each pair
   * of items.
   */
  @Test
  void binPackingWithOneConditionMakesALoadPerBinTheItemsMayTake() throws IOException {
    check(
        "<array id=\"x\" size=\"[3]\"> 0 99998 </array>",
        "<binPacking><list> x[] </list><sizes> 1 1 1 </sizes><condition> (ge,2) </condition>"
            + "</binPacking>",
        new int[][] {{0, 99998}, {0, 99998}, {0, 99998}},
        t -> t[0] == t[1] && t[1] == t[2]);
    String fzn = Files.readString(tmp.resolve("model.fzn"), StandardCharsets.UTF_8);
    assertTrue(fzn.length() < 5000, "FlatZinc of " + fzn.length() + " characters");
  }

  /**
   * A regular whose few labels spread over a wide span numbers them in order: below the size limit
   * its table was written over the whole span (labels 0 and 40000000: 40 million entries, 4.6 s).
   */
  @Test
  void regularNumbersFewLabelsOverAWideSpan() throws IOException {
    check(
        "<array id=\"x\" size=\"[3]\"> 0 2000000 </array>",
        "<regular><list> x[] </list><transitions> (a,0,a)(a,2000000,b)(b,0,b) </transitions>"
            + "<start> a </start><final> b </final></regular>",
        new int[][] {{0, 2000000}, {0, 2000000}, {0, 2000000}},
        t ->
            (t[0] == 2000000 ? 1 : 0) + (t[1] == 2000000 ? 1 : 0) + (t[2] == 2000000 ? 1 : 0) == 1);
    String fzn = Files.readString(tmp.resolve("model.fzn"), StandardCharsets.UTF_8);
    assertTrue(fzn.length() < 5000, "FlatZinc of " + fzn.length() + " characters");
  }

  /**
   * An element cell beyond JaCoP's range that meets the value or the condition for every value
   * while the end of the range does not marks the domains cut: it was left out unmarked, so i = 0
   * was lost and UNSATISFIABLE or a wrong OPTIMUM FOUND was claimed.
   */
  @Test
  void anElementCellBeyondJaCoPsRangeThatAlwaysMeetsItsConditionClaimsNoUnsatisfiability()
      throws IOException {
    String head = "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"i\"> 0..1 </var>";
    String[] csp = {
      "<var id=\"y\"> 0..3 </var></variables><constraints><element><list> 536870910 y </list>"
          + "<index> i </index><condition> (gt,536870909) </condition></element>",
      "<var id=\"y\"> 0..3 </var></variables><constraints><element><list> 5000000000 y </list>"
          + "<index> i </index><value> 5000000000 </value></element>",
      "<var id=\"w\"> 0 536870909 </var></variables><constraints><element><list> 5000000000 1"
          + " </list><index> i </index><condition> (gt,w) </condition></element>"
          + "<intension> eq(w,536870909) </intension>",
      "<var id=\"j\"> 0..1 </var><var id=\"w\"> 0 536870909 </var></variables><constraints>"
          + "<element><matrix> (5000000000,1)(2,3) </matrix><index> i j </index>"
          + "<condition> (gt,w) </condition></element><intension> eq(w,536870909) </intension>"
    };
    for (String c : csp) {
      String out = competitionOutput(head + c + "</constraints></instance>");
      assertFalse(out.contains("s UNSATISFIABLE"), c + "\n" + out);
    }
    String cop =
        head.replace("CSP", "COP")
            + "<var id=\"w\"> 0 536870909 </var></variables><constraints><element><list> 5000000000"
            + " 1 </list><index> i </index><condition> (gt,w) </condition></element></constraints>"
            + "<objectives><maximize> w </maximize></objectives></instance>";
    String out = competitionOutput(cop);
    assertFalse(out.contains("s OPTIMUM FOUND"), out);
  }

  /**
   * An mdd label, a member item and an element entry beyond JaCoP's range are left out instead of
   * written into the FlatZinc model, whose parser stopped on them (UNKNOWN): the label 3000000000
   * of an mdd, the item 4294967297 of an element without index, and an element entry after the
   * model was found inconsistent.
   */
  @Test
  void mddLabelsAndElementItemsBeyondJaCoPsRangeAreLeftOut() throws IOException {
    int[] d = {0, 5};
    check(
        "<array id=\"x\" size=\"[2]\"> 0 5 </array>",
        "<mdd><list> x[] </list><transitions> (r,0,a)(r,5,b)(a,5,t)(b,3000000000,t)(b,5,t)"
            + " </transitions></mdd>",
        new int[][] {d, d},
        t -> t[1] == 5);
    check(
        "<array id=\"x\" size=\"[2]\"> 0 5 </array>",
        "<mdd><list> x[] </list><transitions> (r,0,a)(r,3000000000,b)(a,5,t)(b,5,t)"
            + " </transitions></mdd>",
        new int[][] {d, d},
        t -> t[0] == 0 && t[1] == 5);
    int[] x = {0, 1, 2};
    check(
        "<array id=\"x\" size=\"[2]\"> 0..2 </array><var id=\"v\"> 0..9 </var>",
        "<element><list> 4294967297 x[0] 3 </list><value> v </value></element>",
        new int[][] {{0, 1, 2, 3, 4, 5, 6, 7, 8, 9}, x, x},
        t -> t[0] == t[1] || t[0] == 3);
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables><array id=\"x\" size=\"[2]\">"
                + " 0 5 </array><var id=\"e\"> 7 </var><var id=\"k\"> 1..3 </var></variables>"
                + "<constraints><intension> eq(e,8) </intension><element><list> 5 -3000000000"
                + " x[0] </list><index> k </index><value> x[1] </value></element></constraints>"
                + "</instance>");
    assertTrue(out.contains("s UNSATISFIABLE"), out);
  }

  /**
   * A member whose value is a constant: an item beyond JaCoP's range that is not the value marked
   * the domains cut (s UNKNOWN for an unsatisfiable model), a value beyond the range that a
   * constant item meets was written into the FlatZinc model, whose parser stopped (s UNKNOWN, exit
   * 1), and so was an mdd list holding a constant beyond the range.
   */
  @Test
  void aMemberOfAConstantAndAnMddOverAConstantBeyondJaCoPsRangeAreDecided() throws IOException {
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"x\"> 0 1 </var>"
                + "</variables><constraints><element><list> 5000000000 x </list><value> 3"
                + " </value></element></constraints></instance>");
    assertTrue(out.contains("s UNSATISFIABLE"), out);
    int[] z = {0, 1};
    check(
        "<array id=\"z\" size=\"[1]\"> 0 1 </array>",
        "<element><list> 2147483648 2 5000000000 z[0] </list><value> 5000000000 </value>"
            + "</element>",
        new int[][] {z},
        t -> true);
    // no label beyond the range: the constant meets none, no path
    out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"z\"> 0 5 </var>"
                + "</variables><constraints><mdd><list> z 3000000000 </list><transitions>"
                + " (r,0,a)(a,5,t) </transitions></mdd></constraints></instance>");
    assertTrue(out.contains("s UNSATISFIABLE"), out);
    // the label of the constant is left out: no claim
    out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"z\"> 0 5 </var>"
                + "</variables><constraints><mdd><list> z 3000000000 </list><transitions>"
                + " (r,0,a)(a,3000000000,t) </transitions></mdd></constraints></instance>");
    assertTrue(out.contains("s UNKNOWN"), out);
  }

  /**
   * A lex whose list is compared with a vector of values: the standard form has the values in a
   * second {@code <list>}; a {@code <limit>} child, which the official parsers do not define, was
   * dropped silently (x[0] x[1] in 2..3 at most (1, 1) was satisfiable) and is now read as the
   * second vector. A matrix with a limit is unsupported.
   */
  @Test
  void lexWithALimitComparesTheListWithTheLimit() throws IOException {
    int[][] limits = {{1, 1, 1}, {1, 0, 2}, {0, 2, 0}, {2, 2, 2}};
    for (int[] l : limits) {
      String values = l[0] + " " + l[1] + " " + l[2];
      for (String form :
          new String[] {"<list> " + values + " </list>", "<limit> " + values + " </limit>"}) {
        for (String op : new String[] {"lt", "le", "gt", "ge"}) {
          check(
              vars(3, 0, 2),
              "<lex><list> x[] </list>" + form + "<operator> " + op + " </operator></lex>",
              3,
              0,
              2,
              t -> {
                int c = Arrays.compare(t, l);
                return switch (op) {
                  case "lt" -> c < 0;
                  case "le" -> c <= 0;
                  case "gt" -> c > 0;
                  default -> c >= 0;
                };
              });
        }
      }
    }
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                + vars(2, 2, 3)
                + "</variables><constraints><lex><list> x[0] x[1] </list><limit> 1 1 </limit>"
                + "<operator> le </operator></lex></constraints></instance>");
    assertTrue(out.contains("s UNSATISFIABLE"), out);
    out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                + vars(4, 0, 1)
                + "</variables><constraints><lex><matrix> (x[0],x[1])(x[2],x[3]) </matrix>"
                + "<limit> 0 0 </limit><operator> le </operator></lex></constraints></instance>");
    assertTrue(out.contains("s UNSUPPORTED"), out);
  }

  /**
   * An allEqual with {@code <except>} ignored the excepted values: a = 0, b = 1 except 0 was
   * unsatisfiable.
   */
  @Test
  void allEqualWithExceptLeavesTheExceptedValuesFree() throws IOException {
    String[] excepts = {"0", "1 3", "-1 2", "0 1 2"};
    int[][] sets = {{0}, {1, 3}, {-1, 2}, {0, 1, 2}};
    for (int k = 0; k < excepts.length; k++) {
      Set<Integer> e = new TreeSet<>();
      for (int v : sets[k]) {
        e.add(v);
      }
      check(
          vars(4, -1, 3),
          "<allEqual><list> x[] </list><except> " + excepts[k] + " </except></allEqual>",
          4,
          -1,
          3,
          t -> {
            for (int i = 0; i < t.length; i++) {
              for (int j = i + 1; j < t.length; j++) {
                if (!e.contains(t[i]) && !e.contains(t[j]) && t[i] != t[j]) {
                  return false;
                }
              }
            }
            return true;
          });
    }
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"a\"> 0 </var>"
                + "<var id=\"b\"> 1 </var></variables><constraints><allEqual><list> a b </list>"
                + "<except> 0 </except></allEqual></constraints></instance>");
    assertTrue(out.contains("s SATISFIABLE"), out);
  }

  /**
   * The tuples of a hybrid (smart) table hold unary conditions such as {@code ≠1}, which the reader
   * took for separators: (0,≠1) was read as (0,1) and answered. They are unsupported.
   */
  @Test
  void hybridTableConditionsAreUnsupported() throws IOException {
    for (String tuple :
        new String[] {"(0,≠1)(1,≠1)", "(0,!=1)(1,!=1)", "(0,&gt;=1)", "(0,&lt;2)"}) {
      for (String fix : new String[] {"eq(x[1],1)", "eq(x[1],0)"}) {
        String out =
            competitionOutput(
                "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                    + vars(2, 0, 1)
                    + "</variables><constraints><extension><list> x[0] x[1] </list><supports> "
                    + tuple
                    + " </supports></extension><intension> "
                    + fix
                    + " </intension></constraints></instance>");
        assertTrue(out.contains("s UNSUPPORTED"), tuple + " " + fix + ": " + out);
      }
    }
    // separators that stay allowed
    check(
        vars(2, 0, 2),
        "<extension><list> x[0] x[1] </list><supports>\t(0, 1)\n(1,*) (2,0)\r\n</supports></extension>",
        2,
        0,
        2,
        t -> t[0] == 0 && t[1] == 1 || t[0] == 1 || t[0] == 2 && t[1] == 0);
  }

  /**
   * A cumulative with a negative height was posted as it was: heights -1 and 2 over tasks at 0 and
   * 1 of length 2 with capacity 1 load 2 at time 2, yet the instance was satisfiable. A height that
   * can be negative is unsupported.
   */
  @Test
  void cumulativeWithANegativeHeightIsUnsupported() throws IOException {
    for (String heights : new String[] {"-1 2", "h 2"}) {
      String out =
          competitionOutput(
              "<instance format=\"XCSP3\" type=\"CSP\"><variables><var id=\"a\"> 0 </var>"
                  + "<var id=\"b\"> 1 </var><var id=\"h\"> -1 0 </var></variables>"
                  + "<constraints><cumulative><origins> a b </origins><lengths> 2 2 </lengths>"
                  + "<heights> "
                  + heights
                  + " </heights><condition> (le,1) </condition></cumulative></constraints>"
                  + "</instance>");
      assertTrue(out.contains("s UNSUPPORTED"), heights + ": " + out);
    }
  }

  /**
   * Under the virtual clock the watchdog answered at the time limit and its margin on the wall
   * clock, while the search counts its work and may take longer: at -t 3000 a run of 400 variables
   * was cut after 4 s of the wall clock, in the middle of a search that needs 7 s, and printed
   * another last solution from run to run. It now waits as long as the watchdog of the FlatZinc
   * front end (jacop.virtualClock.wallFactor times as long, here 4). The search's own budget is out
   * of reach here, so the watchdog ends the run after 8 s, and not after 2 s.
   */
  @Test
  void watchdogWaitsForTheVirtualClock() throws IOException, InterruptedException {
    String cop = randomCop();
    Path hard = tmp.resolve("virtual.xml");
    Files.writeString(hard, cop, StandardCharsets.UTF_8);
    List<String> command =
        List.of(
            Path.of(System.getProperty("java.home"), "bin", "java").toString(),
            "-Djacop.virtualClock=true",
            "-Djacop.virtualClock.propagationsPerMs=1000000000",
            "-Djacop.virtualClock.wallFactor=4",
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.xcsp.Xcsp2jacop",
            "--lcg",
            "off",
            "-t",
            "1000",
            hard.toString());
    Process p =
        new ProcessBuilder(command)
            .redirectError(tmp.resolve("virtual.err").toFile())
            .redirectOutput(tmp.resolve("virtual.out").toFile())
            .start();
    boolean early = p.waitFor(5, TimeUnit.SECONDS);
    boolean ended = early || p.waitFor(30, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly().waitFor();
    }
    String out = Files.readString(tmp.resolve("virtual.out"));
    assertFalse(early, out);
    assertTrue(ended, "no watchdog: " + out);
    assertTrue(out.contains("\ns "), out);
  }

  // a COP of 60 variables 0..40 with 30 random weighted sums at least a bound, which depth-first
  // search improves for a long time
  private static String randomCop() {
    Random random = new Random(3);
    int n = 60;
    StringBuilder xs = new StringBuilder();
    StringBuilder weights = new StringBuilder();
    for (int i = 0; i < n; i++) {
      xs.append(" x[").append(i).append(']');
      weights.append(' ').append(1 + random.nextInt(9));
    }
    StringBuilder cop = new StringBuilder("<instance format=\"XCSP3\" type=\"COP\"><variables>");
    cop.append("<array id=\"x\" size=\"[").append(n).append("]\"> 0..40 </array>");
    cop.append("</variables><constraints>");
    for (int k = 0; k < 30; k++) {
      StringBuilder list = new StringBuilder();
      StringBuilder coeffs = new StringBuilder();
      int sum = 0;
      for (int j = 0; j < 6; j++) {
        int c = 1 + random.nextInt(9);
        sum += c;
        list.append(" x[").append(random.nextInt(n)).append(']');
        coeffs.append(' ').append(c);
      }
      cop.append("<sum><list>").append(list).append(" </list><coeffs>").append(coeffs);
      cop.append(" </coeffs><condition> (ge,").append(sum * (10 + random.nextInt(16)));
      cop.append(") </condition></sum>");
    }
    cop.append("</constraints><objectives><minimize type=\"sum\"><list>").append(xs);
    cop.append(" </list><coeffs>").append(weights).append(" </coeffs></minimize></objectives>");
    cop.append("</instance>");
    return cop.toString();
  }

  /**
   * Under the virtual clock the solver got the time limit less the time it took to read the
   * instance on the wall clock, which differs from run to run: at -t 3000 a run of 400 variables
   * printed 366, 367 or 368 solutions. It now gets the whole limit, as the search counts its work
   * only. Here, at 50 calls of consistency to a millisecond, the run prints as many solutions as
   * the FlatZinc model solved with the same -t; before, the 100 ms or so of reading in a new JVM
   * left some 5,000 calls fewer and 139 solutions instead of 145.
   */
  @Test
  void solverGetsTheWholeTimeLimitUnderTheVirtualClock() throws IOException, InterruptedException {
    Path xml = tmp.resolve("limit.xml");
    Files.writeString(xml, randomCop(), StandardCharsets.UTF_8);
    Path fzn = tmp.resolve("limit.fzn");
    assertEquals(
        0, Xcsp2jacop.run(new String[] {"--fzn", fzn.toString(), "--fzn-only", xml.toString()}));
    String xcsp =
        virtualClockRun("org.jacop.fz.xcsp.Xcsp2jacop", "limit-xcsp", List.of(xml.toString()));
    String flatzinc =
        virtualClockRun("org.jacop.fz.Fz2jacop", "limit-fzn", List.of("-a", fzn.toString()));
    long solutions = xcsp.lines().filter(l -> l.startsWith("o ")).count();
    assertTrue(solutions > 0, xcsp);
    assertEquals(flatzinc.lines().filter("----------"::equals).count(), solutions, xcsp);
  }

  // runs a front end under the virtual clock, 50 calls of consistency to a millisecond, at -t 1000
  // without learning, and returns what it printed
  private String virtualClockRun(String main, String name, List<String> args)
      throws IOException, InterruptedException {
    List<String> command =
        new ArrayList<>(
            List.of(
                Path.of(System.getProperty("java.home"), "bin", "java").toString(),
                "-Djacop.virtualClock=true",
                "-Djacop.virtualClock.propagationsPerMs=50",
                "-cp",
                System.getProperty("java.class.path"),
                main,
                "--lcg",
                "off",
                "-t",
                "1000"));
    command.addAll(args);
    Process p =
        new ProcessBuilder(command)
            .redirectError(tmp.resolve(name + ".err").toFile())
            .redirectOutput(tmp.resolve(name + ".out").toFile())
            .start();
    if (!p.waitFor(60, TimeUnit.SECONDS)) {
      p.destroyForcibly().waitFor();
    }
    return Files.readString(tmp.resolve(name + ".out"));
  }

  /**
   * A lex chain whose first list is empty and the others not was read as a chain of empty vectors
   * and dropped (issue #1051): the length of every list was checked only for elements of the first.
   */
  @Test
  void lexChainWithAnEmptyFirstListIsUnsupported() throws IOException {
    String out =
        competitionOutput(
            "<instance format=\"XCSP3\" type=\"CSP\"><variables>"
                + vars(2, 0, 1)
                + "<array id=\"y\" size=\"[2]\"> 0..1 </array>"
                + "</variables><constraints><lex><list></list><list> x[] </list><list> y[] </list>"
                + "<operator> lt </operator></lex></constraints></instance>");
    assertTrue(out.contains("s UNSUPPORTED"), out);
  }

  /**
   * A group posted one short table twice with two star values, and a later table of the same
   * content took the parameter of the second star under the first one (issue #1026): z = (2, 1) was
   * lost and the instance was unsatisfiable.
   */
  @Test
  void aSharedShortTableKeepsTheParameterOfItsStar() throws IOException {
    check(
        "<array id=\"x\" size=\"[2]\"> 0..2 </array>"
            + "<array id=\"y\" size=\"[2]\"> -5..2 </array>"
            + "<array id=\"z\" size=\"[2]\"> 0..2 </array>",
        "<group><extension><list> %0 %1 </list><supports> (0,*)(*,1) </supports></extension>"
            + "<args> x[0] x[1] </args><args> y[0] y[1] </args></group>"
            + "<extension><list> z[0] z[1] </list><supports> (0,*)(*,1) </supports></extension>"
            + "<intension> eq(z[0],2) </intension><intension> eq(x[0],2) </intension>"
            + "<intension> eq(y[0],2) </intension>",
        new int[][] {
          {0, 1, 2},
          {0, 1, 2},
          {-5, -4, -3, -2, -1, 0, 1, 2},
          {-5, -4, -3, -2, -1, 0, 1, 2},
          {0, 1, 2},
          {0, 1, 2}
        },
        t -> t[0] == 2 && t[1] == 1 && t[2] == 2 && t[3] == 1 && t[4] == 2 && t[5] == 1);
  }
}
