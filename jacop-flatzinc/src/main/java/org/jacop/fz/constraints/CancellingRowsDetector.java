/*
 * CancellingRowsDetector.java
 * <p>
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2026 Krzysztof Kuchcinski and Radoslaw Szymanek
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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.jacop.constraints.LinearInt;
import org.jacop.core.FailException;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.fz.ASTConstElem;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.SimpleNode;

/**
 * It adds the sum of two linear constraints of a model in which two or more of their wide variables
 * cancel, as a redundant constraint over the variables that are left. Bounds propagation of two
 * rows whose terms over two variables are proportional with opposite signs, such as {@code w - p <=
 * 3} and {@code obj = p - w}, moves the bounds of these variables only by a few units each time
 * round once their sum is violated, here when the objective bound reaches {@code obj <= -4}: over
 * domains of 10^9 values it runs for hours or, under lazy clause generation, out of memory as each
 * round adds new atoms. The sum, here {@code obj >= -3}, fails or prunes at once. Rows whose shared
 * variables do not cancel converge geometrically, and narrow variables stop the creeping soon, so
 * only rows sharing two variables of more than {@value #WIDE} values take part, and a sum that the
 * root domains already satisfy is left out.
 *
 * <p>The rows are {@code int_lin_le} and {@code int_lin_eq} without reification that no other
 * detector replaced and that use no variable left out of the model, read just before the
 * constraints of the model are posted, with their fixed variables folded into the constant. A sum
 * longer than the shorter of its two rows is left out, as a dense row that costs more propagation
 * than it is likely to save: wwtpp, whose capacity rows overlap, got 260 of them. The sums are
 * computed exactly and left out when they overflow, imposed as implied constraints with one
 * propagation and do not count in the degrees of their variables. A proof does not derive them, so
 * the detector is off under {@code --proof}; {@code org.jacop.fz.cancellingRows=false} turns it
 * off.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class CancellingRowsDetector {

  /** The fewest values of a variable over which bounds propagation may creep for long. */
  static final long WIDE = 1000;

  /**
   * The most rows read for which the relaxation is checked before posting, see {@link #fewRows}.
   */
  static final int FEW_ROWS = 100;

  /** The most sums posted. */
  static final int MAX_SUMS = 1000;

  /**
   * The most terms read to find and compare the rows that share wide variables, both rows of a pair
   * whose sum is built counted.
   */
  static final long BUDGET = 5_000_000L;

  /** The longest sum posted, which lazy clause generation does not split. */
  static final int MAX_TERMS = 16;

  /** The most ratios of the weights of shared variables tried for a pair of rows. */
  static final int MAX_RATIOS = 4;

  /** The largest coefficient of a sum posted, which keeps its products within a long. */
  static final long MAX_WEIGHT = 1L << 20;

  private final Support support;

  private final Set<SimpleNode> replaced;

  private final List<Row> rows = new ArrayList<>();

  // the rows of each wide variable
  private final Map<IntVar, List<Integer>> wideRows = new IdentityHashMap<>();

  private final Set<String> posted = new HashSet<>();

  private long work;

  // the sums built, posted or not
  private int built;

  // the variables the front end leaves out of the model
  private final Set<Var> unused = Collections.newSetFromMap(new IdentityHashMap<>());

  private boolean changed;

  private final List<Row> sums = new ArrayList<>();

  /**
   * It creates a detector reading the model through the given support.
   *
   * @param support the support of the FlatZinc front end.
   * @param replaced the constraints that other detectors replaced, left out.
   * @param unused the variables left out of the model; rows over them are left out.
   */
  public CancellingRowsDetector(
      Support support, Set<SimpleNode> replaced, Collection<? extends Var> unused) {
    this.support = support;
    this.replaced = replaced;
    this.unused.addAll(unused);
  }

  /**
   * It tells whether the rows read are few enough for a check of the linear relaxation before the
   * model is posted to cost next to nothing.
   *
   * @return true when at most {@value #FEW_ROWS} rows were read.
   */
  public boolean fewRows() {
    return rows.size() <= FEW_ROWS;
  }

  /**
   * It tells if the detection is on.
   *
   * @return false if the system property org.jacop.fz.cancellingRows is false.
   */
  public static boolean enabled() {
    return !"false".equalsIgnoreCase(System.getProperty("org.jacop.fz.cancellingRows"));
  }

  /**
   * It posts the sums of the rows of the model whose wide variables cancel.
   *
   * @param astTree the root of the parsed model.
   * @return whether a sum pruned a domain.
   * @throws FailException when such a sum has no solution in the domains.
   */
  public boolean detect(SimpleNode astTree) {
    if (support.store.isProofLogging()) {
      return false;
    }
    support.forEachConstraint(astTree, this::collect);
    int[] shared = new int[rows.size()];
    List<Integer> touched = new ArrayList<>();
    for (int i = 0; i < rows.size() && posted.size() < MAX_SUMS && work < BUDGET; i++) {
      partners(i, shared, touched);
      pairs(rows.get(i), shared, touched);
      touched.clear();
    }
    if (support.options.debug()) {
      FzConsole.println(
          "% cancelling rows: "
              + rows.size()
              + " rows, "
              + built
              + " sums built, "
              + sums.size()
              + " imposed, "
              + work
              + " terms read");
    }
    return imposeSums() || changed;
  }

  // posts the sums of row i with the later rows j that share two wide variables with it
  private void pairs(Row row, int[] shared, List<Integer> touched) {
    Map<IntVar, Long> terms = row.terms();
    work += row.vars.length;
    for (int j : touched) {
      if (shared[j] >= 2 && posted.size() < MAX_SUMS && work < BUDGET) {
        Row other = rows.get(j);
        work += other.vars.length;
        Row sum = row.cancel(terms, other);
        if (sum != null) {
          // building the sum read this row too
          work += row.vars.length;
          built++;
          if (sum.vars.length <= Math.min(row.vars.length, other.vars.length)) {
            post(sum);
          }
        }
      }
      shared[j] = 0;
    }
  }

  // counts in shared[j] the wide variables row i shares with each later row j
  private void partners(int i, int[] shared, List<Integer> touched) {
    for (IntVar v : rows.get(i).vars) {
      List<Integer> of = wideRows.get(v);
      if (of == null) {
        continue;
      }
      work += of.size();
      for (int j : of) {
        if (j > i && shared[j]++ == 0) {
          touched.add(j);
        }
      }
    }
  }

  private void collect(ASTConstElem node) {
    String name = node.getName();
    boolean eq = "int_lin_eq".equals(name);
    if (!eq && !"int_lin_le".equals(name)
        || replaced.contains(node)
        || support.controlSubstitution(node) != null) {
      return;
    }
    int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    if (a == null || x == null || a.length != x.length || anyUnused(x)) {
      return;
    }
    Row row = Row.of(x, a, support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2)), eq);
    if (row == null || row.wideCount() < 2) {
      return;
    }
    int index = rows.size();
    rows.add(row);
    for (IntVar v : row.vars) {
      if (wide(v)) {
        wideRows.computeIfAbsent(v, k -> new ArrayList<>()).add(index);
      }
    }
  }

  private boolean anyUnused(IntVar[] x) {
    for (IntVar v : x) {
      if (unused.contains(v)) {
        return true;
      }
    }
    return false;
  }

  static boolean wide(IntVar v) {
    return (long) v.max() - v.min() >= WIDE;
  }

  // posts a sum over at least two variables, or prunes the one variable it has
  private void post(Row sum) {
    if (sum.vars.length == 0) {
      if (sum.eq ? sum.b != 0 : sum.b < 0) {
        throw Store.failException;
      }
      return;
    }
    if (sum.vars.length == 1) {
      prune(sum);
      return;
    }
    if (sum.vars.length > MAX_TERMS || sum.entailed() || !posted.add(sum.key())) {
      return;
    }
    sums.add(sum);
  }

  // imposes the sums, implied, with one propagation, and tells whether it pruned a domain
  private boolean imposeSums() {
    if (sums.isEmpty()) {
      return false;
    }
    long width = width();
    Store store = support.store;
    support.implied(() -> sums.forEach(sum -> store.impose(sum.linearInt())));
    support.propagateUntilTimeOut(
        () -> {
          if (!store.consistency()) {
            throw Store.failException;
          }
        });
    return width() < width;
  }

  // the sum of the widths of the domains of the variables of the sums
  private long width() {
    long width = 0;
    for (Row sum : sums) {
      for (IntVar v : sum.vars) {
        width += (long) v.max() - v.min();
      }
    }
    return width;
  }

  // a * x <= b or a * x = b, with a = 1 or -1 after the division by the gcd
  private void prune(Row sum) {
    IntVar x = sum.vars[0];
    long a = sum.weights[0];
    long lo = sum.eq || a < 0 ? Math.max(x.min(), sum.b * a) : x.min();
    long hi = sum.eq || a > 0 ? Math.min(x.max(), sum.b * a) : x.max();
    if (lo > hi) {
      throw Store.failException;
    }
    if (lo > x.min() || hi < x.max()) {
      changed = true;
      Store store = support.store;
      x.domain.in(store.level, x, (int) lo, (int) hi);
    }
  }

  /**
   * A row sum(weights[k] * vars[k]) &lt;= b, or = b, over distinct free variables.
   *
   * @param vars the variables.
   * @param weights their weights, none 0.
   * @param b the constant.
   * @param eq true for an equality.
   */
  record Row(IntVar[] vars, long[] weights, long b, boolean eq) {

    // the row of a constraint, with its fixed variables in the constant and repeated ones merged
    static Row of(IntVar[] x, int[] a, long b, boolean eq) {
      try {
        return merged(x, a, b, eq);
      } catch (ArithmeticException e) {
        // the fixed terms overflow
        return null;
      }
    }

    private static Row merged(IntVar[] x, int[] a, long b, boolean eq) {
      Map<IntVar, Long> terms = new LinkedHashMap<>();
      long c = b;
      for (int k = 0; k < x.length; k++) {
        if (x[k].singleton()) {
          c = Math.subtractExact(c, (long) a[k] * x[k].value());
        } else {
          terms.merge(x[k], (long) a[k], Long::sum);
        }
      }
      for (long w : terms.values()) {
        if (Math.abs(w) > MAX_WEIGHT) {
          return null;
        }
      }
      return from(terms, c, eq);
    }

    Map<IntVar, Long> terms() {
      Map<IntVar, Long> terms = new IdentityHashMap<>();
      for (int k = 0; k < vars.length; k++) {
        terms.put(vars[k], weights[k]);
      }
      return terms;
    }

    private static Row from(Map<IntVar, Long> terms, long b, boolean eq) {
      terms.values().removeIf(w -> w == 0);
      IntVar[] vars = terms.keySet().toArray(new IntVar[0]);
      long[] weights = new long[vars.length];
      for (int k = 0; k < vars.length; k++) {
        weights[k] = terms.get(vars[k]);
      }
      return new Row(vars, weights, b, eq);
    }

    int wideCount() {
      int count = 0;
      for (IntVar v : vars) {
        count += wide(v) ? 1 : 0;
      }
      return count;
    }

    /**
     * The sum m * this + n * other with positive multipliers on inequalities in which at least two
     * shared wide variables cancel, divided by the gcd of its weights, or null. The weights of this
     * row are given by variable; the work is linear in the length of the other row until a sum is
     * built.
     */
    Row cancel(Map<IntVar, Long> mine, Row other) {
      List<long[]> pairs = new ArrayList<>();
      for (int k = 0; k < other.vars.length; k++) {
        Long w = mine.get(other.vars[k]);
        if (w != null && wide(other.vars[k])) {
          pairs.add(new long[] {w, other.weights[k]});
        }
      }
      for (int t = 0; t < pairs.size() && t < MAX_RATIOS; t++) {
        long[] multipliers = multipliers(other, pairs.get(t)[0], pairs.get(t)[1]);
        if (multipliers != null && cancelled(pairs, multipliers) >= 2) {
          return sum(other, multipliers[0], multipliers[1]);
        }
      }
      return null;
    }

    // m and n with m * a + n * b = 0, positive on inequalities, or null
    private long[] multipliers(Row other, long a, long b) {
      long g = gcd(a, b);
      long m = b / g;
      long n = -a / g;
      if (!eq && m < 0 || !other.eq && n < 0) {
        m = -m;
        n = -n;
      }
      return !eq && m < 0 || !other.eq && n < 0 ? null : new long[] {m, n};
    }

    // the shared wide variables whose weights a here and b there m * a + n * b cancels
    private static int cancelled(List<long[]> pairs, long[] multipliers) {
      int count = 0;
      for (long[] p : pairs) {
        if (multipliers[0] * p[0] + multipliers[1] * p[1] == 0) {
          count++;
        }
      }
      return count;
    }

    // m * this + n * other divided by the gcd of its weights, or null when it overflows
    private Row sum(Row other, long m, long n) {
      Map<IntVar, Long> terms = new LinkedHashMap<>();
      try {
        for (int k = 0; k < vars.length; k++) {
          terms.merge(vars[k], Math.multiplyExact(m, weights[k]), Math::addExact);
        }
        for (int k = 0; k < other.vars.length; k++) {
          terms.merge(other.vars[k], Math.multiplyExact(n, other.weights[k]), Math::addExact);
        }
        long c = Math.addExact(Math.multiplyExact(m, b), Math.multiplyExact(n, other.b));
        return from(terms, c, eq && other.eq).divided();
      } catch (ArithmeticException e) {
        // the sum overflows: it is not posted
        return null;
      }
    }

    // divided by the gcd of the weights, or null when a weight or the constant is too large
    private Row divided() {
      long g = 0;
      for (long w : weights) {
        g = gcd(g, w);
      }
      if (g == 0) {
        return this;
      }
      if (eq && b % g != 0) {
        // no integer solution: 0 = 1
        return new Row(new IntVar[0], new long[0], 1, true);
      }
      long[] w = new long[weights.length];
      for (int k = 0; k < w.length; k++) {
        w[k] = weights[k] / g;
        if (Math.abs(w[k]) > MAX_WEIGHT) {
          return null;
        }
      }
      long c = Math.floorDiv(b, g);
      return c == (int) c ? new Row(vars, w, c, eq) : null;
    }

    // an inequality that every assignment of the domains satisfies
    boolean entailed() {
      if (eq) {
        return false;
      }
      long max = 0;
      for (int k = 0; k < vars.length; k++) {
        max += weights[k] * (weights[k] > 0 ? vars[k].max() : vars[k].min());
      }
      return max <= b;
    }

    // a redundant constraint, which counts in no degree
    LinearInt linearInt() {
      int[] w = new int[weights.length];
      for (int k = 0; k < w.length; k++) {
        w[k] = (int) weights[k];
      }
      LinearInt row = new LinearInt(vars, w, eq ? "==" : "<=", (int) b);
      row.setDegreeWeight(0);
      return row;
    }

    String key() {
      StringBuilder s = new StringBuilder(eq ? "=" : "<");
      s.append(b);
      for (int k = 0; k < vars.length; k++) {
        s.append(' ').append(weights[k]).append('*').append(vars[k].id());
      }
      return s.toString();
    }

    @Override
    public boolean equals(Object other) {
      if (this == other) {
        return true;
      }
      return other instanceof Row row
          && eq == row.eq
          && b == row.b
          && Arrays.equals(vars, row.vars)
          && Arrays.equals(weights, row.weights);
    }

    @Override
    public int hashCode() {
      int result = Arrays.hashCode(vars);
      result = 31 * result + Arrays.hashCode(weights);
      result = 31 * result + Long.hashCode(b);
      return 31 * result + Boolean.hashCode(eq);
    }

    @Override
    public String toString() {
      return "Row[vars="
          + Arrays.toString(vars)
          + ", weights="
          + Arrays.toString(weights)
          + ", b="
          + b
          + ", eq="
          + eq
          + "]";
    }

    private static long gcd(long a, long b) {
      long x = Math.abs(a);
      long y = Math.abs(b);
      while (y != 0) {
        long t = x % y;
        x = y;
        y = t;
      }
      return x;
    }
  }
}
