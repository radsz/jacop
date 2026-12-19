/*
 * RevisedDualSimplexTest.java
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
 * along with this program.  If not, see http://www.gnu.org/licenses/.
 */

package org.jacop.jalp;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.offset;

import java.util.Arrays;
import java.util.Random;
import org.junit.jupiter.api.Test;

/**
 * Tests {@link RevisedDualSimplex} on random LPs with finite, one-sided and free columns and rows,
 * scaled and not. Every answer is checked by its own certificate: an optimum by primal and dual
 * feasibility and complementary slackness of the values and duals returned, an infeasibility by its
 * Farkas row, and unboundedness by an objective that keeps improving as a box around the problem
 * grows. Warm-started solves after bound changes must agree with fresh ones.
 */
class RevisedDualSimplexTest {

  private static final double INF = Double.POSITIVE_INFINITY;

  // a random LP, by rows
  private static final class Lp {
    int[][] cols;
    double[][] vals;
    double[] rowLo;
    double[] rowHi;
    double[] cost;
    double[] lo;
    double[] hi;

    Lp(Random rnd, int m, int n, double density, int scaleSpread) {
      cols = new int[m][];
      vals = new double[m][];
      rowLo = new double[m];
      rowHi = new double[m];
      // rows and columns of very different magnitudes, which scaling should even out
      double[] rs = new double[m];
      double[] cs = new double[n];
      for (int i = 0; i < m; i++) {
        rs[i] = Math.pow(10, rnd.nextInt(2 * scaleSpread + 1) - (double) scaleSpread);
      }
      for (int j = 0; j < n; j++) {
        cs[j] = Math.pow(10, rnd.nextInt(2 * scaleSpread + 1) - (double) scaleSpread);
      }
      for (int i = 0; i < m; i++) {
        int[] c = new int[n];
        double[] v = new double[n];
        int k = 0;
        for (int j = 0; j < n; j++) {
          if (rnd.nextDouble() < density) {
            int a = rnd.nextInt(11) - 5;
            if (a != 0) {
              c[k] = j;
              v[k++] = a * rs[i] * cs[j];
            }
          }
        }
        cols[i] = java.util.Arrays.copyOf(c, k);
        vals[i] = java.util.Arrays.copyOf(v, k);
        int kind = rnd.nextInt(4);
        double b = (rnd.nextInt(21) - 10) * rs[i];
        rowLo[i] = kind == 0 ? -INF : b;
        rowHi[i] = kind == 1 ? INF : kind == 2 ? b : b + rnd.nextInt(4) * rs[i];
      }
      cost = new double[n];
      lo = new double[n];
      hi = new double[n];
      for (int j = 0; j < n; j++) {
        cost[j] = (rnd.nextInt(7) - 3) / cs[j];
        int kind = rnd.nextInt(5);
        double l = (rnd.nextInt(7) - 3) / cs[j];
        lo[j] = kind == 3 || kind == 4 ? -INF : l;
        hi[j] = kind == 2 || kind == 4 ? INF : (kind == 3 ? l : l + rnd.nextInt(5) / cs[j]);
      }
    }

    RevisedDualSimplex simplex(boolean scale) {
      RevisedDualSimplex lp = new RevisedDualSimplex(cols, vals, rowLo, rowHi, cost, scale);
      lp.setExact(true);
      bounds(lp);
      return lp;
    }

    void bounds(RevisedDualSimplex lp) {
      for (int j = 0; j < lo.length; j++) {
        lp.setBounds(j, lo[j], hi[j]);
      }
    }

    double activity(int i, double[] x) {
      double s = 0;
      for (int e = 0; e < cols[i].length; e++) {
        s += vals[i][e] * x[cols[i][e]];
      }
      return s;
    }

    @Override
    public String toString() {
      StringBuilder b = new StringBuilder();
      for (int i = 0; i < cols.length; i++) {
        b.append("\nrow ")
            .append(java.util.Arrays.toString(cols[i]))
            .append(java.util.Arrays.toString(vals[i]));
        b.append(" in [").append(rowLo[i]).append(", ").append(rowHi[i]).append("]");
      }
      for (int j = 0; j < cost.length; j++) {
        b.append("\ncol ")
            .append(j)
            .append(" cost ")
            .append(cost[j])
            .append(" in [")
            .append(lo[j])
            .append(", ")
            .append(hi[j])
            .append("]");
      }
      return b.toString();
    }

    double norm(int i) {
      double s = 1;
      for (double v : vals[i]) {
        s = Math.max(s, Math.abs(v));
      }
      return s;
    }
  }

  private static boolean within(double v, double lo, double hi, double tol) {
    return v >= lo - tol * Math.max(1, Math.abs(lo)) && v <= hi + tol * Math.max(1, Math.abs(hi));
  }

  // primal and dual feasibility and complementary slackness of the answer
  private static void checkOptimal(Lp p, RevisedDualSimplex lp, String what) {
    int m = p.rowLo.length;
    int n = p.cost.length;
    double[] x = new double[n];
    double z = 0;
    for (int j = 0; j < n; j++) {
      x[j] = lp.value(j);
      assertThat(within(x[j], p.lo[j], p.hi[j], 1e-6)).as("%s column %d bounds", what, j).isTrue();
      z += p.cost[j] * x[j];
    }
    assertThat(lp.objective())
        .as(what + " objective")
        .isCloseTo(z, org.assertj.core.data.Offset.offset(1e-6 * (1 + Math.abs(z))));
    double[] y = lp.duals();
    double[] d = p.cost.clone();
    for (int i = 0; i < m; i++) {
      double s = p.activity(i, x);
      double tol = 1e-6 * p.norm(i) * (1 + maxAbs(x));
      assertThat(s >= p.rowLo[i] - tol && s <= p.rowHi[i] + tol)
          .as("%s row %d: %s", what, i, s)
          .isTrue();
      assertThat(Math.abs(s - lp.value(n + i))).as("%s slack %d", what, i).isLessThanOrEqualTo(tol);
      for (int e = 0; e < p.cols[i].length; e++) {
        d[p.cols[i][e]] -= y[i] * p.vals[i][e];
      }
      // the slack of the row: column -e_i with no cost, reduced cost y_i
      checkReduced(
          y[i], s, p.rowLo[i], p.rowHi[i], tol, 1e-7 * (1 + Math.abs(y[i])), what + " row " + i);
    }
    for (int j = 0; j < n; j++) {
      double tol = 1e-6 * Math.max(1, Math.abs(x[j]));
      double dualTol = 1e-7 * (1 + Math.abs(p.cost[j]) + dualScale(p, y, j));
      checkReduced(d[j], x[j], p.lo[j], p.hi[j], tol, dualTol, what + " column " + j);
    }
  }

  private static double dualScale(Lp p, double[] y, int j) {
    double s = 0;
    for (int i = 0; i < p.cols.length; i++) {
      for (int e = 0; e < p.cols[i].length; e++) {
        if (p.cols[i][e] == j) {
          s += Math.abs(y[i] * p.vals[i][e]);
        }
      }
    }
    return s;
  }

  private static double maxAbs(double[] x) {
    double s = 0;
    for (double v : x) {
      s = Math.max(s, Math.abs(v));
    }
    return s;
  }

  // a column strictly above its lower bound may not have a positive reduced cost, one strictly
  // below its upper bound not a negative one
  private static void checkReduced(
      double d, double v, double lo, double hi, double tol, double dualTol, String what) {
    if (v > lo + tol) {
      assertThat(d).as(what + " above its lower bound").isLessThanOrEqualTo(dualTol);
    }
    if (v < hi - tol) {
      assertThat(d).as(what + " below its upper bound").isGreaterThanOrEqualTo(-dualTol);
    }
  }

  // the Farkas row y: y (A x - s) = 0 for every solution, but over the bounds it cannot be 0
  private static void checkFarkas(Lp p, double[] y, String what) {
    int n = p.cost.length;
    double[] coef = new double[n];
    double min = 0;
    double max = 0;
    double size = 0;
    for (int i = 0; i < y.length; i++) {
      for (int e = 0; e < p.cols[i].length; e++) {
        coef[p.cols[i][e]] += y[i] * p.vals[i][e];
      }
      size += Math.abs(y[i]) * p.norm(i);
    }
    for (int i = 0; i < y.length; i++) {
      // - y_i s_i with s_i in the bounds of the row; the slacks of the other basic rows have
      // multipliers of round-off size
      double a = -y[i];
      if (Math.abs(a) > 1e-9 * (1 + size)) {
        min += a > 0 ? a * p.rowLo[i] : a * p.rowHi[i];
        max += a > 0 ? a * p.rowHi[i] : a * p.rowLo[i];
      }
    }
    for (int j = 0; j < n; j++) {
      double a = coef[j];
      if (Math.abs(a) > 1e-9 * (1 + size)) {
        min += a > 0 ? a * p.lo[j] : a * p.hi[j];
        max += a > 0 ? a * p.hi[j] : a * p.lo[j];
      }
    }
    double tol = 1e-7 * (1 + size);
    assertThat(min > tol || max < -tol).as("%s Farkas row: [%s, %s]", what, min, max).isTrue();
  }

  // the problem in a box of the given size: finite bounds, so it is never unbounded
  private static double boxed(Lp p, double box, boolean scale) {
    Lp q = copy(p);
    for (int j = 0; j < q.lo.length; j++) {
      q.lo[j] = Math.max(q.lo[j], -box);
      q.hi[j] = Math.min(q.hi[j], box);
    }
    RevisedDualSimplex lp = q.simplex(scale);
    int status = lp.solve(1_000_000);
    assertThat(status).isIn(RevisedDualSimplex.OPTIMAL, RevisedDualSimplex.INFEASIBLE);
    if (status == RevisedDualSimplex.OPTIMAL) {
      checkOptimal(q, lp, "boxed");
      return lp.objective();
    }
    return Double.NaN;
  }

  private static Lp copy(Lp p) {
    Lp q = new Lp(new Random(0), 0, 0, 0, 0);
    q.cols = p.cols;
    q.vals = p.vals;
    q.rowLo = p.rowLo;
    q.rowHi = p.rowHi;
    q.cost = p.cost;
    q.lo = p.lo.clone();
    q.hi = p.hi.clone();
    return q;
  }

  // without scaling the tolerances apply to rows with entries from 1e-4 to 1e4, which can move the
  // optimum by more
  private static double objectiveTolerance(boolean scale) {
    return scale ? 1e-6 : 1e-3;
  }

  // solves and checks one answer; returns the status
  private static int solveAndCheck(Lp p, RevisedDualSimplex lp, boolean scale, String what) {
    return solveAndCheck(p, lp, scale, false, what);
  }

  private static int solveAndCheck(
      Lp p, RevisedDualSimplex lp, boolean scale, boolean primal, String what) {
    try {
      return solveAndCheckOnce(p, lp, scale, primal, what);
    } catch (AssertionError e) {
      throw new AssertionError(e.getMessage() + "\nscaled " + scale + p, e);
    }
  }

  private static int solveAndCheckOnce(
      Lp p, RevisedDualSimplex lp, boolean scale, boolean primal, String what) {
    int status = primal ? lp.solvePrimal(1_000_000) : lp.solve(1_000_000);
    switch (status) {
      case RevisedDualSimplex.OPTIMAL -> {
        checkOptimal(p, lp, what);
        double size = 0;
        for (int j = 0; j < p.cost.length; j++) {
          size = Math.max(size, Math.abs(lp.value(j)));
        }
        double b = boxed(p, Math.max(1e5, 100 * size), scale);
        assertThat(b)
            .as(what + " boxed optimum")
            .isCloseTo(
                lp.objective(),
                org.assertj.core.data.Offset.offset(objectiveTolerance(scale) * (1 + Math.abs(b))));
      }
      case RevisedDualSimplex.INFEASIBLE -> checkFarkas(p, lp.farkas(), what);
      case RevisedDualSimplex.UNBOUNDED -> {
        double small = boxed(p, 1e3, scale);
        double large = boxed(p, 1e5, scale);
        assertThat(large)
            .as(what + " unbounded: the objective improves with the box")
            .isLessThan(small - 1e-3);
      }
      default -> throw new AssertionError(what + " stopped at the limit");
    }
    return status;
  }

  @Test
  void noCombinationOfTheRowsProvesAFeasibleProblemInfeasible() {
    // any multiplier of the rows is a Farkas candidate, so none may prove a feasible problem
    // infeasible: the proof left out the basic columns of the other rows, which are zero only for
    // an exact row of the basis inverse (cont4: a nearly singular basis gave a rho of 1e32 whose
    // basic entries reached 1.2e32, and its feasible presolved LP was called infeasible)
    int[][] cols = {{0, 1, 2}, {0, 3}, {1, 2, 3}};
    double[][] vals = {{1, 1, 1}, {1, -1}, {2, 1, 1}};
    double[] rowLo = {1, 0, 1};
    double[] rowHi = {2, 0, 3};
    double[] cost = {1, 2, -1, 1};
    RevisedDualSimplex lp = new RevisedDualSimplex(cols, vals, rowLo, rowHi, cost, false);
    lp.setPresolve(false);
    for (int j = 0; j < 4; j++) {
      lp.setBounds(j, 0, 2);
    }
    assertThat(lp.solve(Integer.MAX_VALUE)).isEqualTo(RevisedDualSimplex.OPTIMAL);
    Random rnd = new Random(41);
    double[] y = new double[3];
    for (int trial = 0; trial < 2000; trial++) {
      for (int i = 0; i < 3; i++) {
        y[i] = rnd.nextInt(3) == 0 ? 0 : rnd.nextDouble() * 2 - 1;
      }
      for (int r = 0; r < 3; r++) {
        assertThat(lp.proofHolds(r, y)).as("rho %s row %d", Arrays.toString(y), r).isFalse();
      }
    }
  }

  @Test
  void linearScoreIsChosenForFlowShapedLpsAndKeepsTheOptimum() {
    // min-cost flows on random graphs: every arc column holds 1 and -1 in the conservation rows
    // of its ends, a few arcs one more entry in a shared capacity row; the leaving row by
    // gap^1.2 / weight must reach the optimum of gap^2 / weight
    Random rnd = new Random(5);
    for (int run = 0; run < 40; run++) {
      // the first run is large enough for the automatic choice
      int nodes = run == 0 ? RevisedDualSimplex.LINEAR_SCORE_COLUMNS / 2 : 20 + rnd.nextInt(30);
      int arcs = nodes * (2 + rnd.nextInt(2));
      int caps = 1 + rnd.nextInt(3);
      int[][] cols = new int[nodes + caps][];
      double[][] vals = new double[nodes + caps][];
      int[] from = new int[arcs];
      int[] to = new int[arcs];
      int[] cap = new int[arcs];
      int[] count = new int[nodes + caps];
      for (int a = 0; a < arcs; a++) {
        from[a] = a < nodes ? a : rnd.nextInt(nodes);
        to[a] = a < nodes ? (a + 1) % nodes : (from[a] + 1 + rnd.nextInt(nodes - 1)) % nodes;
        cap[a] = rnd.nextInt(20) == 0 ? nodes + rnd.nextInt(caps) : -1;
        count[from[a]]++;
        count[to[a]]++;
        if (cap[a] >= 0) {
          count[cap[a]]++;
        }
      }
      for (int i = 0; i < nodes + caps; i++) {
        cols[i] = new int[count[i]];
        vals[i] = new double[count[i]];
        count[i] = 0;
      }
      for (int a = 0; a < arcs; a++) {
        cols[from[a]][count[from[a]]] = a;
        vals[from[a]][count[from[a]]++] = 1;
        cols[to[a]][count[to[a]]] = a;
        vals[to[a]][count[to[a]]++] = -1;
        if (cap[a] >= 0) {
          cols[cap[a]][count[cap[a]]] = a;
          vals[cap[a]][count[cap[a]]++] = 1;
        }
      }
      double[] rowLo = new double[nodes + caps];
      double[] rowHi = new double[nodes + caps];
      for (int i = 0; i < nodes; i++) {
        double supply = i == 0 ? 10 : i == nodes / 2 ? -10 : rnd.nextInt(3) - 1;
        rowLo[i] = supply;
        rowHi[i] = supply;
      }
      rowLo[0] -= sumOf(rowLo, nodes);
      rowHi[0] = rowLo[0];
      for (int i = nodes; i < nodes + caps; i++) {
        rowLo[i] = Double.NEGATIVE_INFINITY;
        rowHi[i] = 5 + rnd.nextInt(10);
      }
      double[] cost = new double[arcs];
      for (int a = 0; a < arcs; a++) {
        cost[a] = 1 + rnd.nextInt(20);
      }
      RevisedDualSimplex chosen = new RevisedDualSimplex(cols, vals, rowLo, rowHi, cost, true);
      RevisedDualSimplex squared = new RevisedDualSimplex(cols, vals, rowLo, rowHi, cost, true);
      assertThat(chosen.linearScore()).as("run " + run).isEqualTo(run == 0);
      chosen.setLinearScore(true);
      squared.setLinearScore(false);
      for (int a = 0; a < arcs; a++) {
        chosen.setBounds(a, 0, 30);
        squared.setBounds(a, 0, 30);
      }
      int status = squared.solve(100_000);
      assertThat(chosen.solve(100_000)).as("run " + run).isEqualTo(status);
      if (status == RevisedDualSimplex.OPTIMAL) {
        assertThat(chosen.objective())
            .as("run " + run)
            .isCloseTo(squared.objective(), offset(1e-6 * (1 + Math.abs(squared.objective()))));
      }
    }
  }

  @Test
  void linearScoreIsNotChosenForDenserColumns() {
    // three entries in every column: not the shape of a flow
    int[][] cols = {{0, 1, 2}, {0, 1, 2}, {0, 1, 2}};
    double[][] vals = {{1, 2, 3}, {2, 1, 1}, {1, 1, 4}};
    double[] lo = {1, 1, 1};
    double[] hi = {5, 5, 5};
    RevisedDualSimplex lp =
        new RevisedDualSimplex(cols, vals, lo, hi, new double[] {1, 1, 1}, true);
    assertThat(lp.linearScore()).isFalse();
  }

  private static double sumOf(double[] a, int len) {
    double s = 0;
    for (int i = 0; i < len; i++) {
      s += a[i];
    }
    return s;
  }

  @Test
  void twoEqualRowsWithFreeColumnsAreNotLeftAtTheLimit() {
    // rows 5 and 8 are the same row, a range and an equation, over the free columns 9 and 12; at
    // artificial bounds of 1e12 the basic slack of row 8 is off by 2e-5, and the combination of
    // the two rows is 0 over every column, so no pivot can move it: the solve used to stop at its
    // limit instead of finding the problem unbounded
    assertThat(twoEqualRows(true).solve(100_000)).isEqualTo(RevisedDualSimplex.UNBOUNDED);
  }

  @Test
  void rowsLeftOutAreCheckedOnFreshFactorsWithoutFactorizingAgain() {
    // the left-out row of twoEqualRows is checked at the end of the solve on factors with no
    // update: computing the duals and basic values again on them gives what a new factorization
    // would, pivot for pivot (unit-commitment L10 with -f spent 16 % of its run refactorizing
    // there)
    RevisedDualSimplex again = twoEqualRows(false);
    RevisedDualSimplex reused = twoEqualRows(true);
    assertThat(reused.solve(100_000)).isEqualTo(again.solve(100_000));
    assertThat(reused.refreshedFromFactors()).isPositive();
    assertThat(again.refreshedFromFactors()).isZero();
    assertThat(reused.pivots()).isEqualTo(again.pivots());
    assertThat(reused.factorizations())
        .isEqualTo(again.factorizations() - reused.refreshedFromFactors());
  }

  private static RevisedDualSimplex twoEqualRows(boolean reuseFreshFactors) {
    double inf = Double.POSITIVE_INFINITY;
    int[][] cols = {{1}, {1, 7, 8, 12}, {10}, {}, {8, 10}, {9, 12}, {1, 8}, {0}, {9, 12}};
    double[][] vals = {
      {-10000},
      {-1, -4e-4, 0.03, 0.4},
      {0.01},
      {},
      {-3, -3},
      {-5, -0.1},
      {-5, 0.01},
      {0.2},
      {-5, -0.1}
    };
    double[] rowLo = {-inf, -0.07, -inf, -inf, 8, 0.06, -0.08, -80, 0.06};
    double[] rowHi = {500, -0.07, 0.09, 1200, 8, 0.09, inf, -80, 0.06};
    double[] cost = {-100, 0.03, -30, -1, -0.1, -2, -0.2, 200, 3, -0.02, 3, -0.1, 0.3};
    double[] lo = {-inf, -inf, -inf, -inf, 0.2, 0, -inf, -inf, 3, -inf, -inf, -inf, -inf};
    double[] hi = {200, 0, 20, inf, inf, 2, 0.3, -200, inf, inf, -1, inf, inf};
    RevisedDualSimplex lp = new RevisedDualSimplex(cols, vals, rowLo, rowHi, cost, true);
    lp.setExact(true);
    lp.setPresolve(false);
    for (int j = 0; j < lo.length; j++) {
      lp.setBounds(j, lo[j], hi[j]);
    }
    lp.setReuseFreshFactors(reuseFreshFactors);
    return lp;
  }

  @Test
  void parallelRowsMergedIntoAnEquationKeepTheReducedOptimum() {
    // rows 1 and 4 are rows 0 and 3 negated, all <= : merged, rows 0 and 3 are equations, whose
    // slacks the reduced solve leaves at their lower bound (from rows 1 and 4) with negative
    // duals, so held at their upper bound. The flag alone put the slacks of rows 1 and 4 at their
    // bounds, and the whole problem started away from the reduced optimum (on
    // neos-3555904-turama, 61809 rows outside their bounds and 120 s instead of 5 s)
    double inf = Double.POSITIVE_INFINITY;
    RevisedDualSimplex lp =
        new RevisedDualSimplex(
            new int[][] {{1, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}, {0, 3}, {0, 3}, {0, 1, 3}},
            new double[][] {{-1, -1, 4}, {1, 1, -4}, {-3, 4, 2, -3}, {3, 3}, {-3, -3}, {-3, 3, -1}},
            new double[] {-inf, -inf, -inf, -inf, -inf, -inf},
            new double[] {3, -3, 2, 6, -6, 0},
            new double[] {-5, 1, -2, 0},
            true);
    lp.setExact(true);
    double[] hi = {2, 6, 2, 7};
    for (int j = 0; j < hi.length; j++) {
      lp.setBounds(j, 0, hi[j]);
    }
    assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
    assertThat(lp.presolveReductions()[Presolve.PARALLEL_ROW]).isEqualTo(2);
    assertThat(lp.objective()).isCloseTo(-7.75, org.assertj.core.data.Offset.offset(1e-9));
    assertThat(lp.pivots()).isEqualTo(lp.reducedPivots());
  }

  /**
   * A row of n column singletons that differ in cost alone took n^2 steps at presolve: the
   * implied-free test of each singleton read the whole row (40,000 terms of a FlatZinc sum, 9 s),
   * and the search for parallel columns tried every earlier column of the same pattern (50,000
   * columns, 16 s).
   */
  @Test
  void columnSingletonsOfALongRowArePresolvedInLinearTime() {
    int n = 100_000;
    int[] idx = new int[n];
    double[] val = new double[n];
    double[] cost = new double[n];
    for (int j = 0; j < n; j++) {
      idx[j] = j;
      val[j] = 1;
      cost[j] = 1 + (double) j / n;
    }
    RevisedDualSimplex lp =
        new RevisedDualSimplex(
            new int[][] {idx},
            new double[][] {val},
            new double[] {3},
            new double[] {Double.POSITIVE_INFINITY},
            cost,
            true);
    for (int j = 0; j < n; j++) {
      lp.setBounds(j, 0, 1);
    }
    int status =
        org.junit.jupiter.api.Assertions.assertTimeoutPreemptively(
            java.time.Duration.ofSeconds(10), () -> lp.solve(1_000_000));
    assertThat(status).isEqualTo(RevisedDualSimplex.OPTIMAL);
    // the three cheapest columns at 1
    double best = 3 + 3.0 / n;
    assertThat(lp.objective()).isCloseTo(best, offset(1e-6));
  }

  @Test
  void forcingRowFixesItsColumnsAndPostsolvesAnOptimalBasis() {
    // x + y <= 0 over x, y in [0, 5] holds only at x = y = 0; then x + 2y + z >= 2 makes z >= 2.
    // min -3x - y + z = 2. The postsolve gives row 0 the dual -4 with x basic in place of its
    // slack, so the whole problem needs no pivot after the reduced one
    double inf = Double.POSITIVE_INFINITY;
    RevisedDualSimplex lp =
        new RevisedDualSimplex(
            new int[][] {{0, 1}, {0, 1, 2}},
            new double[][] {{1, 1}, {1, 2, 1}},
            new double[] {-inf, 2},
            new double[] {0, inf},
            new double[] {-3, -1, 1},
            true);
    lp.setExact(true);
    for (int j = 0; j < 3; j++) {
      lp.setBounds(j, 0, 5);
    }
    assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
    assertThat(lp.presolveReductions()[Presolve.FORCING_ROW]).isEqualTo(1);
    assertThat(lp.objective()).isCloseTo(2, org.assertj.core.data.Offset.offset(1e-9));
    assertThat(lp.pivots()).isEqualTo(lp.reducedPivots());
  }

  @Test
  void impliedFreeColumnOfAnEquationIsAggregated() {
    // x + y + z = 4 with y, z in [0, 1] implies x in [2, 4], inside its bounds [0, 10]; x is in
    // two more rows (x + w >= 3, x - y <= 3.5), so it is substituted out with its equation.
    // min x + w = 3 (x in [2, 3], w = 3 - x)
    double inf = Double.POSITIVE_INFINITY;
    int[][] cols = {{0, 1, 2}, {0, 3}, {0, 1}};
    double[][] vals = {{1, 1, 1}, {1, 1}, {1, -1}};
    double[] lo = {4, 3, -inf};
    double[] hi = {4, inf, 3.5};
    double[] cost = {1, 0, 0, 1};
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp = new RevisedDualSimplex(cols, vals, lo, hi, cost, true);
      lp.setExact(true);
      lp.setPresolve(presolve);
      lp.setBounds(0, 0, 10);
      lp.setBounds(1, 0, 1);
      lp.setBounds(2, 0, 1);
      lp.setBounds(3, 0, 10);
      assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).isCloseTo(3, org.assertj.core.data.Offset.offset(1e-9));
      if (presolve) {
        assertThat(lp.presolveReductions()[Presolve.AGGREGATED_COLUMN]).isEqualTo(1);
      }
    }
  }

  @Test
  void columnWhoseBoundsOtherRowsImplyIsAggregated() {
    // x + y + z = 4 with y, z in [0, 5] implies only x in [-6, 4], so the equation alone does not
    // make x free; x - w >= 0 with w >= 0 implies x >= 0, its lower bound, so x is implied free
    // and substituted out with its equation. min -x - 2w with x + w <= 6: x = w = 3, -9
    double inf = Double.POSITIVE_INFINITY;
    int[][] cols = {{0, 1, 2}, {0, 3}, {0, 3}};
    double[][] vals = {{1, 1, 1}, {1, -1}, {1, 1}};
    double[] lo = {4, 0, -inf};
    double[] hi = {4, inf, 6};
    double[] cost = {-1, 0, 0, -2};
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp = new RevisedDualSimplex(cols, vals, lo, hi, cost, true);
      lp.setExact(true);
      lp.setPresolve(presolve);
      // the dual bounds would fix a column first
      lp.presolveDualBounds = false;
      lp.setBounds(0, 0, 10);
      lp.setBounds(1, 0, 5);
      lp.setBounds(2, 0, 5);
      lp.setBounds(3, 0, 10);
      assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).isCloseTo(-9, org.assertj.core.data.Offset.offset(1e-9));
      if (presolve) {
        assertThat(lp.presolveReductions()[Presolve.AGGREGATED_COLUMN]).isEqualTo(1);
      }
    }
  }

  @Test
  void presolvePassesThatFindNothingChargeNoWork() {
    // x + y = 1 with x, y in [0, 5]: no row with one side to stuff, and the bounds the row implies
    // (x, y <= 1) remove no other row. The work of the LP paces its calls in the search, so the two
    // passes leave it as it was (nightly 26 Nov: accap instance5 and evm-super-compilation changed
    // search from a scan that found nothing)
    Presolve p =
        new Presolve(
            2,
            new int[][] {{0, 1}},
            new double[][] {{1, 1}},
            new int[][] {{0}, {0}},
            new double[][] {{1}, {1}},
            new int[] {1, 1},
            new double[] {1, 2},
            new double[] {1, 2},
            new double[] {0, 0, 1},
            new double[] {5, 5, 1});
    long before = p.ops();
    assertThat(p.stuffing()).isZero();
    assertThat(p.impliedRows()).isZero();
    assertThat(p.ops()).isEqualTo(before);
    // x + y >= 1 with x, y in [0, 5]: the duals are y >= 0 and nothing bounds them above, so no
    // column is dominated
    double inf = Double.POSITIVE_INFINITY;
    Presolve q =
        new Presolve(
            2,
            new int[][] {{0, 1}},
            new double[][] {{1, 1}},
            new int[][] {{0}, {0}},
            new double[][] {{1}, {1}},
            new int[] {1, 1},
            new double[] {1, 2},
            new double[] {1, 2},
            new double[] {0, 0, 1},
            new double[] {5, 5, inf});
    before = q.ops();
    assertThat(q.dualDominatedColumns()).isZero();
    assertThat(q.ops()).isEqualTo(before);
  }

  @Test
  void rowKeptByTheBoundsOtherRowsImplyIsRemoved() {
    // x + y + v = 10 and z + w + u = 5 with every column >= 0 imply x <= 10 and z <= 5, so
    // x + z <= 30 holds over those bounds alone and goes; no column bound changes. min -x - z: -15
    double inf = Double.POSITIVE_INFINITY;
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{0, 1, 2}, {3, 4, 5}, {0, 3}},
              new double[][] {{1, 1, 1}, {1, 1, 1}, {1, 1}},
              new double[] {10, 5, -inf},
              new double[] {10, 5, 30},
              new double[] {-1, 0, 0, -1, 0, 0},
              true);
      lp.setExact(true);
      lp.setPresolve(presolve);
      // the dual bounds would fix a column first
      lp.presolveDualBounds = false;
      for (int j = 0; j < 6; j++) {
        lp.setBounds(j, 0, inf);
      }
      assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).isCloseTo(-15, org.assertj.core.data.Offset.offset(1e-9));
      if (presolve) {
        assertThat(lp.presolveReductions()[Presolve.IMPLIED_ROW]).isEqualTo(1);
      }
    }
  }

  @Test
  void singletonColumnsOfACoveringRowAreStuffed() {
    // 56x + 55y + 54z >= 27 with x, y, z in [0, 1] and costs 10, 49, 33: x covers the row alone
    // at the lowest cost per unit (Gamrath et al. 2015, singleton column stuffing), so y and z,
    // the dearest first, are fixed at 0. min 10 * 27 / 56
    double inf = Double.POSITIVE_INFINITY;
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{0, 1, 2}},
              new double[][] {{56, 55, 54}},
              new double[] {27},
              new double[] {inf},
              new double[] {10, 49, 33},
              true);
      lp.setExact(true);
      lp.setPresolve(presolve);
      for (int j = 0; j < 3; j++) {
        lp.setBounds(j, 0, 1);
      }
      assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective())
          .isCloseTo(10.0 * 27 / 56, org.assertj.core.data.Offset.offset(1e-9));
      if (presolve) {
        assertThat(lp.presolveReductions()[Presolve.STUFFED_COLUMN]).isEqualTo(2);
      }
    }
  }

  @Test
  void dominatedColumnIsFixedByTheDualBoundOfAColumnSingleton() {
    // x + s + t = 4 and x - v <= 2, s >= 0 without upper bound and cost 1 bounds the dual of row 0
    // by 1, so the reduced cost of x (cost 3) is at least 2: x = 0 in every optimum. min 4
    double inf = Double.POSITIVE_INFINITY;
    RevisedDualSimplex lp =
        new RevisedDualSimplex(
            new int[][] {{0, 1, 2}, {0, 3}},
            new double[][] {{1, 1, 1}, {1, -1}},
            new double[] {4, -inf},
            new double[] {4, 2},
            new double[] {3, 1, 1, 0},
            true);
    lp.setExact(true);
    lp.setBounds(0, 0, 10);
    lp.setBounds(1, 0, inf);
    lp.setBounds(2, 0, 10);
    lp.setBounds(3, 0, 10);
    assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
    assertThat(lp.presolveReductions()[Presolve.DOMINATED_COLUMN]).isEqualTo(1);
    assertThat(lp.objective()).isCloseTo(4, org.assertj.core.data.Offset.offset(1e-9));
  }

  @Test
  void dualBoundsPropagateOverColumnsWithMoreEntries() {
    // s + 2x >= 1 and s + x + t >= 2, all >= 0, x <= 1, costs s 1, x 4, t 1: s without an upper
    // bound gives y0 + y1 <= 1 and so y0 <= 1 (y1 >= 0), t gives y1 <= 1, so the reduced cost of x
    // is at least 4 - 2 - 1 > 0 and x = 0 in every optimum; the column singleton t alone (the
    // rule before) leaves y0 unbounded. min 2 (s = 2)
    double inf = Double.POSITIVE_INFINITY;
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{0, 1}, {0, 1, 2}},
              new double[][] {{1, 2}, {1, 1, 1}},
              new double[] {1, 2},
              new double[] {inf, inf},
              new double[] {1, 4, 1},
              true);
      lp.setExact(true);
      lp.setPresolve(presolve);
      lp.setBounds(0, 0, inf);
      lp.setBounds(1, 0, 1);
      lp.setBounds(2, 0, inf);
      assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).isCloseTo(2, org.assertj.core.data.Offset.offset(1e-9));
      if (presolve) {
        assertThat(lp.presolveReductions()[Presolve.DOMINATED_COLUMN]).isPositive();
      }
    }
  }

  @Test
  void columnSingletonsWithBoundsTheirRowsImplyBoundTheDuals() {
    // three set partitioning rows s + x + u = 1, t + x + v = 1, w + u + v = 1 over [0, 1]: each
    // row implies the upper bound of its column singleton (s, t, w, cost 1), so y_i <= 1, and x
    // (cost 5, in two rows) is dominated; u and v (cost 1) are only weakly dominated by the
    // singletons and stay or go with the others. min 2
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{0, 3, 4}, {1, 3, 5}, {2, 4, 5}},
              new double[][] {{1, 1, 1}, {1, 1, 1}, {1, 1, 1}},
              new double[] {1, 1, 1},
              new double[] {1, 1, 1},
              new double[] {1, 1, 1, 5, 1, 1},
              true);
      lp.setExact(true);
      lp.setPresolve(presolve);
      for (int j = 0; j < 6; j++) {
        lp.setBounds(j, 0, 1);
      }
      assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).isCloseTo(2, org.assertj.core.data.Offset.offset(1e-9));
      if (presolve) {
        assertThat(lp.presolveReductions()[Presolve.DOMINATED_COLUMN]).isPositive();
      }
    }
  }

  @Test
  void equationTheOtherEquationsImplyIsRemoved() {
    // x + y + 2z = 3 and y + z + w = 2 give x + 2y + 3z + w = 5, the third equation; with 6 on its
    // right-hand side the equations have no solution. min x + y + z + w over [0, 4]
    for (double third : new double[] {5, 6}) {
      for (boolean presolve : new boolean[] {false, true}) {
        RevisedDualSimplex lp =
            new RevisedDualSimplex(
                new int[][] {{0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}},
                new double[][] {{1, 1, 2}, {1, 1, 1}, {1, 2, 3, 1}},
                new double[] {3, 2, third},
                new double[] {3, 2, third},
                new double[] {1, 1, 1, 1},
                true);
        lp.setExact(true);
        lp.setPresolve(presolve);
        lp.presolveDependent = true;
        for (int j = 0; j < 4; j++) {
          lp.setBounds(j, 0, 4);
        }
        int status = lp.solve(100);
        if (third == 6) {
          assertThat(status).isEqualTo(RevisedDualSimplex.INFEASIBLE);
          continue;
        }
        assertThat(status).isEqualTo(RevisedDualSimplex.OPTIMAL);
        // z = 1.5 and w = 0.5
        assertThat(lp.objective()).isCloseTo(2, org.assertj.core.data.Offset.offset(1e-9));
        if (presolve) {
          assertThat(lp.presolveReductions()[Presolve.DEPENDENT_ROW]).isEqualTo(1);
        }
      }
    }
  }

  @Test
  void parallelColumnThatADearerOneCanReplaceFixesIt() {
    // y = 2x in every row, x >= 0 without upper bound costs 1 and y in [0, 3] costs 3 > 2 * 1: x up
    // by 2t and y down by t keep the rows and save t, so y = 0 in every optimum. min x + 3y + z
    // with x + 2y + z >= 4 and 2x + 4y - z <= 6, z in [0, 1]: x = 3, z = 1, 4
    double inf = Double.POSITIVE_INFINITY;
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{0, 1, 2}, {0, 1, 2}},
              new double[][] {{1, 2, 1}, {2, 4, -1}},
              new double[] {4, -inf},
              new double[] {inf, 6},
              new double[] {1, 3, 1},
              true);
      lp.setExact(true);
      lp.setPresolve(presolve);
      lp.presolveDualBounds = false;
      lp.setBounds(0, 0, inf);
      lp.setBounds(1, 0, 3);
      lp.setBounds(2, 0, 1);
      assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).isCloseTo(4, org.assertj.core.data.Offset.offset(1e-9));
      if (presolve) {
        assertThat(lp.presolveReductions()[Presolve.DOMINATED_COLUMN]).isEqualTo(1);
      }
    }
  }

  @Test
  void weaklyDominatedColumnIsFixedAtItsBound() {
    // x + y <= 4 and x + 2y >= 1 with x, y >= 0, costs x 0, y 1, and z (cost 0, no upper bound)
    // in the first row only: its reduced cost -y0 is at least 0 over the dual bound the row gives
    // (y0 <= 0), not more, so z is weakly dominated and fixed at 0. min 0
    double inf = Double.POSITIVE_INFINITY;
    Presolve p =
        new Presolve(
            3,
            new int[][] {{0, 1, 2}, {0, 1}},
            new double[][] {{1, 1, 1}, {1, 2}},
            new int[][] {{0, 1}, {0, 1}, {0}},
            new double[][] {{1, 1}, {1, 2}, {1}},
            new int[] {2, 2, 1},
            new double[] {0, 1, 0},
            new double[] {0, 1, 0},
            new double[] {0, 0, 0, -inf, 1},
            new double[] {inf, inf, inf, 4, inf});
    assertThat(p.dualDominatedColumns()).isPositive();
  }

  @Test
  void infeasibilityThePresolveSeesIsProvedByBoundsWithoutPivots() {
    // z >= 1 (a singleton row), x - z = 2 (a doubleton equation), x + y <= 1: x >= 3 cannot hold
    Lp p = new Lp(new Random(0), 0, 0, 0, 0);
    p.cols = new int[][] {{2}, {0, 2}, {0, 1}};
    p.vals = new double[][] {{1}, {1, -1}, {1, 1}};
    p.rowLo = new double[] {1, 2, -INF};
    p.rowHi = new double[] {INF, 2, 1};
    p.cost = new double[] {1, -1, 2};
    p.lo = new double[] {0, 0, 0};
    p.hi = new double[] {10, 10, 10};
    for (boolean scale : new boolean[] {false, true}) {
      RevisedDualSimplex lp = p.simplex(scale);
      assertThat(lp.solve(1_000_000)).isEqualTo(RevisedDualSimplex.INFEASIBLE);
      assertThat(lp.provedByBounds()).isTrue();
      assertThat(lp.pivots()).isZero();
      checkFarkas(p, lp.farkas(), "scaled " + scale);
      // the bounds that made it infeasible go: the next solve finds the optimum
      p.rowHi[2] = 20;
      lp.setBounds(3 + 2, -INF, 20);
      assertThat(solveAndCheck(p, lp, scale, "relaxed")).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.provedByBounds()).isFalse();
      p.rowHi[2] = 1;
    }
  }

  @Test
  void givenDualsHaveNoPerturbation() {
    // min z with z - x - y >= 0, x + y >= 3, x - y <= 1, all in [0, 10]: duals 1, 1, 0
    double inf = Double.POSITIVE_INFINITY;
    RevisedDualSimplex lp =
        new RevisedDualSimplex(
            new int[][] {{0, 1, 2}, {1, 2}, {1, 2}},
            new double[][] {{1, -1, -1}, {1, 1}, {1, -1}},
            new double[] {0, 3, -inf},
            new double[] {inf, inf, 1},
            new double[] {1, 0, 0},
            true);
    for (int j = 0; j < 3; j++) {
      lp.setBounds(j, 0, 10);
    }
    assertThat(lp.solve(100)).isEqualTo(RevisedDualSimplex.OPTIMAL);
    // + 0.0 turns -0.0 into 0.0
    assertThat(java.util.Arrays.stream(lp.givenDuals()).map(v -> v + 0.0).toArray())
        .containsExactly(1, 1, 0);
    assertThat(lp.duals()[0]).isNotEqualTo(1.0);
  }

  @Test
  void randomLpsAreAnsweredWithCertificates() {
    Random rnd = new Random(3);
    int[] counts = new int[4];
    int runs = Integer.getInteger("jalp.test.runs", 3000);
    for (int run = 0; run < runs; run++) {
      boolean scale = rnd.nextBoolean();
      Lp p = new Lp(rnd, 1 + rnd.nextInt(8), 1 + rnd.nextInt(9), 0.6, rnd.nextInt(3));
      RevisedDualSimplex lp = p.simplex(scale);
      counts[solveAndCheck(p, lp, scale, "run " + run)]++;
    }
    String found = java.util.Arrays.toString(counts);
    assertThat(counts[RevisedDualSimplex.OPTIMAL]).as(found).isGreaterThan(runs / 10);
    assertThat(counts[RevisedDualSimplex.INFEASIBLE]).as(found).isGreaterThan(runs / 10);
    assertThat(counts[RevisedDualSimplex.UNBOUNDED]).as(found).isGreaterThan(runs / 20);
  }

  @Test
  void crashBasesAgreeWithTheSlackBasis() {
    Random rnd = new Random(11);
    int runs = Integer.getInteger("jalp.test.runs", 3000) / 3;
    int crashed = 0;
    for (int run = 0; run < runs; run++) {
      boolean scale = rnd.nextBoolean();
      int m = 1 + rnd.nextInt(12);
      int n = 1 + rnd.nextInt(14);
      Lp p = new Lp(rnd, m, n, 0.4, rnd.nextInt(3));
      RevisedDualSimplex slack = p.simplex(scale);
      slack.setPresolve(false);
      slack.setCrash(-1);
      int status = solveAndCheck(p, slack, scale, "run " + run + " slack basis");
      assertThat(slack.crashed()).isZero();
      for (int rows = 0; rows <= 2; rows++) {
        String what = "run " + run + " crash " + rows;
        RevisedDualSimplex lp = p.simplex(scale);
        lp.setPresolve(false);
        lp.setCrash(rows);
        assertThat(solveAndCheck(p, lp, scale, what)).as(what).isEqualTo(status);
        crashed += lp.crashed() > 0 ? 1 : 0;
        if (status == RevisedDualSimplex.OPTIMAL) {
          assertThat(lp.objective())
              .as(what)
              .isCloseTo(
                  slack.objective(),
                  org.assertj.core.data.Offset.offset(
                      objectiveTolerance(scale) * (1 + Math.abs(slack.objective()))));
        }
      }
    }
    assertThat(crashed).isGreaterThan(runs);
  }

  @Test
  void presolvedSolvesAgreeWithPlainOnes() {
    Random rnd = new Random(23);
    // the chunks of the chunked solves, apart so that they leave the problems as they were
    Random chunks = new Random(29);
    Random parallels = new Random(31);
    Random dependents = new Random(37);
    int[] reductions = new int[13];
    int runs = Integer.getInteger("jalp.test.runs", 3000) / 3;
    int reduced = 0;
    int optimal = 0;
    int byBounds = 0;
    for (int run = 0; run < runs; run++) {
      boolean scale = rnd.nextBoolean();
      int m = 1 + rnd.nextInt(14);
      int n = 1 + rnd.nextInt(16);
      // sparse rows, so that singleton and doubleton rows, free column singletons and empty
      // columns are common
      double density = 0.1 + 0.3 * rnd.nextDouble();
      int spread = rnd.nextInt(3);
      Lp p = new Lp(rnd, m, n, density, spread);
      if (rnd.nextBoolean()) {
        for (int j = 0; j < n; j++) {
          if (rnd.nextInt(6) == 0) {
            p.hi[j] = p.lo[j] == Double.NEGATIVE_INFINITY ? 0 : p.lo[j];
            p.lo[j] = p.hi[j];
          } else if (rnd.nextInt(4) == 0) {
            p.cost[j] = 0;
          }
        }
      }
      // parallel rows and columns, from their own generator so that the problems above stay. Not
      // with entries spread over 1e-4 to 1e4: a vertex where two such parallel rows meet is
      // degenerate and ill-conditioned, and the solves without presolve end off the optimum by
      // more than the tolerance of the comparison (7e-6 on an optimum of -0.02)
      boolean withParallels = spread < 2;
      if (withParallels && parallels.nextBoolean()) {
        for (int c = parallels.nextInt(3); c >= 0; c--) {
          addParallelRow(p, parallels);
        }
      }
      if (withParallels && parallels.nextBoolean()) {
        for (int c = parallels.nextInt(3); c >= 0; c--) {
          addParallelColumn(p, parallels);
        }
        n = p.cost.length;
      }
      if (withParallels && dependents.nextInt(3) == 0) {
        addDependentEquation(p, dependents);
      }
      if (rnd.nextInt(4) > 0) {
        feasibleAround(p);
      }
      RevisedDualSimplex plain = p.simplex(scale);
      plain.setPresolve(false);
      int status = solveAndCheck(p, plain, scale, "run " + run + " without presolve");
      assertThat(plain.presolvedRows()).isEqualTo(-1);
      String what = "run " + run + " presolved";
      RevisedDualSimplex lp = p.simplex(scale);
      lp.setPresolve(true);
      lp.presolveDependent = true;
      assertThat(solveAndCheck(p, lp, scale, what)).as(what).isEqualTo(status);
      // a solve in short chunks, as the root solve of LinearRelaxation makes, goes on with the
      // reduced problem; a query in between takes the basis postsolved from it
      RevisedDualSimplex chunked = p.simplex(scale);
      chunked.setPresolve(true);
      chunked.presolveDependent = true;
      for (int k = 0;
          k < 100_000 && chunked.solve(1 + chunks.nextInt(3)) == RevisedDualSimplex.LIMIT;
          k++) {
        if (chunks.nextInt(8) == 0) {
          chunked.objective();
        }
      }
      if (lp.presolveReductions() != null) {
        for (int k = 0; k < reductions.length; k++) {
          reductions[k] += lp.presolveReductions()[k];
        }
      }
      if (lp.provedByBounds()) {
        byBounds++;
      }
      String inChunks = what + " in chunks";
      assertThat(solveAndCheck(p, chunked, scale, inChunks)).as(inChunks).isEqualTo(status);
      if (status == RevisedDualSimplex.OPTIMAL) {
        optimal++;
        if (lp.presolvedRows() >= 0) {
          reduced++;
        }
        assertThat(lp.objective())
            .as(what)
            .isCloseTo(
                plain.objective(),
                org.assertj.core.data.Offset.offset(
                    objectiveTolerance(scale) * (1 + Math.abs(plain.objective()))));
        // warm starts after the presolved first solve hold their certificates too
        for (int j = 0; j < n; j++) {
          if (rnd.nextInt(3) == 0 && p.hi[j] != INF && p.lo[j] != p.hi[j]) {
            Lp q = copy(p);
            q.hi[j] = q.lo[j] == Double.NEGATIVE_INFINITY ? q.hi[j] - 1 : q.lo[j];
            q.bounds(lp);
            solveAndCheck(q, lp, scale, what + " then column " + j + " tightened");
            break;
          }
        }
      }
    }
    assertThat(reduced).isGreaterThan(optimal / 2);
    // some infeasibilities the presolve saw were proved by bound propagation, the rays checked
    assertThat(byBounds).isGreaterThan(runs / 100);
    // every kind of reduction was made, parallel rows and columns too
    assertThat(reductions).as(java.util.Arrays.toString(reductions)).doesNotContain(0);
  }

  // two rows with two or more entries made equations, and a combination of them with the
  // combination of their right-hand sides
  private static void addDependentEquation(Lp p, Random rnd) {
    int m = p.rowLo.length;
    if (m < 2) {
      return;
    }
    int i = rnd.nextInt(m);
    int k = rnd.nextInt(m - 1);
    if (k >= i) {
      k++;
    }
    if (p.cols[i].length < 2 || p.cols[k].length < 2) {
      return;
    }
    for (int r : new int[] {i, k}) {
      double b = 0;
      if (p.rowLo[r] > -INF) {
        b = p.rowLo[r];
      } else if (p.rowHi[r] < INF) {
        b = p.rowHi[r];
      }
      p.rowLo[r] = b;
      p.rowHi[r] = b;
    }
    double lambda = (rnd.nextBoolean() ? 1 : -1) * (1 + rnd.nextInt(3));
    double mu = (rnd.nextBoolean() ? 1 : -1) * (1 + rnd.nextInt(3));
    java.util.TreeMap<Integer, Double> row = new java.util.TreeMap<>();
    for (int e = 0; e < p.cols[i].length; e++) {
      row.merge(p.cols[i][e], lambda * p.vals[i][e], Double::sum);
    }
    for (int e = 0; e < p.cols[k].length; e++) {
      row.merge(p.cols[k][e], mu * p.vals[k][e], Double::sum);
    }
    row.values().removeIf(v -> v == 0);
    if (row.size() < 2) {
      return;
    }
    p.cols = java.util.Arrays.copyOf(p.cols, m + 1);
    p.vals = java.util.Arrays.copyOf(p.vals, m + 1);
    p.cols[m] = row.keySet().stream().mapToInt(Integer::intValue).toArray();
    p.vals[m] = row.values().stream().mapToDouble(Double::doubleValue).toArray();
    double b = lambda * p.rowLo[i] + mu * p.rowLo[k];
    p.rowLo = java.util.Arrays.copyOf(p.rowLo, m + 1);
    p.rowHi = java.util.Arrays.copyOf(p.rowHi, m + 1);
    p.rowLo[m] = b;
    p.rowHi[m] = b;
  }

  // a multiple of a row with two or more entries, with bounds that are a multiple of the row's
  // bounds, tighter, looser or an equation
  private static void addParallelRow(Lp p, Random rnd) {
    int m = p.rowLo.length;
    int i = rnd.nextInt(m);
    if (p.cols[i].length < 2) {
      return;
    }
    double lambda = (rnd.nextBoolean() ? 1 : -1) * (1 + rnd.nextInt(4)) / 2.0;
    double[] v = new double[p.vals[i].length];
    for (int e = 0; e < v.length; e++) {
      v[e] = lambda * p.vals[i][e];
    }
    double lo = p.rowLo[i];
    double hi = p.rowHi[i];
    switch (rnd.nextInt(4)) {
      case 0 -> {
        lo = lo == -INF ? -INF : lo + rnd.nextInt(3);
        hi = hi == INF ? INF : hi + rnd.nextInt(3);
      }
      case 1 -> {
        lo = lo == -INF ? (hi == INF ? -INF : hi - 2) : lo - rnd.nextInt(3);
        hi = hi == INF ? INF : hi - rnd.nextInt(2);
      }
      case 2 -> {
        double b = lo != -INF ? lo : hi != INF ? hi : 0;
        lo = b;
        hi = b;
      }
      default -> {
        lo = -INF;
        hi = hi == INF ? lo : hi;
        if (hi == -INF) {
          hi = 1;
        }
      }
    }
    if (lo > hi) {
      double t = lo;
      lo = hi;
      hi = t;
    }
    // s_new = lambda s_i: its bounds are lambda times the bounds above
    double newLo = lambda > 0 ? lambda * lo : lambda * hi;
    double newHi = lambda > 0 ? lambda * hi : lambda * lo;
    p.cols = java.util.Arrays.copyOf(p.cols, m + 1);
    p.vals = java.util.Arrays.copyOf(p.vals, m + 1);
    p.cols[m] = p.cols[i].clone();
    p.vals[m] = v;
    p.rowLo = java.util.Arrays.copyOf(p.rowLo, m + 1);
    p.rowHi = java.util.Arrays.copyOf(p.rowHi, m + 1);
    p.rowLo[m] = newLo;
    p.rowHi[m] = newHi;
  }

  // a multiple of a column, in its rows and in the objective, with bounds of its own
  private static void addParallelColumn(Lp p, Random rnd) {
    int n = p.cost.length;
    int j = rnd.nextInt(n);
    double lambda = (rnd.nextBoolean() ? 1 : -1) * (1 + rnd.nextInt(4)) / 2.0;
    for (int i = 0; i < p.cols.length; i++) {
      for (int e = 0; e < p.cols[i].length; e++) {
        if (p.cols[i][e] == j) {
          int len = p.cols[i].length;
          p.cols[i] = java.util.Arrays.copyOf(p.cols[i], len + 1);
          p.vals[i] = java.util.Arrays.copyOf(p.vals[i], len + 1);
          p.cols[i][len] = n;
          p.vals[i][len] = lambda * p.vals[i][e];
          break;
        }
      }
    }
    p.cost = java.util.Arrays.copyOf(p.cost, n + 1);
    p.lo = java.util.Arrays.copyOf(p.lo, n + 1);
    p.hi = java.util.Arrays.copyOf(p.hi, n + 1);
    p.cost[n] = lambda * p.cost[j];
    int kind = rnd.nextInt(4);
    double l = rnd.nextInt(5) - 2.0;
    p.lo[n] = kind == 1 ? -INF : l;
    p.hi[n] = kind == 2 ? INF : kind == 3 ? l : l + 1 + rnd.nextInt(3);
    if (p.lo[n] == -INF && p.hi[n] == INF) {
      p.hi[n] = l;
    }
  }

  // moves the bounds of the rows so that a point within the column bounds satisfies them all
  private static void feasibleAround(Lp p) {
    int n = p.cost.length;
    double[] x = new double[n];
    for (int j = 0; j < n; j++) {
      x[j] = p.lo[j] != Double.NEGATIVE_INFINITY ? p.lo[j] : p.hi[j] != INF ? p.hi[j] : 0;
      if (p.hi[j] != INF && p.lo[j] != Double.NEGATIVE_INFINITY) {
        x[j] = (p.lo[j] + p.hi[j]) / 2;
      }
    }
    for (int i = 0; i < p.rowLo.length; i++) {
      double s = p.activity(i, x);
      double width = p.rowHi[i] - p.rowLo[i];
      if (p.rowLo[i] == p.rowHi[i]) {
        p.rowLo[i] = s;
        p.rowHi[i] = s;
      } else if (p.rowLo[i] == Double.NEGATIVE_INFINITY) {
        p.rowHi[i] = Math.max(p.rowHi[i], s);
      } else if (p.rowHi[i] == INF) {
        p.rowLo[i] = Math.min(p.rowLo[i], s);
      } else {
        p.rowLo[i] = s - width / 2;
        p.rowHi[i] = s + width / 2;
      }
    }
  }

  @Test
  void aPresolvedSolveEndsWithFewPivotsAfterTheReducedOne() {
    // x0 = 2 x1 (doubleton), x2 only in row 1 (free column singleton), 1 <= x3 <= 3 (singleton
    // row), x4 fixed, x5 with no row (empty column): min x0 + x1 - x2 + x3 + x5
    int[][] cols = {{0, 1}, {2, 0, 3}, {3}, {4, 1}};
    double[][] vals = {{1, -2}, {1, 1, 1}, {1}, {1, 1}};
    double[] rowLo = {0, 4, 1, 1};
    double[] rowHi = {0, 4, 3, 10};
    double[] cost = {1, 1, -1, 1, 0, 1};
    RevisedDualSimplex lp = new RevisedDualSimplex(cols, vals, rowLo, rowHi, cost, true);
    lp.setExact(true);
    lp.setPresolve(true);
    lp.setBounds(0, 0, 10);
    lp.setBounds(1, 0, 10);
    lp.setBounds(2, -INF, INF);
    lp.setBounds(3, 0, 10);
    lp.setBounds(4, 2, 2);
    lp.setBounds(5, 0, 5);
    assertThat(lp.solve(1000)).isEqualTo(RevisedDualSimplex.OPTIMAL);
    assertThat(lp.presolvedRows()).isLessThan(4);
    // x2 = 4 - x0 - x3, so the objective is 2 x0 + x1 + 2 x3 - 4 = 5 x1 + 2 x3 - 4: x1 = 0, x3 = 1
    assertThat(lp.objective()).isCloseTo(-2, org.assertj.core.data.Offset.offset(1e-9));
    assertThat(lp.value(3)).isCloseTo(1, org.assertj.core.data.Offset.offset(1e-9));
    assertThat(lp.value(4)).isCloseTo(2, org.assertj.core.data.Offset.offset(1e-9));
    assertThat(lp.value(5)).isCloseTo(0, org.assertj.core.data.Offset.offset(1e-9));
  }

  @Test
  void aColumnSingletonHoldsItsRowAtTheBoundItsCostPushesTo() {
    // edge design: x_e in [0, 1] opens edge e at cost 3 or 5, the flow f_e on it is at most
    // 4 x_e and costs 1 or 0.25, 6 units flow: x_e only in its capacity row, pushed down by its
    // cost to the bound the row implies, so the row becomes the equation f_e = 4 x_e and goes
    int[][] cols = {{0, 2}, {1, 3}, {2, 3}};
    double[][] vals = {{-4, 1}, {-4, 1}, {1, 1}};
    double[] rowLo = {-INF, -INF, 6};
    double[] rowHi = {0, 0, 6};
    double[] cost = {3, 5, 1, 0.25};
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp = new RevisedDualSimplex(cols, vals, rowLo, rowHi, cost, true);
      lp.setExact(true);
      lp.setPresolve(presolve);
      lp.setBounds(0, 0, 1);
      lp.setBounds(1, 0, 1);
      assertThat(lp.solve(1000)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      if (presolve) {
        assertThat(lp.presolvedRows()).isLessThan(2);
      }
      // a unit of flow costs 3 / 4 + 1 on edge 0 and 5 / 4 + 0.25 on edge 1, which carries 4
      assertThat(lp.objective()).isCloseTo(9.5, org.assertj.core.data.Offset.offset(1e-9));
      assertThat(lp.value(0)).isCloseTo(0.5, org.assertj.core.data.Offset.offset(1e-9));
      assertThat(lp.value(1)).isCloseTo(1, org.assertj.core.data.Offset.offset(1e-9));
      assertThat(lp.value(3)).isCloseTo(4, org.assertj.core.data.Offset.offset(1e-9));
    }
  }

  @Test
  void theRefactorizationRulesAgree() {
    Random rnd = new Random(11);
    int runs = Math.max(3, Integer.getInteger("jalp.test.runs", 3000) / 300);
    long forWork = 0;
    for (int run = 0; run < runs; run++) {
      int m = 120 + rnd.nextInt(80);
      int n = 150 + rnd.nextInt(150);
      Lp p = new Lp(rnd, m, n, 5.0 / n, 1);
      for (int j = 0; j < n; j++) {
        p.lo[j] = -5.0 - rnd.nextInt(5);
        p.hi[j] = 5.0 + rnd.nextInt(5);
      }
      // the fixed limit, the default weight, and a factorization so cheap it is rebuilt often
      int status = -1;
      double objective = 0;
      for (double weight : new double[] {0, 1, 0.01}) {
        String what = "run " + run + " weight " + weight;
        RevisedDualSimplex lp = p.simplex(true);
        // no presolve: the infeasibilities it sees are proved by bounds, without the pivots that
        // make the rule fire
        lp.setPresolve(false);
        lp.setRefactorWeight(weight);
        int s = solveAndCheck(p, lp, true, what);
        if (weight <= 0) {
          status = s;
          objective = s == RevisedDualSimplex.OPTIMAL ? lp.objective() : 0;
          assertThat(lp.refactorsForWork()).as(what).isZero();
          continue;
        }
        assertThat(s).as(what).isEqualTo(status);
        if (s == RevisedDualSimplex.OPTIMAL) {
          assertThat(lp.objective())
              .as(what)
              .isCloseTo(
                  objective, org.assertj.core.data.Offset.offset(1e-6 * (1 + Math.abs(objective))));
        }
        if (weight < 1) {
          forWork += lp.refactorsForWork();
        }
      }
    }
    // the cheap factorization makes the rule fire
    assertThat(forWork).isPositive();
  }

  @Test
  void thePrimalSimplexAnswersRandomLpsWithCertificates() {
    Random rnd = new Random(7);
    int[] counts = new int[4];
    int runs = Integer.getInteger("jalp.test.runs", 3000);
    for (int run = 0; run < runs; run++) {
      boolean scale = rnd.nextBoolean();
      Lp p = new Lp(rnd, 1 + rnd.nextInt(8), 1 + rnd.nextInt(9), 0.6, rnd.nextInt(3));
      RevisedDualSimplex lp = p.simplex(scale);
      int status = solveAndCheck(p, lp, scale, true, "primal run " + run);
      counts[status]++;
      assertThat(p.simplex(scale).solve(1_000_000))
          .as("primal run %d, dual", run)
          .isEqualTo(status);
    }
    String found = java.util.Arrays.toString(counts);
    assertThat(counts[RevisedDualSimplex.OPTIMAL]).as(found).isGreaterThan(runs / 10);
    assertThat(counts[RevisedDualSimplex.INFEASIBLE]).as(found).isGreaterThan(runs / 10);
    assertThat(counts[RevisedDualSimplex.UNBOUNDED]).as(found).isGreaterThan(runs / 20);
  }

  @Test
  void objectiveChangesAreSolvedByThePrimalSimplexFromTheBasisKept() {
    Random rnd = new Random(11);
    int runs = Integer.getInteger("jalp.test.runs", 3000) / 10;
    long warm = 0;
    long fresh = 0;
    long warmDual = 0;
    int solved = 0;
    for (int run = 0; run < runs; run++) {
      int m = 10 + rnd.nextInt(40);
      int n = 10 + rnd.nextInt(60);
      Lp p = new Lp(rnd, m, n, 4.0 / n, 1);
      for (int j = 0; j < n; j++) {
        p.lo[j] = -5.0 - rnd.nextInt(5);
        p.hi[j] = 5.0 + rnd.nextInt(5);
      }
      RevisedDualSimplex lp = p.simplex(true);
      if (lp.solve(1_000_000) != RevisedDualSimplex.OPTIMAL) {
        continue;
      }
      for (int step = 0; step < 5; step++) {
        String what = "run " + run + " step " + step;
        // a new objective: some costs change, some change sign
        double[] c = p.cost.clone();
        for (int j = 0; j < n; j++) {
          if (rnd.nextInt(3) == 0) {
            c[j] = rnd.nextInt(7) - 3.0;
          }
        }
        p.cost = c;
        RevisedDualSimplex dual = lp.copy();
        lp.setCost(c);
        dual.setCost(c);
        long before = lp.pivots();
        long dualBefore = dual.pivots();
        assertThat(dual.solve(1_000_000)).as(what + " dual").isEqualTo(RevisedDualSimplex.OPTIMAL);
        warmDual += dual.pivots() - dualBefore;
        int status = solveAndCheck(p, lp, true, true, what);
        assertThat(status).as(what).isEqualTo(RevisedDualSimplex.OPTIMAL);
        RevisedDualSimplex again = p.simplex(true);
        assertThat(again.solve(1_000_000)).as(what + " fresh").isEqualTo(status);
        assertThat(again.objective())
            .as(what)
            .isCloseTo(
                lp.objective(),
                org.assertj.core.data.Offset.offset(1e-6 * (1 + Math.abs(lp.objective()))));
        warm += lp.pivots() - before;
        fresh += again.pivots();
        solved++;
        // and a bound change on top, solved by the dual simplex
        int j = rnd.nextInt(n);
        p.hi[j] = Math.max(p.lo[j], Math.floor(lp.value(j) - 0.5));
        p.bounds(lp);
        if (solveAndCheck(p, lp, true, what + " bound") != RevisedDualSimplex.OPTIMAL) {
          break;
        }
      }
    }
    assertThat(solved).isGreaterThan(runs / 2);
    // the basis pivots after a new objective: far fewer than a fresh solve, about as many as the
    // dual simplex makes from the same basis (660 and 595 of 2933, with the flips not counted)
    String found = "primal " + warm + " dual " + warmDual + " fresh " + fresh;
    assertThat(warm * 2).as(found).isLessThan(fresh);
    assertThat(warm).as(found).isLessThan(2 * warmDual);
  }

  @Test
  void warmStartsAgreeWithFreshSolves() {
    Random rnd = new Random(5);
    int runs = Integer.getInteger("jalp.test.runs", 3000) / 10;
    long warm = 0;
    long fresh = 0;
    for (int run = 0; run < runs; run++) {
      int m = 10 + rnd.nextInt(40);
      int n = 10 + rnd.nextInt(60);
      Lp p = new Lp(rnd, m, n, 4.0 / n, 1);
      for (int j = 0; j < n; j++) {
        // boxed columns, so that most problems are feasible and bounded
        p.lo[j] = -5.0 - rnd.nextInt(5);
        p.hi[j] = 5.0 + rnd.nextInt(5);
      }
      RevisedDualSimplex lp = p.simplex(true);
      for (int step = 0; step < 10; step++) {
        String what = "run " + run + " step " + step;
        long before = lp.pivots();
        int status = solveAndCheck(p, lp, true, what);
        RevisedDualSimplex again = p.simplex(true);
        assertThat(again.solve(1_000_000)).as(what + " fresh").isEqualTo(status);
        if (step > 0) {
          warm += lp.pivots() - before;
          fresh += again.pivots();
        }
        if (status != RevisedDualSimplex.OPTIMAL) {
          break;
        }
        assertThat(again.objective())
            .as(what)
            .isCloseTo(
                lp.objective(),
                org.assertj.core.data.Offset.offset(1e-6 * (1 + Math.abs(lp.objective()))));
        int j = rnd.nextInt(n);
        double mid = lp.value(j);
        if (rnd.nextBoolean()) {
          p.lo[j] = Math.min(p.hi[j], Math.ceil(mid + 0.5));
        } else {
          p.hi[j] = Math.max(p.lo[j], Math.floor(mid - 0.5));
        }
        p.bounds(lp);
      }
    }
    // a warm start after one bound change needs far fewer pivots than a fresh solve
    assertThat(warm * 3).isLessThan(fresh);
  }

  // the search changes a few bounds between solves, tightens and loosens them, and often changes
  // none; the simplex only places and moves the columns whose bounds changed, and every answer must
  // still hold by its certificate
  @Test
  void solvesAfterFewBoundChangesHoldTheirCertificates() {
    Random rnd = new Random(11);
    int runs = Integer.getInteger("jalp.test.runs", 3000) / 20;
    int[] counts = new int[4];
    for (int run = 0; run < runs; run++) {
      int n = 5 + rnd.nextInt(30);
      Lp p = new Lp(rnd, 3 + rnd.nextInt(20), n, 4.0 / n, 1);
      double[] wideLo = new double[n];
      double[] wideHi = new double[n];
      for (int j = 0; j < n; j++) {
        wideLo[j] = p.lo[j] = -4.0 - rnd.nextInt(4);
        wideHi[j] = p.hi[j] = 4.0 + rnd.nextInt(4);
      }
      RevisedDualSimplex lp = p.simplex(true);
      for (int step = 0; step < 30; step++) {
        counts[solveAndCheck(p, lp, true, "run " + run + " step " + step)]++;
        for (int k = rnd.nextInt(4); k > 0; k--) {
          int j = rnd.nextInt(n);
          switch (rnd.nextInt(3)) {
            case 0 -> p.lo[j] = Math.min(p.hi[j], p.lo[j] + 1);
            case 1 -> p.hi[j] = Math.max(p.lo[j], p.hi[j] - 1);
            default -> {
              // a backtrack: the bounds go back
              p.lo[j] = wideLo[j];
              p.hi[j] = wideHi[j];
            }
          }
          lp.setBounds(j, p.lo[j], p.hi[j]);
        }
      }
    }
    String found = java.util.Arrays.toString(counts);
    assertThat(counts[RevisedDualSimplex.OPTIMAL]).as(found).isGreaterThan(runs);
    assertThat(counts[RevisedDualSimplex.INFEASIBLE]).as(found).isGreaterThan(runs);
  }

  @Test
  void aCopyAndRemovedRowsGoOnIndependently() {
    Random rnd = new Random(9);
    int removed = 0;
    for (int run = 0; run < 500; run++) {
      Lp p = new Lp(rnd, 2 + rnd.nextInt(8), 2 + rnd.nextInt(8), 0.6, 1);
      for (int j = 0; j < p.lo.length; j++) {
        p.lo[j] = -3;
        p.hi[j] = 3;
      }
      RevisedDualSimplex lp = p.simplex(true);
      if (lp.solve(1000) != RevisedDualSimplex.OPTIMAL) {
        continue;
      }
      double before = lp.objective();
      RevisedDualSimplex copy = lp.copy();
      int[] kept = copy.removeRows(new int[] {rnd.nextInt(p.rowLo.length)});
      assertThat(lp.solve(1000)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).isCloseTo(before, org.assertj.core.data.Offset.offset(1e-9));
      if (kept == null) {
        continue;
      }
      removed++;
      Lp q = copy(p);
      q.cols = new int[kept.length][];
      q.vals = new double[kept.length][];
      q.rowLo = new double[kept.length];
      q.rowHi = new double[kept.length];
      for (int i = 0; i < kept.length; i++) {
        q.cols[i] = p.cols[kept[i]];
        q.vals[i] = p.vals[kept[i]];
        q.rowLo[i] = p.rowLo[kept[i]];
        q.rowHi[i] = p.rowHi[kept[i]];
      }
      assertThat(solveAndCheck(q, copy, true, "run " + run)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(copy.objective())
          .isCloseTo(before, org.assertj.core.data.Offset.offset(1e-6 * (1 + Math.abs(before))));
    }
    assertThat(removed).isGreaterThan(50);
  }

  @Test
  void aRestoredBasisSolvesTheBoundsItWasSavedForAgain() {
    Random rnd = new Random(11);
    int restored = 0;
    int withRows = 0;
    for (int run = 0; run < 400; run++) {
      int m = 10 + rnd.nextInt(30);
      int n = 10 + rnd.nextInt(40);
      Lp p = new Lp(rnd, m, n, 4.0 / n, 1);
      for (int j = 0; j < n; j++) {
        p.lo[j] = -5.0 - rnd.nextInt(5);
        p.hi[j] = 5.0 + rnd.nextInt(5);
      }
      RevisedDualSimplex lp = p.simplex(true);
      // the perturbed costs throughout, as in search, so that the saved basis is optimal for them
      lp.setExact(false);
      if (lp.solve(1_000_000) != RevisedDualSimplex.OPTIMAL) {
        continue;
      }
      double root = lp.objective();
      RevisedDualSimplex exact = p.simplex(true);
      assertThat(solveAndCheck(p, exact, true, "run " + run)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(root)
          .isCloseTo(
              exact.objective(),
              org.assertj.core.data.Offset.offset(1e-4 * (1 + Math.abs(exact.objective()))));
      RevisedDualSimplex.Basis saved = lp.saveBasis();
      assertThat(saved.rows()).isEqualTo(m);
      double[] lo = p.lo.clone();
      double[] hi = p.hi.clone();
      // a dive: bounds halved around the solution, until infeasible or ten steps
      for (int step = 0; step < 10; step++) {
        for (int k = 0; k < 3; k++) {
          int j = rnd.nextInt(n);
          double v = Math.rint(lp.value(j));
          p.lo[j] = Math.max(p.lo[j], v - 1);
          p.hi[j] = Math.min(p.hi[j], v + 1);
        }
        p.bounds(lp);
        if (lp.solve(1_000_000) != RevisedDualSimplex.OPTIMAL) {
          break;
        }
      }
      // a row added in the dive: its slack is basic in the restored basis
      Lp q = p;
      if (rnd.nextBoolean()) {
        int j = rnd.nextInt(n);
        q = copy(p);
        q.cols = java.util.Arrays.copyOf(p.cols, m + 1);
        q.vals = java.util.Arrays.copyOf(p.vals, m + 1);
        q.rowLo = java.util.Arrays.copyOf(p.rowLo, m + 1);
        q.rowHi = java.util.Arrays.copyOf(p.rowHi, m + 1);
        q.cols[m] = new int[] {j};
        q.vals[m] = new double[] {1};
        q.rowLo[m] = -INF;
        q.rowHi[m] = INF;
        lp.addRows(
            new int[][] {{j}}, new double[][] {{1}}, new double[] {-INF}, new double[] {INF});
        withRows++;
      }
      // back at the bounds of the root: the restored basis is optimal again
      q.lo = lo;
      q.hi = hi;
      q.bounds(lp);
      assertThat(lp.restoreBasis(saved)).isTrue();
      restored++;
      long before = lp.pivots();
      assertThat(lp.solve(1_000_000)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.pivots() - before).as("run " + run).isZero();
      assertThat(lp.objective())
          .isCloseTo(root, org.assertj.core.data.Offset.offset(1e-9 * (1 + Math.abs(root))));
      // after a removal of rows, and in another simplex, the basis is not restored
      assertThat(lp.copy().restoreBasis(saved)).isFalse();
      if (lp.removeRows(new int[] {rnd.nextInt(m)}) != null) {
        assertThat(lp.restoreBasis(saved)).isFalse();
      }
    }
    assertThat(restored).isGreaterThan(60);
    assertThat(withRows).isGreaterThan(20);
  }

  @Test
  void columnsWithoutCostAreNotPulledToUnboundedByThePerturbation() {
    // min x1 with x1 >= 1 and x0 - x3 >= 0; x0 and x3 free, x2 <= 2, none of them with a cost:
    // the optimum is 1, but the perturbed costs pulled x2 (in no row) and the ray of x0 and x3
    // past every artificial bound, and the answer was UNBOUNDED (found by the exact LP fuzzer,
    // osolpro benchmarks/jalp-allsolutions)
    for (boolean exact : new boolean[] {false, true}) {
      for (boolean presolve : new boolean[] {false, true}) {
        RevisedDualSimplex lp =
            new RevisedDualSimplex(
                new int[][] {{1}, {0, 3}},
                new double[][] {{1}, {1, -1}},
                new double[] {1, 0},
                new double[] {INF, INF},
                new double[] {0, 1, 0, 0},
                true);
        lp.setExact(exact);
        lp.setPresolve(presolve);
        lp.setBounds(0, -INF, INF);
        lp.setBounds(1, 0, 5);
        lp.setBounds(2, -INF, 2);
        lp.setBounds(3, -INF, INF);
        String what = "exact " + exact + " presolve " + presolve;
        assertThat(lp.solve(1000)).as(what).isEqualTo(RevisedDualSimplex.OPTIMAL);
        assertThat(lp.objective()).as(what).isEqualTo(1.0);
        assertThat(lp.value(0) - lp.value(3)).as(what).isGreaterThanOrEqualTo(-1e-9);
      }
    }
  }

  @Test
  void anUnboundedAnswerLeavesNoHugeValuesForTheNextSolve() {
    // min 3 x0 - 3 x1 - 2 x2 with 8 x1 >= -7, 4 x0 + 4 x1 + 3 x2 >= 0, x0 free, x1 <= 2, x2 >= 2
    // is unbounded; the artificial bounds grew to 1e14 and stayed. After the cut
    // -2 x0 + 5 x2 in [-2, 0] the optimum is 5 at x0 = 5, but the basic values, differences of
    // numbers of 1e14, gave 4.93 at x0 = 4.977, which breaks the cut by 0.047 (found by the exact
    // LP fuzzer, osolpro benchmarks/jalp-allsolutions)
    for (boolean exact : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{1}, {0, 1, 2}},
              new double[][] {{8}, {4, 4, 3}},
              new double[] {-7, 0},
              new double[] {INF, INF},
              new double[] {3, -3, -2},
              true);
      lp.setExact(exact);
      lp.setBounds(0, -INF, INF);
      lp.setBounds(1, -INF, 2);
      lp.setBounds(2, 2, INF);
      assertThat(lp.solve(100_000)).isEqualTo(RevisedDualSimplex.UNBOUNDED);
      lp.addRows(
          new int[][] {{0, 2}}, new double[][] {{-2, 5}}, new double[] {-2}, new double[] {0});
      assertThat(lp.solve(100_000)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).as("exact " + exact).isCloseTo(5.0, offset(1e-9));
      assertThat(lp.value(0)).as("exact " + exact).isCloseTo(5.0, offset(1e-9));
    }
  }

  @Test
  void anExactPrimalSolveWithALimitOfOnePivotEnds() {
    // after a new objective, solvePrimal(1) with the exact clean-up: each call perturbed the costs
    // again, found the optimum and took its one step removing the perturbation, and the answer was
    // LIMIT forever (found by the exact LP fuzzer, osolpro benchmarks/jalp-allsolutions)
    double[] lo = {4, 2, -1, -4, 1, 0, -2};
    double[] hi = {9, 6, -1, -3, 1, 0, 5};
    for (boolean scale : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{0, 3, 4, 6}},
              new double[][] {{4, 1, 3, -8}},
              new double[] {3},
              new double[] {3},
              new double[] {1, 1, 1, 1, 1, 1, 1},
              scale);
      lp.setExact(true);
      for (int j = 0; j < lo.length; j++) {
        lp.setBounds(j, lo[j], hi[j]);
      }
      assertThat(lp.solve(1000)).isEqualTo(RevisedDualSimplex.OPTIMAL);
      lp.setCost(new double[] {-4, 0, 0, 4, -3, -5, 5});
      int status = RevisedDualSimplex.LIMIT;
      for (int call = 0; call < 1000 && status == RevisedDualSimplex.LIMIT; call++) {
        status = lp.solvePrimal(1);
      }
      assertThat(status).as("scale " + scale).isEqualTo(RevisedDualSimplex.OPTIMAL);
      assertThat(lp.objective()).as("scale " + scale).isCloseTo(-35.0, offset(1e-9));
    }
  }

  @Test
  void primalSolvesWithALimitOfAFewPivotsEnd() {
    // solvePrimal called again and again with a limit of one to three pivots, as a caller that
    // budgets its work would: with the exact clean-up each call perturbed the costs again and
    // ended removing the perturbation, and on an infeasible problem each call made primal phase 1
    // pivots that undid the dual simplex the last one handed over to; both answered LIMIT forever
    // (found by the exact LP fuzzer, osolpro benchmarks/jalp-allsolutions)
    Random rnd = new Random(13);
    int runs = Integer.getInteger("jalp.test.runs", 3000) / 10;
    int[] counts = new int[4];
    for (int run = 0; run < runs; run++) {
      int m = 2 + rnd.nextInt(10);
      int n = 2 + rnd.nextInt(12);
      Lp p = new Lp(rnd, m, n, 0.4, 0);
      for (int j = 0; j < n; j++) {
        p.lo[j] = -5.0 + rnd.nextInt(5);
        p.hi[j] = p.lo[j] + rnd.nextInt(6);
      }
      RevisedDualSimplex lp = p.simplex(true);
      lp.setExact(rnd.nextBoolean());
      lp.solve(1_000_000);
      double[] c = new double[n];
      for (int j = 0; j < n; j++) {
        c[j] = rnd.nextInt(11) - 5.0;
      }
      p.cost = c;
      lp.setCost(c);
      int limit = 1 + rnd.nextInt(3);
      int status = RevisedDualSimplex.LIMIT;
      for (int call = 0; call < 100_000 && status == RevisedDualSimplex.LIMIT; call++) {
        status = lp.solvePrimal(limit);
      }
      String what = "run " + run + " limit " + limit;
      assertThat(status).as(what).isNotEqualTo(RevisedDualSimplex.LIMIT);
      RevisedDualSimplex fresh = p.simplex(true);
      assertThat(fresh.solve(1_000_000)).as(what).isEqualTo(status);
      if (status == RevisedDualSimplex.OPTIMAL) {
        assertThat(lp.objective())
            .as(what)
            .isCloseTo(fresh.objective(), offset(1e-6 * (1 + Math.abs(fresh.objective()))));
      }
      counts[status]++;
    }
    // 22 optimal and 278 infeasible of 300
    assertThat(counts[RevisedDualSimplex.OPTIMAL]).isGreaterThan(runs / 20);
    assertThat(counts[RevisedDualSimplex.INFEASIBLE]).isGreaterThan(runs / 2);
  }

  @Test
  void solvesWithALimitOfOnePivotEndWhenARowIsLeftOut() {
    // an unbounded problem with equal and opposite equations (rows 1 and 2, 4 and 5, 6 and 7): at
    // artificial bounds of 1e12 a row has no proof on fresh factors and is left out as round-off;
    // that took the one step of the limit, the rows left out are taken back at the next call, and
    // solve(1) answered LIMIT forever (found by the exact LP fuzzer, osolpro
    // benchmarks/jalp-allsolutions)
    for (boolean scale : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {
                {1, 3, 4, 7, 9}, {0, 1, 2, 3, 6}, {0, 1, 2, 3, 6}, {7}, {0, 4, 6, 8, 9},
                {0, 4, 6, 8, 9}, {1, 6, 9}, {1, 6, 9}, {5, 6}, {0, 1, 4, 6, 7, 8}
              },
              new double[][] {
                {2, -3, -7, -9, -3},
                {9, 1, 5, 3, -4},
                {-27, -3, -15, -9, 12},
                {5},
                {1, 3, 7, -1, 14},
                {-1, -3, -7, 1, -14},
                {9, 9, 18},
                {18, 18, 36},
                {8, 2},
                {-7, 8, -5, 9, 8, -4}
              },
              new double[] {55, 5, -15, 1, 8, -8, -25, -50, 50, 15},
              new double[] {55, 5, -15, INF, 8, -8, -25, -50, 50, 15},
              new double[] {2, -1, 4, 1, 5, 5, 4, -1, -1, 8},
              scale);
      lp.setPresolve(false);
      double[] lo = {-INF, -INF, 2, -INF, -4, -INF, 1, -INF, -1, -5};
      double[] hi = {INF, 1, INF, INF, INF, 6, INF, INF, INF, -1};
      for (int j = 0; j < lo.length; j++) {
        lp.setBounds(j, lo[j], hi[j]);
      }
      int status = RevisedDualSimplex.LIMIT;
      for (int call = 0; call < 10_000 && status == RevisedDualSimplex.LIMIT; call++) {
        status = lp.solve(1);
      }
      assertThat(status).as("scale " + scale).isEqualTo(RevisedDualSimplex.UNBOUNDED);
    }
  }

  @Test
  public void ratioTestBeyondTheRangeOfDoublesEnds() {
    // weights up to 1e304 make reduced costs and pivots infinite, their ratios NaN, and the group
    // of breakpoints of the ratio test stayed empty: enteringColumn looped forever (found by the
    // presolve fuzzer of AC270, seed 3224). The solve has no answer then, never a wrong one: the
    // optimum is -1.4e85 / 3
    for (boolean exact : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{0, 1, 3, 4}, {0, 1, 2, 3}, {}, {}, {0, 1, 2, 3, 4}, {1, 2, 4}},
              new double[][] {
                {1e84, -1, -2, 1.5},
                {2.5, -1, -1e304, -1e213},
                {},
                {},
                {0, 1e300, -1e28, -4.611686018427388e18, -0.6},
                {-1, 1, -2.990041083164882e197}
              },
              new double[] {1e84, -INF, 0, -INF, -2.000000000922337e28, -2.990041083164882e197},
              new double[] {1e84, -2e304, INF, 0.5, -2.000000000922337e28, INF},
              new double[] {0.5, 0.4, 0, 0, 2.3333333333333335});
      lp.setPresolve(false);
      lp.setExact(exact);
      double[] lo = {-2, -INF, 0, 0, -INF};
      double[] hi = {4, INF, INF, INF, 3};
      for (int j = 0; j < lo.length; j++) {
        lp.setBounds(j, lo[j], hi[j]);
      }
      int status =
          org.junit.jupiter.api.Assertions.assertTimeoutPreemptively(
              java.time.Duration.ofSeconds(10), () -> lp.solve(20_000));
      if (status == RevisedDualSimplex.OPTIMAL) {
        assertThat(lp.objective()).as("exact " + exact).isCloseTo(-1.4e85 / 3, offset(1e79));
      } else {
        assertThat(status).as("exact " + exact).isEqualTo(RevisedDualSimplex.LIMIT);
      }
    }
  }

  @Test
  public void presolveParallelColumnsWithOverflowingCostRatio() {
    // the cost over the entry -2e-323 of column 2 is infinite, the window of ratios around it
    // NaN to infinity, and TreeMap.subMap threw IllegalArgumentException ("fromKey > toKey") in
    // Presolve.parallelColumns (found by the presolve fuzzer of AC270, seed 16742). The values of
    // the optimum are beyond 1e14: UNBOUNDED, as without the presolve
    for (boolean presolve : new boolean[] {false, true}) {
      RevisedDualSimplex lp =
          new RevisedDualSimplex(
              new int[][] {{1, 2}},
              new double[][] {{-0.5, -2e-323}},
              new double[] {1.5},
              new double[] {1.5},
              new double[] {1, 0, -0.6, 0});
      lp.setPresolve(presolve);
      double[] lo = {0, -4.75, 0, -INF};
      double[] hi = {INF, 1.25, INF, 1};
      for (int j = 0; j < lo.length; j++) {
        lp.setBounds(j, lo[j], hi[j]);
      }
      assertThat(lp.solve(20_000))
          .as("presolve " + presolve)
          .isEqualTo(RevisedDualSimplex.UNBOUNDED);
    }
  }
}
