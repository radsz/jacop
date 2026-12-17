/*
 * Presolve.java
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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.TreeMap;

/**
 * A presolve of the problem of a {@link RevisedDualSimplex} for its first solve, with a postsolve
 * of the basis only. The reductions are those of Andersen and Andersen, "Presolving in linear
 * programming", Mathematical Programming 71 (1995) 221-245, that keep a basis easy to recover:
 * empty, singleton and redundant rows (and row bounds that the column bounds imply), empty, fixed
 * and dominated columns (dual fixing: a column whose cost and entries all pull it to one bound is
 * fixed there), implied free column singletons, doubleton equations (one column of the equation is
 * substituted by the other), parallel rows (a row that is a multiple of another gives its bounds to
 * the other and goes), parallel columns (a column that is a multiple of another, in its entries and
 * its cost, is merged into it, which then stands for their sum), forcing rows (a row whose activity
 * reaches its bound only with every column at one of its bounds fixes them there) and dominated
 * columns (bounds on the duals from the row sides and from column singletons keep the reduced cost
 * of a column away from 0, so it is fixed at the bound its sign asks for), as well as singleton
 * column stuffing (Gamrath, Koch, Martin, Miltenberger and Weninger, "Progress in presolving for
 * mixed integer programming", Mathematical Programming Computation 7 (2015) 367-398). The forcing
 * rows and dominated columns are also in the catalogue of Achterberg, Bixby, Gu, Rothberg and
 * Weninger, "Presolve reductions in mixed integer programming", INFORMS Journal on Computing 32
 * (2020) 473-506.
 *
 * <p>The problem is the internal one of the simplex, already scaled: the rows {@code L_i <= a_i x
 * <= U_i} with the slack of row i as column {@code n + i}, and the perturbed costs. The reduced
 * problem is solved from its slack basis; {@link #postsolve} then makes a basis of the whole
 * problem from the reduced one, computing the duals of the removed rows on the way, in the reverse
 * order of the reductions and over the columns as they were when each was made (Andersen and
 * Andersen, section 4), so that the basis stays optimal and the simplex of the whole problem ends
 * after few or no pivots. Only the basis comes back: the values, duals and certificates are those
 * of the whole problem, from its own factorization.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class Presolve {

  // a row or column bound closer than this, relative, is the same bound
  private static final double SAME = 1e-9;
  // rows shorter than this are read in full by every implied-free test
  private static final int ACTIVITY_LENGTH = 64;

  // a row violated by more than this by its activity bounds: the presolve gives up
  private static final double INFEASIBLE = 1e-6;

  // a pivot of a reduction (singleton row, free column, doubleton) smaller than this is not taken
  private static final double SMALL_ENTRY = 1e-7;

  // an entry of a substitution that becomes smaller than this, relative to the entries it came
  // from, cancels
  private static final double CANCEL = 1e-12;

  // a doubleton is substituted only when the ratio of its entries is at most this
  private static final double DOUBLETON_RATIO = 1e3;

  private static final int MAX_PASSES = 20;

  // the kinds of the reductions, in the order they were made
  private static final byte DROP_ROW = 0;
  private static final byte SINGLETON = 1;
  private static final byte FIX_COLUMN = 2;
  private static final byte FREE_COLUMN = 3;
  private static final byte DOUBLETON = 4;
  static final byte PARALLEL_ROW = 5;
  private static final byte PARALLEL_COLUMN = 6;
  static final byte FORCING_ROW = 7;
  static final byte DOMINATED_COLUMN = 8;
  static final byte AGGREGATED_COLUMN = 9;
  static final byte STUFFED_COLUMN = 10;
  static final byte IMPLIED_ROW = 11;
  static final byte DEPENDENT_ROW = 12;

  // entries of parallel rows or columns, and costs of parallel columns, that differ by more than
  // this, relative, from the multiple are not parallel
  private static final double PARALLEL = 1e-12;

  // the rounds of the passes and of the search for parallel rows and columns
  private static final int MAX_ROUNDS = 4;

  // whether parallel rows and columns are looked for (org.jacop.jalp.presolveParallel)
  private static final boolean PARALLEL_RULES =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveParallel", "true"));

  // whether forcing rows are removed (org.jacop.jalp.presolveForcing)
  private static final boolean FORCING_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveForcing", "true"));

  // whether columns dominated over the bounds of the duals are fixed
  // (org.jacop.jalp.presolveDominated)
  private static final boolean DOMINATED_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveDominated", "true"));

  // a reduced cost bound farther than this from 0, relative to the cost, proves a column dominated;
  // above the cost perturbation (about 1e-6 relative), which alone fixes nothing
  private static final double DOMINATED = 1e-5;

  // whether the bounds of the duals are propagated over the reduced costs of every column without
  // an upper or a lower bound, not only of the column singletons, before the dominated columns are
  // looked for; set by the property org.jacop.jalp.presolveDualBounds
  private static final boolean DUAL_BOUNDS_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveDualBounds", "true"));

  // whether the dual bounds take the column bounds that rows imply as absent
  // (org.jacop.jalp.presolveImpliedFree)
  private static final boolean IMPLIED_FREE_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveImpliedFree", "true"));

  // how far beyond a column bound, relative to its size, a row must imply it for the bound to be
  // taken as absent (within it by as much for a column singleton)
  private static final double FREE_MARGIN = 1e-7;

  // a reduced cost bound farther than this from 0, relative to the cost and the sizes it is summed
  // from, proves a column dominated over the propagated dual bounds, which are taken over the true
  // costs (HiGHS: the dual feasibility tolerance)
  private static final double DUAL_DOMINATED = 1e-7;

  // whether weakly dominated columns are fixed too (org.jacop.jalp.presolveWeakDominated)
  private static final boolean DUAL_WEAK_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveWeakDominated", "true"));

  // whether a parallel column that another one of a different cost can replace is fixed
  // (org.jacop.jalp.presolveParallelDominated)
  private static final boolean PARALLEL_DOMINATED_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveParallelDominated", "true"));

  // the columns of each end of a hash that a parallel column is tried against for domination
  private static final int PARALLEL_DOMINATED_TRIES = 4;

  // whether equations that the other equations imply are removed, set by the property
  // org.jacop.jalp.presolveDependent; off: on the 147 LPs of the LP bench where it removes rows
  // (HiGHS: the same on qap10, nug08-3rd,
  // dano3) the simplex took 7.6 % longer in all (2,085 -> 2,244 s at 120 s, dano3 44k -> 72k pivots
  // from one row, pds-100 lost)
  static final boolean DEPENDENT_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveDependent", "false"));

  // the most entries of the equations the search for dependent ones factorizes
  // (org.jacop.jalp.dependentEntries)
  private static final int DEPENDENT_ENTRIES =
      Integer.getInteger("org.jacop.jalp.dependentEntries", 1_000_000);

  // the rounds of the propagation of the dual bounds
  private static final int DUAL_ROUNDS = 8;

  // a dual bound is moved only when it moves by more than this, relative to its size, so the
  // propagation does not crawl
  private static final double DUAL_STEP = 1e-6;

  // a dual bound larger than this is not used: it carries more rounding than it bounds
  private static final double DUAL_HUGE = 1e9;

  // whether column singletons of an inequality row are fixed by singleton column stuffing
  // (org.jacop.jalp.presolveStuffing)
  private static final boolean STUFFING_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveStuffing", "true"));

  // whether rows that the bounds other rows imply on their columns keep are removed
  // (org.jacop.jalp.presolveImpliedRows)
  private static final boolean IMPLIED_ROWS_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveImpliedRows", "true"));

  // whether inequality rows that a column singleton holds at a bound become equations
  // (org.jacop.jalp.presolveTight)
  private static final boolean TIGHT_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveTight", "true"));

  // whether implied free columns of equations with other rows are substituted out
  // (org.jacop.jalp.presolveAggregate)
  private static final boolean AGGREGATE_RULE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolveAggregate", "true"));

  // the longest equation (org.jacop.jalp.aggregateRow) and the longest column
  // (org.jacop.jalp.aggregateColumn) an aggregation takes
  private static final int AGGREGATE_ROW = Integer.getInteger("org.jacop.jalp.aggregateRow", 16);
  private static final int AGGREGATE_COLUMN =
      Integer.getInteger("org.jacop.jalp.aggregateColumn", 8);

  // the most entries one aggregation may add (org.jacop.jalp.aggregateFill), and the most all of
  // them together may add, relative to the entries of the problem given
  private static final int AGGREGATE_FILL = Integer.getInteger("org.jacop.jalp.aggregateFill", 16);
  private static final double AGGREGATE_GROWTH = 1.0;

  // whether an aggregated column's bounds may be implied by any of its rows, not only by its
  // equation (org.jacop.jalp.aggregateAnyRow)
  private static final boolean AGGREGATE_ANY_ROW =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.aggregateAnyRow", "true"));

  // the pivot of an aggregation is at least this share of the largest entry of its equation and of
  // its column
  private static final double AGGREGATE_PIVOT = 0.01;

  // the rows made equations by tightRow
  int tightRows;

  private final int n;
  private final int m;

  // the matrix as the reductions leave it: an entry is gone when its row or column is, or when it
  // is 0 (cancelled)
  private final int[][] rIdx;
  private final double[][] rVal;
  private final int[] rLen;
  private final int[][] cIdx;
  private final double[][] cVal;
  private final int[] cLen;

  private final double[] cost;
  // the costs of the reduced problem, perturbed and not: a substituted column moves its cost onto
  // the other columns of its row
  private final double[] wcost;
  private final double[] wtrue;

  // the bounds as they are at the end of the presolve, and the column bounds as given
  private final double[] lo;
  private final double[] hi;
  private final double[] givenLo;
  private final double[] givenHi;
  private final double[] rowLo;
  private final double[] rowHi;

  private final boolean[] rowAlive;
  private final boolean[] colAlive;
  private final int[] rowCount;
  private final int[] colCount;

  // the reductions: kind, row, column (the one removed), a second column, numbers and flags, and
  // the lengths of the column histories at the time
  private byte[] kind = new byte[16];
  private int[] recRow = new int[16];
  private int[] recCol = new int[16];
  private int[] recOther = new int[16];
  private double[][] recNum = new double[9][16];
  private byte[] recFlag = new byte[16];
  // the history of each column for the postsolve: its entries as given, then each change a
  // substitution made to one (row, change); the column as it was at a reduction is a prefix of
  // it, whose length the reduction keeps (recLenA for its column, recLenB for the other column of
  // a doubleton)
  private int[] recLenA = new int[16];
  private int[] recLenB = new int[16];
  private final int[][] logRow;
  private final double[][] logVal;
  private final int[] logLen;
  private final boolean[] logOwned;
  private int records;

  // the value of each removed column
  private final double[] fixedAt;

  // the columns of each forcing row, their entries, costs and history lengths at the time
  private int[][] forcingCols = new int[4][];
  private double[][] forcingVals = new double[4][];
  private double[][] forcingCosts = new double[4][];
  private int[][] forcingLens = new int[4][];
  private int forcingRows;

  // the bounds of the duals of the rows (the reduced costs of their slacks) that the column
  // singletons and the row bounds imply, for the dominated columns
  private double[] yLo;
  private double[] yHi;

  private int rowsLeft;
  private int colsLeft;
  // the entries of the problem given, and the entries the aggregations added
  private long givenEntries;
  private long aggregateFill;
  private long ops;
  // the bounds, columns and entries change only with epoch incremented, so that a row activity of
  // the same epoch still holds
  private long epoch;
  private long[] activityEpoch;
  // the activity of each row: least and greatest sums of its finite bound terms, the numbers of
  // infinite ones, and the sum of the magnitudes of the finite terms
  private double[] activityMin;
  private double[] activityMax;
  private int[] activityMinInf;
  private int[] activityMaxInf;
  private double[] activityMagnitude;
  // a row bound was dropped as implied by the column bounds
  private boolean relaxed;
  // the bounds proved the problem infeasible
  private boolean provedInfeasible;

  // the reduced problem: the old index of each new row and column, the new index of each old one
  int[] oldRow;
  int[] oldCol;
  int[] newRow;
  int[] newCol;

  /**
   * Prepares the presolve of a problem; nothing is changed in the arrays given, except for the
   * perturbation of the costs (see below).
   *
   * @param n the structural columns
   * @param rowIdx the columns of each row
   * @param rowVal the entries of each row
   * @param colIdx the rows of each column
   * @param colVal the entries of each column
   * @param colLen the length of each column
   * @param cost the perturbed costs of the structural columns; the perturbation of a column without
   *     cost that dual fixing puts at its upper bound changes sign
   * @param trueCost the costs without the perturbation
   * @param bLo the lower bounds of the n structural columns and then of the m slacks
   * @param bHi the upper bounds, the same way
   */
  Presolve(
      int n,
      int[][] rowIdx,
      double[][] rowVal,
      int[][] colIdx,
      double[][] colVal,
      int[] colLen,
      double[] cost,
      double[] trueCost,
      double[] bLo,
      double[] bHi) {
    this.n = n;
    this.m = rowIdx.length;
    this.cost = cost;
    rIdx = new int[m][];
    rVal = new double[m][];
    rLen = new int[m];
    rowCount = new int[m];
    for (int i = 0; i < m; i++) {
      rIdx[i] = rowIdx[i].clone();
      rVal[i] = rowVal[i].clone();
      rLen[i] = rIdx[i].length;
      // entries that scaling took to 0 (a denormal weight) are no entries: the counts take only
      // the nonzero ones, as the rules that look for the entries of a row or column do
      for (double v : rVal[i]) {
        if (v != 0) {
          rowCount[i]++;
        }
      }
      givenEntries += rLen[i];
      ops += rLen[i];
    }
    cIdx = new int[n][];
    cVal = new double[n][];
    cLen = new int[n];
    colCount = new int[n];
    for (int j = 0; j < n; j++) {
      cIdx[j] = Arrays.copyOf(colIdx[j], Math.max(colLen[j], 1));
      cVal[j] = Arrays.copyOf(colVal[j], Math.max(colLen[j], 1));
      cLen[j] = colLen[j];
      for (int e = 0; e < colLen[j]; e++) {
        if (colVal[j][e] != 0) {
          colCount[j]++;
        }
      }
    }
    wcost = Arrays.copyOf(cost, n);
    wtrue = Arrays.copyOf(trueCost, n);
    lo = Arrays.copyOf(bLo, n);
    hi = Arrays.copyOf(bHi, n);
    givenLo = Arrays.copyOf(bLo, n);
    givenHi = Arrays.copyOf(bHi, n);
    rowLo = Arrays.copyOfRange(bLo, n, n + m);
    rowHi = Arrays.copyOfRange(bHi, n, n + m);
    rowAlive = new boolean[m];
    colAlive = new boolean[n];
    fixedAt = new double[n];
    logRow = colIdx.clone();
    logVal = colVal.clone();
    logLen = colLen.clone();
    logOwned = new boolean[n];
    Arrays.fill(rowAlive, true);
    Arrays.fill(colAlive, true);
    rowsLeft = m;
    colsLeft = n;
  }

  /**
   * Reduces the problem.
   *
   * @return whether anything was removed; false also when the bounds proved the problem infeasible
   *     (the simplex then finds and proves that on the whole problem)
   */
  boolean run() {
    for (int round = 0; round < MAX_ROUNDS; round++) {
      if (!passes()) {
        provedInfeasible = true;
        return false;
      }
      if (!PARALLEL_RULES) {
        break;
      }
      int found = parallelRows();
      if (found < 0) {
        provedInfeasible = true;
        return false;
      }
      found += parallelColumns();
      if (found == 0) {
        break;
      }
    }
    if (dependent && dependentEquations() > 0 && !passes()) {
      provedInfeasible = true;
      return false;
    }
    if (rowsLeft == m && colsLeft == n && !relaxed) {
      return false;
    }
    newRow = new int[m];
    newCol = new int[n];
    oldRow = new int[rowsLeft];
    oldCol = new int[colsLeft];
    int k = 0;
    for (int i = 0; i < m; i++) {
      newRow[i] = rowAlive[i] ? k : -1;
      if (rowAlive[i]) {
        oldRow[k++] = i;
      }
    }
    k = 0;
    for (int j = 0; j < n; j++) {
      newCol[j] = colAlive[j] ? k : -1;
      if (colAlive[j]) {
        oldCol[k++] = j;
      }
    }
    return true;
  }

  // whether run() stopped because the bounds proved the problem infeasible
  boolean infeasible() {
    return provedInfeasible;
  }

  // the passes over the rows and columns until nothing changes; false when the bounds cannot hold
  private boolean passes() {
    boolean changed = true;
    // only the passes in which the rows and columns changed count towards the limit: each of the
    // rules after them removes a row or a column when it changes the problem, and one that took a
    // pass of the limit left the rules after it out (scrs8: dominated columns found one at a time
    // in the last passes kept 258 aggregations out)
    int pass = 0;
    while (changed && pass < MAX_PASSES) {
      changed = false;
      for (int i = 0; i < m; i++) {
        if (rowAlive[i]) {
          int r = reduceRow(i);
          if (r < 0) {
            return false;
          }
          changed |= r > 0;
        }
      }
      for (int j = 0; j < n; j++) {
        if (colAlive[j]) {
          int r = reduceColumn(j);
          if (r < 0) {
            return false;
          }
          changed |= r > 0;
        }
      }
      if (changed) {
        pass++;
      }
      if (DOMINATED_RULE && !changed) {
        changed = (dualBounds ? dualDominatedColumns() : dominatedColumns()) > 0;
      }
      if (STUFFING_RULE && !changed) {
        changed = stuffing() > 0;
      }
      if (IMPLIED_ROWS_RULE && !changed) {
        changed = impliedRows() > 0;
      }
      if (AGGREGATE_RULE && !changed) {
        changed = aggregate() > 0;
      }
    }
    return true;
  }

  // dominated columns (Andersen and Andersen, section 3.5): the bounds of the rows give the signs
  // of their duals, and a column singleton without an upper (lower) bound, whose reduced cost
  // must then be at least (most) 0, bounds the dual of its row. A column whose reduced cost these
  // bounds keep away from 0 is at the bound its sign asks for in every optimum, and is fixed there.
  // The number of columns fixed
  private int dominatedColumns() {
    if (yLo == null) {
      yLo = new double[m];
      yHi = new double[m];
    }
    for (int i = 0; i < m; i++) {
      // the slack of a row without a lower bound sits at its upper bound: y_i <= 0
      yLo[i] = rowHi[i] == Double.POSITIVE_INFINITY ? 0 : Double.NEGATIVE_INFINITY;
      yHi[i] = rowLo[i] == Double.NEGATIVE_INFINITY ? 0 : Double.POSITIVE_INFINITY;
    }
    for (int j = 0; j < n; j++) {
      if (!colAlive[j] || colCount[j] != 1) {
        continue;
      }
      boolean noHi = hi[j] == Double.POSITIVE_INFINITY;
      boolean noLo = lo[j] == Double.NEGATIVE_INFINITY;
      if (!noHi && !noLo) {
        continue;
      }
      int e = onlyEntry(j);
      int i = cIdx[j][e];
      double a = cVal[j][e];
      if (Math.abs(a) < SMALL_ENTRY) {
        continue;
      }
      double r = wcost[j] / a;
      // no upper bound: d_j = c_j - y_i a >= 0; no lower bound: d_j <= 0
      if (noHi) {
        if (a > 0) {
          yHi[i] = Math.min(yHi[i], r);
        } else {
          yLo[i] = Math.max(yLo[i], r);
        }
      }
      if (noLo) {
        if (a > 0) {
          yLo[i] = Math.max(yLo[i], r);
        } else {
          yHi[i] = Math.min(yHi[i], r);
        }
      }
    }
    ops += m + n;
    int found = 0;
    for (int j = 0; j < n; j++) {
      if (!colAlive[j]) {
        continue;
      }
      boolean hasLo = lo[j] != Double.NEGATIVE_INFINITY;
      boolean hasHi = hi[j] != Double.POSITIVE_INFINITY;
      if (!hasLo && !hasHi) {
        continue;
      }
      // the range of y a_j over the dual bounds
      double min = 0;
      double max = 0;
      int minInf = 0;
      int maxInf = 0;
      int[] ci = cIdx[j];
      double[] cv = cVal[j];
      ops += cLen[j];
      for (int e = 0; e < cLen[j] && (minInf == 0 || maxInf == 0); e++) {
        int i = ci[e];
        double a = cv[e];
        if (!rowAlive[i] || a == 0) {
          continue;
        }
        double l = a > 0 ? yLo[i] : yHi[i];
        double h = a > 0 ? yHi[i] : yLo[i];
        if (Double.isInfinite(l)) {
          minInf++;
        } else {
          min += a * l;
        }
        if (Double.isInfinite(h)) {
          maxInf++;
        } else {
          max += a * h;
        }
      }
      double c = wcost[j];
      double tol = DOMINATED * (1 + Math.abs(c));
      // d_j = c_j - y a_j: at least c_j - max, at most c_j - min
      if (hasLo && maxInf == 0 && c - max > tol) {
        dominated(j, lo[j]);
        found++;
      } else if (hasHi && minInf == 0 && c - min < -tol) {
        dominated(j, hi[j]);
        found++;
      }
    }
    return found;
  }

  // whether the dual bounds propagate over every column (DUAL_BOUNDS_RULE; off in tests of other
  // rules)
  boolean dualBounds = DUAL_BOUNDS_RULE;

  // whether dependent equations are removed (DEPENDENT_RULE; on in its tests)
  boolean dependent = DEPENDENT_RULE;

  // the columns whose reduced cost moved a dual bound
  private boolean[] dualSource;

  // the bounds of the columns that rows imply, so that the dual bounds take them as free
  private boolean[] freeLo;
  private boolean[] freeHi;
  // per row, the removed bounds among the column bounds that its least (most) activity takes, and
  // the bounds removed through its upper (lower) side
  private int[] freeMinSides;
  private int[] freeMaxSides;
  private int[] freeFromHi;
  private int[] freeFromLo;
  // per column, the row and the side (1: upper, -1: lower) that removed its lower and upper bound
  private int[] freeLoRow;
  private int[] freeHiRow;
  private byte[] freeLoSide;
  private byte[] freeHiSide;

  // dominated columns over propagated dual bounds (Andersen and Andersen, section 3.5; HiGHS
  // keeps the same implied dual bounds): the sides of a row give the sign of its dual, and every
  // column without an upper (lower) bound has a reduced cost c_j - y a_j of at least (most) 0, a
  // linear inequality over the duals whose activity bounds tighten them, in rounds as the bounds
  // of the rows in the primal. Every dual solution lies in the bounds, so a column whose reduced
  // cost they keep away from 0 is at the bound its sign asks for in every optimum, and is fixed
  // there. A pass that fixes nothing charges no work, as in stuffing().
  // The number of columns fixed
  int dualDominatedColumns() {
    long opsBefore = ops;
    if (yLo == null) {
      yLo = new double[m];
      yHi = new double[m];
    }
    if (IMPLIED_FREE_RULE) {
      impliedFree();
    }
    if (dualSource == null) {
      dualSource = new boolean[n];
    }
    Arrays.fill(dualSource, false);
    for (int i = 0; i < m; i++) {
      yLo[i] = rowHi[i] == Double.POSITIVE_INFINITY ? 0 : Double.NEGATIVE_INFINITY;
      yHi[i] = rowLo[i] == Double.NEGATIVE_INFINITY ? 0 : Double.POSITIVE_INFINITY;
    }
    ops += m + n;
    boolean moved = true;
    for (int round = 0; moved && round < DUAL_ROUNDS; round++) {
      moved = false;
      for (int j = 0; j < n; j++) {
        if (colAlive[j] && (noHi(j) || noLo(j))) {
          moved |= propagateDual(j);
        }
      }
    }
    for (int i = 0; i < m; i++) {
      if (rowAlive[i] && yLo[i] > yHi[i]) {
        // no dual solution: the problem has no optimum, and no column is fixed for one
        ops = opsBefore;
        return 0;
      }
    }
    int found = 0;
    boolean sourceFixed = false;
    for (int j = 0; j < n; j++) {
      if (!colAlive[j] || !dualRange(j)) {
        continue;
      }
      double c = wtrue[j];
      double tol = DUAL_DOMINATED * (1 + Math.abs(c) + rangeSize);
      // d_j = c_j - y a_j: at least c_j - max, at most c_j - min
      if (lo[j] != Double.NEGATIVE_INFINITY && !noLo(j) && !rangeMaxInf && c - rangeMax > tol) {
        sourceFixed |= dualSource[j];
        dominated(j, lo[j]);
        found++;
      } else if (hi[j] != Double.POSITIVE_INFINITY
          && !noHi(j)
          && !rangeMinInf
          && c - rangeMin < -tol) {
        sourceFixed |= dualSource[j];
        dominated(j, hi[j]);
        found++;
      }
    }
    // weakly dominated columns (reduced cost of the sign the bound asks for, possibly 0) are fixed
    // at the bound when no dual bound came from them: the problem with the column fixed then has
    // its duals within the bounds as well, and its optimum is one of the problem. A column fixed
    // above whose reduced cost gave a dual bound leaves them for the next pass
    if (DUAL_WEAK_RULE && !sourceFixed) {
      for (int j = 0; j < n; j++) {
        if (!colAlive[j] || dualSource[j] || !dualRange(j)) {
          continue;
        }
        double c = wtrue[j];
        double tol = DUAL_DOMINATED * (1 + Math.abs(c) + rangeSize);
        if (lo[j] != Double.NEGATIVE_INFINITY && !noLo(j) && !rangeMaxInf && c - rangeMax >= -tol) {
          dominated(j, lo[j]);
          found++;
        } else if (hi[j] != Double.POSITIVE_INFINITY
            && !noHi(j)
            && !rangeMinInf
            && c - rangeMin <= tol) {
          dominated(j, hi[j]);
          found++;
        }
      }
    }
    if (found == 0) {
      ops = opsBefore;
    }
    return found;
  }

  // the range of y a_j over the dual bounds, set by dualRange(j)
  private double rangeMin;
  private double rangeMax;
  private boolean rangeMinInf;
  private boolean rangeMaxInf;
  private double rangeSize;

  // sets the range of y a_j over the dual bounds; whether column j has a bound and the range has a
  // finite end
  private boolean dualRange(int j) {
    if (lo[j] == Double.NEGATIVE_INFINITY && hi[j] == Double.POSITIVE_INFINITY) {
      return false;
    }
    ops += cLen[j];
    activity(cIdx[j], cVal[j], cLen[j], rowAlive, yLo, yHi);
    rangeMin = actMin;
    rangeMax = actMax;
    rangeMinInf = actMinInf > 0;
    rangeMaxInf = actMaxInf > 0;
    rangeSize = actSize;
    return !(rangeMinInf && rangeMaxInf);
  }

  // the activity of a linear form over bounds, set by activity(...)
  private double actMin;
  private double actMax;
  private int actMinInf;
  private int actMaxInf;
  private double actSize;

  // sets the least and the most activity of the form with the given entries over the bounds of
  // the live positions, finite parts with the number of infinite terms, and the sum of the
  // magnitudes of the finite terms
  private void activity(
      int[] index, double[] coef, int length, boolean[] alive, double[] lower, double[] upper) {
    double least = 0;
    double most = 0;
    int leastInf = 0;
    int mostInf = 0;
    double total = 0;
    for (int e = 0; e < length; e++) {
      int k = index[e];
      double c = coef[e];
      if (c != 0 && alive[k]) {
        double low = c > 0 ? lower[k] : upper[k];
        double high = c > 0 ? upper[k] : lower[k];
        if (Double.isInfinite(low)) {
          leastInf++;
        } else {
          least += c * low;
          total += Math.abs(c * low);
        }
        if (Double.isInfinite(high)) {
          mostInf++;
        } else {
          most += c * high;
          total += Math.abs(c * high);
        }
      }
    }
    actMin = least;
    actMax = most;
    actMinInf = leastInf;
    actMaxInf = mostInf;
    actSize = total;
  }

  // whether column j has no upper bound, or one the rows imply
  private boolean noHi(int j) {
    return hi[j] == Double.POSITIVE_INFINITY || IMPLIED_FREE_RULE && freeHi[j];
  }

  // whether column j has no lower bound, or one the rows imply
  private boolean noLo(int j) {
    return lo[j] == Double.NEGATIVE_INFINITY || IMPLIED_FREE_RULE && freeLo[j];
  }

  // the column bounds that a row implies from the bounds of its other columns, so that the problem
  // without them has the same solutions (HiGHS isUpperStrictlyImplied: beyond the bound by a margin
  // for a column with more entries, within it for a column singleton). A bound is removed only when
  // the row implies it from bounds that are kept, and no bound removed before is implied from it,
  // so that the problem without all of them has the same solutions too
  private void impliedFree() {
    if (freeLo == null) {
      freeLo = new boolean[n];
      freeHi = new boolean[n];
      freeLoRow = new int[n];
      freeHiRow = new int[n];
      freeLoSide = new byte[n];
      freeHiSide = new byte[n];
      freeMinSides = new int[m];
      freeMaxSides = new int[m];
      freeFromHi = new int[m];
      freeFromLo = new int[m];
    }
    Arrays.fill(freeLo, false);
    Arrays.fill(freeHi, false);
    Arrays.fill(freeLoRow, -1);
    Arrays.fill(freeHiRow, -1);
    Arrays.fill(freeMinSides, 0);
    Arrays.fill(freeMaxSides, 0);
    Arrays.fill(freeFromHi, 0);
    Arrays.fill(freeFromLo, 0);
    ops += n + m;
    for (int i = 0; i < m; i++) {
      if (rowAlive[i] && rowCount[i] >= 2) {
        impliedFree(i);
      }
    }
  }

  // the bounds row i implies, as implyBounds(i)
  private void impliedFree(int i) {
    int[] cols = rIdx[i];
    double[] coefs = rVal[i];
    int len = rLen[i];
    ops += 2L * len;
    activity(cols, coefs, len, colAlive, lo, hi);
    double min = actMin;
    double max = actMax;
    int minInf = actMinInf;
    int maxInf = actMaxInf;
    double size = actSize;
    boolean useHi = rowHi[i] != Double.POSITIVE_INFINITY && minInf <= 1;
    boolean useLo = rowLo[i] != Double.NEGATIVE_INFINITY && maxInf <= 1;
    if (!useHi && !useLo) {
      return;
    }
    double slack =
        SAME
            * (1
                + size
                + Math.abs(rowLo[i] == Double.NEGATIVE_INFINITY ? 0 : rowLo[i])
                + Math.abs(rowHi[i] == Double.POSITIVE_INFINITY ? 0 : rowHi[i]));
    for (int e = 0; e < len; e++) {
      int j = cols[e];
      double a = coefs[e];
      if (a == 0 || !colAlive[j] || Math.abs(a) < SMALL_ENTRY) {
        continue;
      }
      double atMin = a > 0 ? lo[j] : hi[j];
      double atMax = a > 0 ? hi[j] : lo[j];
      // the implied bounds without the rounding allowance, which a column singleton may reach
      // within the margin; a column with more entries must be beyond it with the allowance; the
      // upper bound of x_j comes from the upper side of the row for a > 0
      double restMin = Double.isInfinite(atMin) ? min : min - a * atMin;
      double restMax = Double.isInfinite(atMax) ? max : max - a * atMax;
      double fromHi =
          useHi && (minInf == 0 || Double.isInfinite(atMin))
              ? (rowHi[i] - restMin) / a
              : Double.NaN;
      double fromLo =
          useLo && (maxInf == 0 || Double.isInfinite(atMax))
              ? (rowLo[i] - restMax) / a
              : Double.NaN;
      double newHi = a > 0 ? fromHi : fromLo;
      double newLo = a > 0 ? fromLo : fromHi;
      int hiSide = a > 0 ? 1 : -1;
      boolean singleton = colCount[j] == 1;
      double allowance = singleton ? 0 : slack / Math.abs(a);
      if (!freeHi[j]
          && hi[j] != Double.POSITIVE_INFINITY
          && !Double.isNaN(newHi)
          && (singleton
              ? newHi <= hi[j] + FREE_MARGIN * (1 + Math.abs(hi[j]))
              : newHi + allowance < hi[j] - FREE_MARGIN * (1 + Math.abs(hi[j])))
          && canFree(j, true, i, hiSide, a)) {
        free(j, true, i, hiSide);
      }
      if (!freeLo[j]
          && lo[j] != Double.NEGATIVE_INFINITY
          && !Double.isNaN(newLo)
          && (singleton
              ? newLo >= lo[j] - FREE_MARGIN * (1 + Math.abs(lo[j]))
              : newLo - allowance > lo[j] + FREE_MARGIN * (1 + Math.abs(lo[j])))
          && canFree(j, false, i, -hiSide, a)) {
        free(j, false, i, -hiSide);
      }
    }
  }

  // whether the upper (lower) bound of column j, which row i implies through its side (1: upper),
  // can go: the bounds of the other columns the side takes are all kept, and no bound removed
  // before is implied from this one
  private boolean canFree(int j, boolean upper, int i, int side, double a) {
    // the side takes the least activity of the others for the upper side, the most for the lower
    // side; the bounds of x_j among those removed are not the others'
    boolean ownLoInMin = a > 0;
    if (side > 0) {
      boolean ownFree = ownLoInMin ? freeLo[j] : freeHi[j];
      if (freeMinSides[i] - (ownFree ? 1 : 0) > 0) {
        return false;
      }
    } else {
      boolean ownFree = ownLoInMin ? freeHi[j] : freeLo[j];
      if (freeMaxSides[i] - (ownFree ? 1 : 0) > 0) {
        return false;
      }
    }
    // no bound removed through a row of x_j takes this bound of x_j
    int[] ci = cIdx[j];
    double[] cv = cVal[j];
    ops += cLen[j];
    for (int e = 0; e < cLen[j]; e++) {
      int r = ci[e];
      double b = cv[e];
      if (!rowAlive[r] || b == 0) {
        continue;
      }
      // this bound counts in the least activity of row r: the upper side of r takes it
      boolean inMin = upper ? b < 0 : b > 0;
      int marks = inMin ? freeFromHi[r] : freeFromLo[r];
      int sideWanted = inMin ? 1 : -1;
      if (freeLo[j] && freeLoRow[j] == r && freeLoSide[j] == sideWanted) {
        marks--;
      }
      if (freeHi[j] && freeHiRow[j] == r && freeHiSide[j] == sideWanted) {
        marks--;
      }
      if (marks > 0) {
        return false;
      }
    }
    return true;
  }

  // removes the upper (lower) bound of column j, implied by row i through its side
  private void free(int j, boolean upper, int i, int side) {
    if (upper) {
      freeHi[j] = true;
      freeHiRow[j] = i;
      freeHiSide[j] = (byte) side;
    } else {
      freeLo[j] = true;
      freeLoRow[j] = i;
      freeLoSide[j] = (byte) side;
    }
    if (side > 0) {
      freeFromHi[i]++;
    } else {
      freeFromLo[i]++;
    }
    int[] ci = cIdx[j];
    double[] cv = cVal[j];
    ops += cLen[j];
    for (int e = 0; e < cLen[j]; e++) {
      int r = ci[e];
      double b = cv[e];
      if (b == 0) {
        continue;
      }
      boolean inMin = upper ? b < 0 : b > 0;
      if (inMin) {
        freeMinSides[r]++;
      } else {
        freeMaxSides[r]++;
      }
    }
  }

  // tightens the dual bounds by the sign of the reduced cost of column j: y a_j <= c_j without an
  // upper bound, y a_j >= c_j without a lower bound; whether a bound moved
  private boolean propagateDual(int j) {
    int[] rows = cIdx[j];
    double[] coefs = cVal[j];
    int len = cLen[j];
    ops += 2L * len;
    activity(rows, coefs, len, rowAlive, yLo, yHi);
    double min = actMin;
    double max = actMax;
    int minInf = actMinInf;
    int maxInf = actMaxInf;
    double size = actSize;
    double c = wtrue[j];
    boolean useHi = noHi(j) && minInf <= 1;
    boolean useLo = noLo(j) && maxInf <= 1;
    if (!useHi && !useLo) {
      return false;
    }
    double slack = SAME * (1 + size + Math.abs(c));
    boolean moved = false;
    for (int e = 0; e < len; e++) {
      int i = rows[e];
      double a = coefs[e];
      if (a == 0 || !rowAlive[i] || Math.abs(a) < SMALL_ENTRY) {
        continue;
      }
      double atMin = a > 0 ? yLo[i] : yHi[i];
      double atMax = a > 0 ? yHi[i] : yLo[i];
      // a y_i <= c - (the least of the rest), a y_i >= c - (the most of the rest)
      double restMin = Double.isInfinite(atMin) ? min : min - a * atMin;
      double restMax = Double.isInfinite(atMax) ? max : max - a * atMax;
      double fromHi =
          useHi && (minInf == 0 || Double.isInfinite(atMin))
              ? (c - restMin + slack) / a
              : Double.NaN;
      double fromLo =
          useLo && (maxInf == 0 || Double.isInfinite(atMax))
              ? (c - restMax - slack) / a
              : Double.NaN;
      double newHi = a > 0 ? fromHi : fromLo;
      double newLo = a > 0 ? fromLo : fromHi;
      if (!Double.isNaN(newHi)
          && Math.abs(newHi) < DUAL_HUGE
          && newHi < yHi[i] - DUAL_STEP * (1 + Math.abs(newHi))) {
        yHi[i] = newHi;
        moved = true;
      }
      if (!Double.isNaN(newLo)
          && Math.abs(newLo) < DUAL_HUGE
          && newLo > yLo[i] + DUAL_STEP * (1 + Math.abs(newLo))) {
        yLo[i] = newLo;
        moved = true;
      }
    }
    dualSource[j] |= moved;
    return moved;
  }

  // dependent equations (Andersen and Andersen, section 3.6; HiGHS removeDependentEquations): the
  // equations with their right-hand sides, as the columns of a matrix over the columns of the
  // problem and one row for the right-hand side, are factorized, and an equation left without a
  // pivot is a combination of the others with the same right-hand side, so the problem without it
  // has the same solutions. An equation that is a combination of the others with another
  // right-hand side keeps its pivot (the problem is infeasible and the simplex proves it). The
  // postsolve is that of a dropped row: its dual is 0. A search that removes nothing charges no
  // work, as in stuffing().
  // The number of rows removed
  int dependentEquations() {
    int q = 0;
    long entries = 0;
    for (int i = 0; i < m; i++) {
      if (rowAlive[i] && rowLo[i] == rowHi[i] && rowCount[i] > 0) {
        q++;
        entries += rowCount[i] + 1;
      }
    }
    if (q < 2 || entries > DEPENDENT_ENTRIES) {
      return 0;
    }
    int[] pos = new int[n];
    int k = 0;
    for (int j = 0; j < n; j++) {
      pos[j] = colAlive[j] ? k++ : -1;
    }
    int rhsRow = k;
    int size = Math.max(k + 1, q);
    int[] eq = new int[q];
    int[][] colIdx = new int[size][];
    double[][] colVal = new double[size][];
    int[] colLen = new int[size];
    int c = 0;
    for (int i = 0; i < m; i++) {
      if (!rowAlive[i] || rowLo[i] != rowHi[i] || rowCount[i] == 0) {
        continue;
      }
      int[] idx = rIdx[i];
      double[] val = rVal[i];
      int[] ci = new int[rowCount[i] + 1];
      double[] cv = new double[rowCount[i] + 1];
      int len = 0;
      for (int e = 0; e < rLen[i]; e++) {
        int j = idx[e];
        if (colAlive[j] && val[e] != 0 && len < rowCount[i]) {
          ci[len] = pos[j];
          cv[len++] = val[e];
        }
      }
      if (rowLo[i] != 0) {
        ci[len] = rhsRow;
        cv[len++] = rowLo[i];
      }
      eq[c] = i;
      colIdx[c] = ci;
      colVal[c] = cv;
      colLen[c++] = len;
    }
    for (; c < size; c++) {
      colIdx[c] = new int[0];
      colVal[c] = new double[0];
    }
    BasisLu lu = new BasisLu(size, colIdx, colVal, colLen);
    int found = 0;
    for (int p : lu.replacedPos) {
      if (p < q) {
        record(DEPENDENT_ROW, eq[p], -1);
        removeRow(eq[p]);
        found++;
      }
    }
    if (found > 0) {
      ops += entries + lu.ops + lu.build;
    }
    return found;
  }

  // the dominated column is removed at value v
  private void dominated(int j, double v) {
    fixColumn(j, v);
    kind[records - 1] = DOMINATED_COLUMN;
  }

  // singleton column stuffing (Gamrath, Koch, Martin, Miltenberger and Weninger, "Progress in
  // presolving for mixed integer programming", Mathematical Programming Computation 7 (2015)
  // 367-398, section 4.2; HiGHS singletonColStuffing). In a row with one side, written as
  // a x <= b, a column singleton whose cost asks for the direction that uses up the row (a_j c_j <
  // 0) is a candidate. The candidates are taken from the largest gain per unit of the row, -c_j /
  // a_j: one that fits in the row even with the other columns at their worst and the candidates
  // before it moved all the way is moved all the way; one that the candidates before it, moved all
  // the way, would push past the row even with the other columns at their best stays where it is.
  // The number of columns fixed
  int stuffing() {
    // a pass that fixes nothing charges no work: the work of the LP paces its calls in the search
    // (LinearRelaxation), and an LP the pass leaves as it was is then solved as before (accap
    // instance5 119 -> 126 and evm-super-compilation -f lost under the virtual clock, from a scan
    // that fixed nothing)
    long opsBefore = ops;
    int found = 0;
    for (int i = 0; i < m; i++) {
      boolean hasLo = rowLo[i] != Double.NEGATIVE_INFINITY;
      boolean hasHi = rowHi[i] != Double.POSITIVE_INFINITY;
      if (rowAlive[i] && rowCount[i] >= 2 && hasLo != hasHi) {
        found += stuffRow(i, hasHi ? 1 : -1, hasHi ? rowHi[i] : -rowLo[i]);
      }
    }
    if (found == 0) {
      ops = opsBefore;
    }
    return found;
  }

  private int[] stuffCols = new int[16];
  private double[] stuffKeys = new double[16];

  // stuffing of row i, written as dir * a x <= rhs
  private int stuffRow(int i, int dir, double rhs) {
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    ops += rLen[i];
    double sumLo = 0;
    double sumHi = 0;
    boolean loFinite = true;
    boolean hiFinite = true;
    int count = 0;
    for (int f = 0; f < rLen[i]; f++) {
      int j = idx[f];
      double a = dir * val[f];
      if (!colAlive[j] || a == 0) {
        continue;
      }
      double l = lo[j];
      double h = hi[j];
      double c = wtrue[j];
      if (colCount[j] == 1 && a * c < 0 && Math.abs(a) >= SMALL_ENTRY) {
        // a candidate, counted where it uses the least of the row
        if (a > 0) {
          h = l;
        } else {
          l = h;
        }
        if (count == stuffCols.length) {
          stuffCols = Arrays.copyOf(stuffCols, 2 * count);
          stuffKeys = Arrays.copyOf(stuffKeys, 2 * count);
        }
        stuffCols[count] = f;
        stuffKeys[count++] = c / a;
      }
      double min = a > 0 ? l : h;
      double max = a > 0 ? h : l;
      loFinite &= min != Double.NEGATIVE_INFINITY && min != Double.POSITIVE_INFINITY;
      hiFinite &= max != Double.NEGATIVE_INFINITY && max != Double.POSITIVE_INFINITY;
      if (!loFinite && !hiFinite) {
        return 0;
      }
      if (loFinite) {
        sumLo += a * min;
      }
      if (hiFinite) {
        sumHi += a * max;
      }
    }
    if (count == 0) {
      return 0;
    }
    sortStuffing(count);
    double tol = INFEASIBLE * 0.1;
    int found = 0;
    for (int q = 0; q < count; q++) {
      int f = stuffCols[q];
      int j = idx[f];
      double a = dir * val[f];
      if (lo[j] == Double.NEGATIVE_INFINITY || hi[j] == Double.POSITIVE_INFINITY) {
        break;
      }
      double delta = Math.abs(a) * (hi[j] - lo[j]);
      // the bound the cost asks for, and the other one
      double gain = a > 0 ? hi[j] : lo[j];
      double stay = a > 0 ? lo[j] : hi[j];
      if (hiFinite && delta <= rhs - sumHi + tol) {
        stuffed(j, gain);
        found++;
      } else if (loFinite && delta <= sumLo - rhs + tol) {
        stuffed(j, stay);
        found++;
      }
      sumLo += delta;
      sumHi += delta;
    }
    return found;
  }

  // the first count candidates in stuffCols ordered by stuffKeys, the most negative first
  private void sortStuffing(int count) {
    if (count > 32) {
      Integer[] order = new Integer[count];
      for (int q = 0; q < count; q++) {
        order[q] = q;
      }
      double[] keys = stuffKeys;
      Arrays.sort(order, (p, q) -> Double.compare(keys[p], keys[q]));
      int[] cols = new int[count];
      double[] sorted = new double[count];
      for (int q = 0; q < count; q++) {
        cols[q] = stuffCols[order[q]];
        sorted[q] = keys[order[q]];
      }
      System.arraycopy(cols, 0, stuffCols, 0, count);
      System.arraycopy(sorted, 0, stuffKeys, 0, count);
      ops += count * 8L;
      return;
    }
    for (int q = 1; q < count; q++) {
      int f = stuffCols[q];
      double key = stuffKeys[q];
      int r = q - 1;
      while (r >= 0 && stuffKeys[r] > key) {
        stuffCols[r + 1] = stuffCols[r];
        stuffKeys[r + 1] = stuffKeys[r];
        r--;
      }
      stuffCols[r + 1] = f;
      stuffKeys[r + 1] = key;
    }
  }

  // the bounds that single rows imply on the columns, and the rows they come from (-1: none)
  private double[] implLo;
  private double[] implHi;
  private int[] implLoRow;
  private int[] implHiRow;

  // redundant rows over implied bounds (Andersen and Andersen, section 3.3, with the column bounds
  // that other rows imply, as HiGHS keeps them): each row bounds its columns from the bounds of its
  // other columns, one step, and a row whose activity stays within its bounds over the column
  // bounds
  // and the bounds other live rows imply goes. A removed row's implied bounds are not used after it
  // goes, so every removed row is implied by rows that are kept, or removed later and so implied by
  // kept ones in turn. The column bounds stay as they are, so the postsolve is that of a dropped
  // row.
  // The number of rows removed
  int impliedRows() {
    // a pass that removes nothing charges no work, as in stuffing()
    long opsBefore = ops;
    if (implLo == null) {
      implLo = new double[n];
      implHi = new double[n];
      implLoRow = new int[n];
      implHiRow = new int[n];
    }
    Arrays.fill(implLo, Double.NEGATIVE_INFINITY);
    Arrays.fill(implHi, Double.POSITIVE_INFINITY);
    Arrays.fill(implLoRow, -1);
    Arrays.fill(implHiRow, -1);
    boolean any = false;
    for (int i = 0; i < m; i++) {
      if (rowAlive[i] && rowCount[i] >= 2) {
        any |= implyBounds(i);
      }
    }
    if (!any) {
      ops = opsBefore;
      return 0;
    }
    int found = 0;
    for (int i = 0; i < m; i++) {
      if (rowAlive[i] && rowCount[i] >= 2 && impliedRedundant(i)) {
        record(IMPLIED_ROW, i, -1);
        removeRow(i);
        int[] idx = rIdx[i];
        for (int e = 0; e < rLen[i]; e++) {
          int j = idx[e];
          if (implLoRow[j] == i) {
            implLoRow[j] = -1;
            implLo[j] = Double.NEGATIVE_INFINITY;
          }
          if (implHiRow[j] == i) {
            implHiRow[j] = -1;
            implHi[j] = Double.POSITIVE_INFINITY;
          }
        }
        found++;
      }
    }
    if (found == 0) {
      ops = opsBefore;
    }
    return found;
  }

  // the bounds row i implies on its columns from the bounds of the others; whether one is tighter
  // than a column bound
  private boolean implyBounds(int i) {
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    int len = rLen[i];
    ops += 2L * len;
    double min = 0;
    double max = 0;
    int minInf = 0;
    int maxInf = 0;
    double size = 0;
    for (int e = 0; e < len; e++) {
      int j = idx[e];
      double a = val[e];
      if (!colAlive[j] || a == 0) {
        continue;
      }
      double l = a > 0 ? lo[j] : hi[j];
      double h = a > 0 ? hi[j] : lo[j];
      if (Double.isInfinite(l)) {
        minInf++;
      } else {
        min += a * l;
        size += Math.abs(a * l);
      }
      if (Double.isInfinite(h)) {
        maxInf++;
      } else {
        max += a * h;
        size += Math.abs(a * h);
      }
    }
    boolean useHi = rowHi[i] != Double.POSITIVE_INFINITY && minInf <= 1;
    boolean useLo = rowLo[i] != Double.NEGATIVE_INFINITY && maxInf <= 1;
    if (!useHi && !useLo) {
      return false;
    }
    // a bound is loosened by the rounding error of the sums it comes from
    double slack =
        SAME
            * (1
                + size
                + Math.abs(rowLo[i] == Double.NEGATIVE_INFINITY ? 0 : rowLo[i])
                + Math.abs(rowHi[i] == Double.POSITIVE_INFINITY ? 0 : rowHi[i]));
    boolean tighter = false;
    for (int e = 0; e < len; e++) {
      int j = idx[e];
      double a = val[e];
      if (!colAlive[j] || a == 0 || Math.abs(a) < SMALL_ENTRY) {
        continue;
      }
      double l = a > 0 ? lo[j] : hi[j];
      double h = a > 0 ? hi[j] : lo[j];
      // a x_j <= rowHi - (the least of the rest), a x_j >= rowLo - (the most of the rest)
      double up = Double.NaN;
      double down = Double.NaN;
      if (useHi && (minInf == 0 || Double.isInfinite(l))) {
        up = (rowHi[i] - (Double.isInfinite(l) ? min : min - a * l) + slack) / a;
      }
      if (useLo && (maxInf == 0 || Double.isInfinite(h))) {
        down = (rowLo[i] - (Double.isInfinite(h) ? max : max - a * h) - slack) / a;
      }
      double newHi = a > 0 ? up : down;
      double newLo = a > 0 ? down : up;
      if (!Double.isNaN(newHi) && newHi < implHi[j] && newHi < hi[j]) {
        implHi[j] = newHi;
        implHiRow[j] = i;
        tighter = true;
      }
      if (!Double.isNaN(newLo) && newLo > implLo[j] && newLo > lo[j]) {
        implLo[j] = newLo;
        implLoRow[j] = i;
        tighter = true;
      }
    }
    return tighter;
  }

  // whether the activity of row i stays within its bounds over the column bounds tightened by the
  // bounds the other rows imply
  private boolean impliedRedundant(int i) {
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    int len = rLen[i];
    ops += len;
    boolean needLo = rowLo[i] != Double.NEGATIVE_INFINITY;
    boolean needHi = rowHi[i] != Double.POSITIVE_INFINITY;
    double min = 0;
    double max = 0;
    for (int e = 0; e < len; e++) {
      int j = idx[e];
      double a = val[e];
      if (!colAlive[j] || a == 0) {
        continue;
      }
      double cl = implLoRow[j] >= 0 && implLoRow[j] != i ? Math.max(lo[j], implLo[j]) : lo[j];
      double ch = implHiRow[j] >= 0 && implHiRow[j] != i ? Math.min(hi[j], implHi[j]) : hi[j];
      double l = a > 0 ? cl : ch;
      double h = a > 0 ? ch : cl;
      if (needLo) {
        if (Double.isInfinite(l)) {
          return false;
        }
        min += a * l;
      }
      if (needHi) {
        if (Double.isInfinite(h)) {
          return false;
        }
        max += a * h;
      }
    }
    return (!needLo || min >= rowLo[i] - SAME * (1 + Math.abs(rowLo[i])))
        && (!needHi || max <= rowHi[i] + SAME * (1 + Math.abs(rowHi[i])));
  }

  // the stuffed column is removed at value v
  private void stuffed(int j, double v) {
    fixColumn(j, v);
    kind[records - 1] = STUFFED_COLUMN;
  }

  /**
   * Returns the work of the presolve, in the units of {@link RevisedDualSimplex#work()}.
   *
   * @return the work
   */
  long ops() {
    return ops;
  }

  int rowsLeft() {
    return rowsLeft;
  }

  int columnsLeft() {
    return colsLeft;
  }

  /**
   * Returns how many reductions of each kind were made: rows dropped, singleton rows, columns
   * fixed, free columns, doubletons, parallel rows, parallel columns, forcing rows, dominated
   * columns, aggregated columns, stuffed columns, rows redundant over implied bounds.
   *
   * @return the counts
   */
  int[] counts() {
    int[] c = new int[13];
    for (int t = 0; t < records; t++) {
      c[kind[t]]++;
    }
    return c;
  }

  private static final String[] KIND_NAMES = {
    "droprow",
    "singletonrow",
    "fixcol",
    "freecol",
    "doubleton",
    "parallelrow",
    "parallelcol",
    "forcingrow",
    "dominatedcol",
    "aggregatedcol",
    "stuffedcol",
    "impliedrow",
    "dependentrow"
  };

  // writes the reductions to the trace (org.jacop.jalp.trace)
  void trace() {
    for (int t = 0; t < records; t++) {
      Trace.reduction(KIND_NAMES[kind[t]], recRow[t], recCol[t], recOther[t]);
    }
  }

  // 1 when the row was reduced, 0 when not, -1 when its bounds cannot hold
  private int reduceRow(int i) {
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    int len = rLen[i];
    ops += len;
    if (rowCount[i] == 0) {
      if (rowLo[i] > INFEASIBLE || rowHi[i] < -INFEASIBLE) {
        return -1;
      }
      dropRow(i);
      return 1;
    }
    if (rowCount[i] == 1) {
      int e = 0;
      while (!colAlive[idx[e]] || val[e] == 0) {
        e++;
      }
      if (Math.abs(val[e]) >= SMALL_ENTRY) {
        return singleton(i, idx[e], val[e]);
      }
    }
    // the activity bounds of the row over the column bounds, with the infinite terms counted
    double min = 0;
    double max = 0;
    int minInf = 0;
    int maxInf = 0;
    for (int e = 0; e < len; e++) {
      int j = idx[e];
      double a = val[e];
      if (!colAlive[j] || a == 0) {
        continue;
      }
      double l = a > 0 ? lo[j] : hi[j];
      double h = a > 0 ? hi[j] : lo[j];
      if (Double.isInfinite(l)) {
        minInf++;
      } else {
        min += a * l;
      }
      if (Double.isInfinite(h)) {
        maxInf++;
      } else {
        max += a * h;
      }
    }
    if (minInf == 0 && min > rowHi[i] + INFEASIBLE * (1 + Math.abs(rowHi[i]))
        || maxInf == 0 && max < rowLo[i] - INFEASIBLE * (1 + Math.abs(rowLo[i]))) {
      return -1;
    }
    boolean loHolds =
        rowLo[i] == Double.NEGATIVE_INFINITY
            || minInf == 0 && min >= rowLo[i] - SAME * (1 + Math.abs(rowLo[i]));
    boolean hiHolds =
        rowHi[i] == Double.POSITIVE_INFINITY
            || maxInf == 0 && max <= rowHi[i] + SAME * (1 + Math.abs(rowHi[i]));
    if (loHolds && hiHolds) {
      dropRow(i);
      return 1;
    }
    if (FORCING_RULE) {
      if (minInf == 0
          && rowHi[i] != Double.POSITIVE_INFINITY
          && min >= rowHi[i] - SAME * (1 + Math.abs(rowHi[i]))) {
        return forcing(i, true);
      }
      if (maxInf == 0
          && rowLo[i] != Double.NEGATIVE_INFINITY
          && max <= rowLo[i] + SAME * (1 + Math.abs(rowLo[i]))) {
        return forcing(i, false);
      }
    }
    int r = 0;
    if (loHolds && rowLo[i] != Double.NEGATIVE_INFINITY) {
      rowLo[i] = Double.NEGATIVE_INFINITY;
      relaxed = true;
      r = 1;
    }
    if (hiHolds && rowHi[i] != Double.POSITIVE_INFINITY) {
      rowHi[i] = Double.POSITIVE_INFINITY;
      relaxed = true;
      r = 1;
    }
    if (rowCount[i] == 2 && rowLo[i] == rowHi[i]) {
      return doubleton(i);
    }
    return r;
  }

  // a forcing row (Andersen and Andersen, section 3.2): its activity can reach its upper bound
  // only with every column at the bound that gives the minimum (atMin), or its lower bound only
  // with every column at the bound that gives the maximum; the columns are fixed there and the row
  // goes
  private int forcing(int i, boolean atMin) {
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    int count = rowCount[i];
    int[] fc = new int[count];
    double[] fv = new double[count];
    double[] fcost = new double[count];
    int[] flen = new int[count];
    int c = 0;
    for (int e = 0; e < rLen[i]; e++) {
      int j = idx[e];
      if (colAlive[j] && val[e] != 0) {
        fc[c] = j;
        fv[c] = val[e];
        fcost[c] = wcost[j];
        flen[c++] = logLen[j];
      }
    }
    if (forcingRows == forcingCols.length) {
      int cap = forcingRows * 2;
      forcingCols = Arrays.copyOf(forcingCols, cap);
      forcingVals = Arrays.copyOf(forcingVals, cap);
      forcingCosts = Arrays.copyOf(forcingCosts, cap);
      forcingLens = Arrays.copyOf(forcingLens, cap);
    }
    forcingCols[forcingRows] = Arrays.copyOf(fc, c);
    forcingVals[forcingRows] = Arrays.copyOf(fv, c);
    forcingCosts[forcingRows] = Arrays.copyOf(fcost, c);
    forcingLens[forcingRows] = Arrays.copyOf(flen, c);
    // recorded before the columns, so that the postsolve sees their fixings first
    int t = record(FORCING_ROW, i, -1);
    recOther[t] = forcingRows++;
    recFlag[t] = (byte) (atMin ? 1 : 0);
    for (int q = 0; q < c; q++) {
      int j = fc[q];
      fixColumn(j, fv[q] > 0 == atMin ? lo[j] : hi[j]);
    }
    removeRow(i);
    return 1;
  }

  // the row of one column a x in [L, U] becomes bounds of the column
  private int singleton(int i, int j, double a) {
    double l = a > 0 ? rowLo[i] / a : rowHi[i] / a;
    double h = a > 0 ? rowHi[i] / a : rowLo[i] / a;
    byte tight = 0;
    epoch++;
    if (raises(l, lo[j])) {
      lo[j] = l;
      tight |= 1;
    }
    if (lowers(h, hi[j])) {
      hi[j] = h;
      tight |= 2;
    }
    if (lo[j] > hi[j]) {
      if (lo[j] > hi[j] + INFEASIBLE * (1 + Math.abs(hi[j]))) {
        return -1;
      }
      // within the tolerance: one value, the bound the row set
      if ((tight & 1) != 0) {
        hi[j] = lo[j];
      } else {
        lo[j] = hi[j];
      }
    }
    int t = record(SINGLETON, i, j);
    recNum[0][t] = a;
    recNum[1][t] = rowLo[i];
    recNum[2][t] = rowHi[i];
    recNum[3][t] = wcost[j];
    recFlag[t] = tight;
    recLenA[t] = logLen[j];
    removeRow(i);
    return 1;
  }

  // 1 when the column was removed, 0 when not
  private int reduceColumn(int j) {
    ops += cLen[j];
    if (lo[j] == hi[j]
        || !Double.isInfinite(lo[j])
            && !Double.isInfinite(hi[j])
            && hi[j] - lo[j] <= SAME * (1 + Math.abs(lo[j]))) {
      fixColumn(j, lo[j]);
      return 1;
    }
    // dual fixing: lowering the column keeps every row feasible (its entries meet only rows with no
    // lower bound when positive, no upper bound when negative), and the cost asks for it; a column
    // without cost may go either way, whatever the sign of its perturbation
    double c = wtrue[j];
    boolean down = c >= 0;
    boolean up = c <= 0;
    int[] ci = cIdx[j];
    double[] cv = cVal[j];
    for (int e = 0; e < cLen[j] && (down || up); e++) {
      int i = ci[e];
      double a = cv[e];
      if (!rowAlive[i] || a == 0) {
        continue;
      }
      boolean noLo = rowLo[i] == Double.NEGATIVE_INFINITY;
      boolean noHi = rowHi[i] == Double.POSITIVE_INFINITY;
      if (a > 0 ? !noLo : !noHi) {
        down = false;
      }
      if (a > 0 ? !noHi : !noLo) {
        up = false;
      }
    }
    boolean canDown = down && lo[j] != Double.NEGATIVE_INFINITY;
    boolean canUp = up && hi[j] != Double.POSITIVE_INFINITY;
    if (canDown && (!canUp || wcost[j] >= 0)) {
      if (wcost[j] < 0) {
        flipPerturbation(j, c);
      }
      fixColumn(j, lo[j]);
      return 1;
    }
    if (canUp) {
      if (wcost[j] > 0) {
        flipPerturbation(j, c);
      }
      fixColumn(j, hi[j]);
      return 1;
    }
    if (colCount[j] == 1) {
      return freeColumn(j);
    }
    return 0;
  }

  // the perturbation of a column without cost changes sign, here and in the simplex
  private void flipPerturbation(int j, double c) {
    double delta = 2 * (c - wcost[j]);
    wcost[j] += delta;
    cost[j] += delta;
  }

  // the entry of the only row of column k
  private int onlyEntry(int k) {
    int e = 0;
    while (!rowAlive[cIdx[k][e]] || cVal[k][e] == 0) {
      e++;
    }
    return e;
  }

  // a column in one row only, whose bounds that row implies (an implied free column singleton):
  // the row fixes it, so both go and its cost moves onto the other columns of the row; an
  // inequality row is held at the bound the cost of the column pushes it to
  private int freeColumn(int k) {
    int e = onlyEntry(k);
    int i = cIdx[k][e];
    double a = cVal[k][e];
    if (Math.abs(a) < SMALL_ENTRY) {
      return 0;
    }
    // with x_k = (s - rest) / a the slack costs c_k / a: it ends at the bound that lowers the
    // objective
    double ratio = wcost[k] / a;
    boolean slackUpper;
    double b;
    if (rowLo[i] == rowHi[i]) {
      b = rowLo[i];
      slackUpper = false;
    } else if (ratio > 0 && rowLo[i] != Double.NEGATIVE_INFINITY) {
      b = rowLo[i];
      slackUpper = false;
    } else if (ratio < 0 && rowHi[i] != Double.POSITIVE_INFINITY) {
      b = rowHi[i];
      slackUpper = true;
    } else {
      return 0;
    }
    if (!impliedFreeFiltered(i, k, a, b)) {
      return TIGHT_RULE ? tightRow(i, k, a, b) : 0;
    }
    int t = record(FREE_COLUMN, i, k);
    recNum[0][t] = a;
    recNum[3][t] = ratio;
    recFlag[t] = (byte) (slackUpper ? 2 : 0);
    double tr = wtrue[k] / a;
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    for (int f = 0; f < rLen[i]; f++) {
      int j = idx[f];
      if (j != k && colAlive[j] && val[f] != 0) {
        wcost[j] -= ratio * val[f];
        wtrue[j] -= tr * val[f];
      }
    }
    colAlive[k] = false;
    colsLeft--;
    epoch++;
    removeRow(i);
    return 1;
  }

  /**
   * A column singleton x_k of inequality row i whose cost pushes it to a bound that the row at b
   * implies: without that bound, which never binds, x_k has one finite bound left and bounds the
   * dual of its row strictly away from 0 (Andersen and Andersen, section 3.5: the dual bounds of
   * column singletons with one infinite bound), so the row is at b in every optimum. The row
   * becomes the equation at b and the implied bound of x_k goes; with one other column the row is
   * then a doubleton equation and x_k is substituted (thor50dday: x_e in -49 x_e + f_e <= 0 with
   * cost on x_e, 53,130 such rows). Only rows with one other column are taken, so that no equation
   * stays behind.
   *
   * @return 1 when the row was changed, 0 when not
   */
  private int tightRow(int i, int k, double a, double b) {
    if (rowCount[i] != 2 || rowLo[i] == rowHi[i]) {
      return 0;
    }
    double c = wtrue[k];
    if (c == 0 || c > 0 != wcost[k] > 0) {
      return 0;
    }
    // the cost lowers x_k (c > 0) or raises it; that bound must be implied by the row at b
    boolean down = wcost[k] > 0;
    double keepLo = lo[k];
    double keepHi = hi[k];
    if (down) {
      hi[k] = Double.POSITIVE_INFINITY;
    } else {
      lo[k] = Double.NEGATIVE_INFINITY;
    }
    boolean implied = impliedFree(i, k, a, b);
    hi[k] = keepHi;
    lo[k] = keepLo;
    if (!implied) {
      return 0;
    }
    if (down) {
      lo[k] = Double.NEGATIVE_INFINITY;
    } else {
      hi[k] = Double.POSITIVE_INFINITY;
    }
    epoch++;
    rowLo[i] = b;
    rowHi[i] = b;
    relaxed = true;
    tightRows++;
    return 1;
  }

  // impliedFree, first tested on the activity of row i without its term a x_k, which is kept from
  // one call to the next while nothing changes: the column singletons of a row of n columns take n
  // steps instead of n^2. Only a test that fails by more than the rounding error of the activity
  // is taken; any other is decided by impliedFree, so the answers are those of impliedFree.
  private boolean impliedFreeFiltered(int i, int k, double a, double b) {
    if (rLen[i] < ACTIVITY_LENGTH) {
      return impliedFree(i, k, a, b);
    }
    if (activityEpoch == null) {
      activityEpoch = new long[m];
      Arrays.fill(activityEpoch, -1);
      activityMin = new double[m];
      activityMax = new double[m];
      activityMinInf = new int[m];
      activityMaxInf = new int[m];
      activityMagnitude = new double[m];
    }
    if (activityEpoch[i] != epoch) {
      activity(i);
    }
    double min = activityMin[i];
    double max = activityMax[i];
    int minInf = activityMinInf[i];
    int maxInf = activityMaxInf[i];
    double l = a > 0 ? lo[k] : hi[k];
    double h = a > 0 ? hi[k] : lo[k];
    if (Double.isInfinite(l)) {
      minInf--;
    } else {
      min -= a * l;
    }
    if (Double.isInfinite(h)) {
      maxInf--;
    } else {
      max -= a * h;
    }
    // the rounding error of the sums, with room for n terms and the subtraction
    double error = 1e-9 * (activityMagnitude[i] + Math.abs(b) + 1) / Math.abs(a);
    double kLo;
    double kHi;
    if (a > 0) {
      kLo = maxInf > 0 ? Double.NEGATIVE_INFINITY : (b - max) / a;
      kHi = minInf > 0 ? Double.POSITIVE_INFINITY : (b - min) / a;
    } else {
      kLo = minInf > 0 ? Double.NEGATIVE_INFINITY : (b - min) / a;
      kHi = maxInf > 0 ? Double.POSITIVE_INFINITY : (b - max) / a;
    }
    boolean lowFails =
        lo[k] != Double.NEGATIVE_INFINITY && kLo < lo[k] - SAME * (1 + Math.abs(lo[k])) - error;
    boolean highFails =
        hi[k] != Double.POSITIVE_INFINITY && kHi > hi[k] + SAME * (1 + Math.abs(hi[k])) + error;
    if (lowFails || highFails) {
      return false;
    }
    return impliedFree(i, k, a, b);
  }

  // the activity of row i over its live entries, for impliedFreeFiltered
  private void activity(int i) {
    double min = 0;
    double max = 0;
    double magnitude = 0;
    int minInf = 0;
    int maxInf = 0;
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    ops += rLen[i];
    for (int f = 0; f < rLen[i]; f++) {
      int j = idx[f];
      double v = val[f];
      if (!colAlive[j] || v == 0) {
        continue;
      }
      double l = v > 0 ? lo[j] : hi[j];
      double h = v > 0 ? hi[j] : lo[j];
      if (Double.isInfinite(l)) {
        minInf++;
      } else {
        min += v * l;
        magnitude += Math.abs(v * l);
      }
      if (Double.isInfinite(h)) {
        maxInf++;
      } else {
        max += v * h;
        magnitude += Math.abs(v * h);
      }
    }
    activityMin[i] = min;
    activityMax[i] = max;
    activityMinInf[i] = minInf;
    activityMaxInf[i] = maxInf;
    activityMagnitude[i] = magnitude;
    activityEpoch[i] = epoch;
  }

  // whether x_k = (b - rest) / a stays within the bounds of x_k for every value of the rest of row
  // i
  private boolean impliedFree(int i, int k, double a, double b) {
    impliedBounds(i, k, a, b, b);
    return (lo[k] == Double.NEGATIVE_INFINITY || impliedLo >= lo[k] - SAME * (1 + Math.abs(lo[k])))
        && (hi[k] == Double.POSITIVE_INFINITY || impliedHi <= hi[k] + SAME * (1 + Math.abs(hi[k])));
  }

  // the bounds of x_k that row i, L <= a x_k + rest <= U, implies over the bounds of the rest, in
  // impliedLo and impliedHi (infinite when the row does not bound x_k on that side)
  private double impliedLo;
  private double impliedHi;

  private void impliedBounds(int i, int k, double a, double rowL, double rowU) {
    double min = 0;
    double max = 0;
    int minInf = 0;
    int maxInf = 0;
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    ops += rLen[i];
    for (int f = 0; f < rLen[i]; f++) {
      int j = idx[f];
      double v = val[f];
      if (j == k || !colAlive[j] || v == 0) {
        continue;
      }
      double l = v > 0 ? lo[j] : hi[j];
      double h = v > 0 ? hi[j] : lo[j];
      if (Double.isInfinite(l)) {
        minInf++;
      } else {
        min += v * l;
      }
      if (Double.isInfinite(h)) {
        maxInf++;
      } else {
        max += v * h;
      }
    }
    // a x_k >= L - max(rest) and a x_k <= U - min(rest)
    double fromL = maxInf > 0 || rowL == Double.NEGATIVE_INFINITY ? Double.NaN : (rowL - max) / a;
    double fromU = minInf > 0 || rowU == Double.POSITIVE_INFINITY ? Double.NaN : (rowU - min) / a;
    double l = a > 0 ? fromL : fromU;
    double h = a > 0 ? fromU : fromL;
    impliedLo = Double.isNaN(l) ? Double.NEGATIVE_INFINITY : l;
    impliedHi = Double.isNaN(h) ? Double.POSITIVE_INFINITY : h;
  }

  /**
   * Aggregation (free column substitution, Andersen and Andersen, section 3.3, and the aggregator
   * of HiGHS): in an equation a x = b of three or more columns, a column x_k whose bounds the
   * equation implies is x_k = (b - sum_{j != k} a_j x_j) / a_k; that is substituted into its other
   * rows, its cost moves onto the other columns of the equation, and the equation and x_k go. The
   * reduced problem has a row and a column fewer and the entries the substitution adds. Only short
   * equations and columns are taken, with a pivot not much smaller than the other entries of its
   * equation and column, and the fill is bounded per substitution and in all. The postsolve makes
   * x_k basic and the slack of the equation nonbasic, with the dual that makes the reduced cost of
   * x_k 0 (as for a doubleton). With HiGHS's trace on app1-2 (MIPLIB 2017): 13,294 such columns in
   * rows of 6 entries and columns of 4, which JaLP left in the problem.
   *
   * @return the number of columns substituted
   */
  private int aggregate() {
    int found = 0;
    for (int i = 0; i < m; i++) {
      if (!rowAlive[i]
          || rowLo[i] != rowHi[i]
          || rowCount[i] < 3
          || rowCount[i] > AGGREGATE_ROW
          || aggregateFill > AGGREGATE_GROWTH * givenEntries) {
        continue;
      }
      int[] idx = rIdx[i];
      double[] val = rVal[i];
      double rowMax = 0;
      for (int e = 0; e < rLen[i]; e++) {
        if (colAlive[idx[e]]) {
          rowMax = Math.max(rowMax, Math.abs(val[e]));
        }
      }
      // the column with the fewest entries among those the equation implies free
      int best = -1;
      double bestA = 0;
      for (int e = 0; e < rLen[i]; e++) {
        int k = idx[e];
        double a = val[e];
        if (!colAlive[k]
            || a == 0
            || colCount[k] < 2
            || colCount[k] > AGGREGATE_COLUMN
            || Math.abs(a) < Math.max(SMALL_ENTRY, AGGREGATE_PIVOT * rowMax)
            || best >= 0 && colCount[k] >= colCount[best]) {
          continue;
        }
        if ((rowCount[i] - 1) * (colCount[k] - 1) - (rowCount[i] + colCount[k] - 1) > AGGREGATE_FILL
            || !pivotInColumn(k, a)
            || !impliedFree(i, k, a, rowLo[i]) && !(AGGREGATE_ANY_ROW && impliedByRows(k))) {
          continue;
        }
        best = k;
        bestA = a;
      }
      if (best >= 0) {
        substitute(i, best, bestA);
        found++;
      }
    }
    return found;
  }

  // whether each finite bound of column k is implied by one of its rows over the bounds of the
  // other columns (the implied free columns of HiGHS's presolve, whose bounds may come from rows
  // other than the one the column is substituted from; netlib afiro: 11 columns against 2)
  private boolean impliedByRows(int k) {
    boolean needLo = lo[k] != Double.NEGATIVE_INFINITY;
    boolean needHi = hi[k] != Double.POSITIVE_INFINITY;
    int[] ci = cIdx[k];
    double[] cv = cVal[k];
    for (int e = 0; e < cLen[k] && (needLo || needHi); e++) {
      int r = ci[e];
      if (!rowAlive[r] || cv[e] == 0) {
        continue;
      }
      impliedBounds(r, k, cv[e], rowLo[r], rowHi[r]);
      needLo &= impliedLo < lo[k] - SAME * (1 + Math.abs(lo[k]));
      needHi &= impliedHi > hi[k] + SAME * (1 + Math.abs(hi[k]));
    }
    return !needLo && !needHi;
  }

  // whether the entry a of column k is at least AGGREGATE_PIVOT of its largest live entry
  private boolean pivotInColumn(int k, double a) {
    int[] ci = cIdx[k];
    double[] cv = cVal[k];
    ops += cLen[k];
    for (int e = 0; e < cLen[k]; e++) {
      if (rowAlive[ci[e]] && Math.abs(a) < AGGREGATE_PIVOT * Math.abs(cv[e])) {
        return false;
      }
    }
    return true;
  }

  // x_k = (b - rest of equation i) / a substituted into the other rows of x_k; the equation and
  // x_k go
  private void substitute(int i, int k, double a) {
    double b = rowLo[i];
    int t = record(AGGREGATED_COLUMN, i, k);
    recNum[0][t] = a;
    recNum[3][t] = wcost[k];
    recLenA[t] = logLen[k];
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    int len = rLen[i];
    // the equation's entries as they are now: the substitutions below may grow the other rows only
    int[] eqCols = new int[rowCount[i]];
    double[] eqVals = new double[rowCount[i]];
    int eqLen = 0;
    double ratio = wcost[k] / a;
    double tr = wtrue[k] / a;
    for (int f = 0; f < len; f++) {
      int j = idx[f];
      if (j != k && colAlive[j] && val[f] != 0) {
        eqCols[eqLen] = j;
        eqVals[eqLen++] = val[f];
        wcost[j] -= ratio * val[f];
        wtrue[j] -= tr * val[f];
      }
    }
    removeRow(i);
    colAlive[k] = false;
    colsLeft--;
    epoch++;
    int[] ci = cIdx[k];
    double[] cv = cVal[k];
    int cl = cLen[k];
    ops += cl;
    for (int e = 0; e < cl; e++) {
      int r = ci[e];
      double ar = cv[e];
      if (!rowAlive[r] || ar == 0) {
        continue;
      }
      rowCount[r]--;
      // a_r x_k = a_r (b - rest) / a
      double shift = ar * b / a;
      if (shift != 0) {
        rowLo[r] -= shift;
        rowHi[r] -= shift;
      }
      int before = rowCount[r];
      for (int f = 0; f < eqLen; f++) {
        addEntry(r, eqCols[f], -ar * eqVals[f] / a);
      }
      aggregateFill += Math.max(0, rowCount[r] - before);
    }
  }

  // an equation a_j x_j + a_k x_k = b: x_k = (b - a_j x_j) / a_k is substituted into the other rows
  // of x_k, its bounds become bounds of x_j, and the row and x_k go
  private int doubleton(int i) {
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    int e1 = -1;
    int e2 = -1;
    for (int e = 0; e < rLen[i]; e++) {
      if (colAlive[idx[e]] && val[e] != 0) {
        if (e1 < 0) {
          e1 = e;
        } else {
          e2 = e;
        }
      }
    }
    int p = idx[e1];
    int q = idx[e2];
    double ap = val[e1];
    double aq = val[e2];
    // the column substituted: the shorter one, unless its entry is much the smaller
    int k = colCount[q] < colCount[p] ? q : p;
    int j = k == p ? q : p;
    double ak = k == p ? ap : aq;
    double aj = k == p ? aq : ap;
    if (Math.abs(aj) > DOUBLETON_RATIO * Math.abs(ak)) {
      int s = k;
      k = j;
      j = s;
      double v = ak;
      ak = aj;
      aj = v;
    }
    if (Math.abs(ak) < SMALL_ENTRY
        || Math.abs(aj) < SMALL_ENTRY
        || Math.abs(aj) > DOUBLETON_RATIO * Math.abs(ak)) {
      return 0;
    }
    double b = rowLo[i];
    // the range of x_j = (b - a_k x_k) / a_j over the bounds of x_k
    double r = ak / aj;
    double fromLo =
        lo[k] == Double.NEGATIVE_INFINITY
            ? (r > 0 ? 1 : -1) * Double.POSITIVE_INFINITY
            : (b - ak * lo[k]) / aj;
    double fromHi =
        hi[k] == Double.POSITIVE_INFINITY
            ? (r > 0 ? -1 : 1) * Double.POSITIVE_INFINITY
            : (b - ak * hi[k]) / aj;
    double jl = Math.min(fromLo, fromHi);
    double jh = Math.max(fromLo, fromHi);
    byte tight = 0;
    double newLo = lo[j];
    double newHi = hi[j];
    if (raises(jl, newLo)) {
      newLo = jl;
      tight |= 1;
    }
    if (lowers(jh, newHi)) {
      newHi = jh;
      tight |= 2;
    }
    if (newLo > newHi) {
      if (newLo > newHi + INFEASIBLE * (1 + Math.abs(newHi))) {
        return -1;
      }
      if ((tight & 1) != 0) {
        newHi = newLo;
      } else {
        newLo = newHi;
      }
    }
    int t = record(DOUBLETON, i, k);
    recOther[t] = j;
    recNum[0][t] = ak;
    recNum[1][t] = aj;
    recNum[2][t] = b;
    recNum[3][t] = wcost[k];
    recNum[4][t] = wcost[j];
    recNum[5][t] = lo[k];
    recNum[6][t] = hi[k];
    // the bounds x_j has after the substitution
    recNum[7][t] = newLo;
    recNum[8][t] = newHi;
    recFlag[t] = tight;
    recLenA[t] = logLen[k];
    recLenB[t] = logLen[j];
    lo[j] = newLo;
    hi[j] = newHi;
    epoch++;
    // the cost of x_k onto x_j
    wcost[j] -= wcost[k] * aj / ak;
    wtrue[j] -= wtrue[k] * aj / ak;
    removeRow(i);
    colAlive[k] = false;
    colsLeft--;
    int[] ci = cIdx[k];
    double[] cv = cVal[k];
    for (int e = 0; e < cLen[k]; e++) {
      int row = ci[e];
      double a = cv[e];
      if (!rowAlive[row] || a == 0) {
        continue;
      }
      rowCount[row]--;
      // a x_k = a (b - a_j x_j) / a_k
      double shift = a * b / ak;
      if (shift != 0) {
        rowLo[row] -= shift;
        rowHi[row] -= shift;
      }
      addEntry(row, j, -a * aj / ak);
    }
    ops += cLen[k];
    return 1;
  }

  // rows whose entries over the columns left are multiples of each other: the later one goes and
  // its bounds, divided by the multiple, tighten the bounds of the other (Andersen and Andersen,
  // section 3.4); the number removed, or -1 when the bounds cannot hold
  private int parallelRows() {
    int[] cols = new int[n];
    double[] vals = new double[n];
    double[] dense = new double[n];
    int[][] keptCols = new int[m][];
    double[][] keptVals = new double[m][];
    int[] next = new int[m];
    HashMap<Long, Integer> first = new HashMap<>();
    int found = 0;
    for (int i = 0; i < m; i++) {
      if (!rowAlive[i] || rowCount[i] < 2) {
        continue;
      }
      int len = gather(rIdx[i], rVal[i], rLen[i], colAlive, cols, vals, dense);
      long h = hash(cols, vals, len);
      Integer head = first.get(h);
      int k = head == null ? -1 : head;
      while (k >= 0) {
        double lambda = multiple(keptCols[k], keptVals[k], cols, vals, len);
        if (lambda != 0) {
          if (mergeRows(k, i, lambda) < 0) {
            return -1;
          }
          found++;
          break;
        }
        k = next[k];
      }
      if (k < 0) {
        keptCols[i] = Arrays.copyOf(cols, len);
        keptVals[i] = Arrays.copyOf(vals, len);
        next[i] = head == null ? -1 : head;
        first.put(h, i);
      }
    }
    return found;
  }

  // row i is lambda times row k: s_i = lambda s_k, so the bounds of s_i bound s_k
  private int mergeRows(int k, int i, double lambda) {
    double l = lambda > 0 ? rowLo[i] / lambda : rowHi[i] / lambda;
    double h = lambda > 0 ? rowHi[i] / lambda : rowLo[i] / lambda;
    byte tight = 0;
    if (raises(l, rowLo[k])) {
      rowLo[k] = l;
      tight |= 1;
    }
    if (lowers(h, rowHi[k])) {
      rowHi[k] = h;
      tight |= 2;
    }
    if (rowLo[k] > rowHi[k]) {
      if (rowLo[k] > rowHi[k] + INFEASIBLE * (1 + Math.abs(rowHi[k]))) {
        return -1;
      }
      if ((tight & 1) != 0) {
        rowHi[k] = rowLo[k];
      } else {
        rowLo[k] = rowHi[k];
      }
    }
    int t = record(PARALLEL_ROW, i, -1);
    recOther[t] = k;
    recNum[0][t] = lambda;
    recFlag[t] = tight;
    removeRow(i);
    return 1;
  }

  // columns whose entries over the rows left and whose costs are multiples of each other: x_k =
  // lambda x_j in all rows and in the objective, so the later one, x_k, goes and x_j stands for x_j
  // + lambda x_k, with the bounds of that sum (Andersen and Andersen, section 3.6). The costs
  // compared are those without the perturbation; the reduced problem keeps the perturbed cost of
  // x_j, and the solve of the whole problem makes up for the perturbation of x_k
  private int parallelColumns() {
    int[] rows = new int[m];
    double[] vals = new double[m];
    double[] dense = new double[m];
    int[][] keptRows = new int[n][];
    double[][] keptVals = new double[n][];
    // the kept columns of each hash by their cost over their first entry: a merge needs the costs
    // in the ratio of the entries, so only the columns of about the same such cost are tried, the
    // latest first as along a chain of the hash (a long row of columns that differ in cost alone
    // made one chain of all of them)
    HashMap<Long, TreeMap<Double, List<Integer>>> first = new HashMap<>();
    List<Integer> tried = new ArrayList<>();
    int found = 0;
    for (int k = 0; k < n; k++) {
      if (!colAlive[k] || colCount[k] < 1) {
        continue;
      }
      int len = gather(cIdx[k], cVal[k], cLen[k], rowAlive, rows, vals, dense);
      long h = hash(rows, vals, len);
      TreeMap<Double, List<Integer>> byCost = first.get(h);
      double ratio = wtrue[k] / vals[0] + 0.0;
      boolean free = lo[k] == Double.NEGATIVE_INFINITY && hi[k] == Double.POSITIVE_INFINITY;
      boolean merged = false;
      if (byCost != null && !free) {
        double width = 1e-9 * Math.abs(ratio);
        tried.clear();
        // a ratio that overflows (a cost over an entry near the smallest double) has no window
        // around it, only the columns of the same ratio
        Collection<List<Integer>> near =
            Double.isFinite(ratio)
                ? byCost.subMap(ratio - width, true, ratio + width, true).values()
                : List.of(byCost.getOrDefault(ratio, List.of()));
        for (List<Integer> same : near) {
          tried.addAll(same);
        }
        tried.sort(Comparator.reverseOrder());
        for (int j : tried) {
          double lambda = multiple(keptRows[j], keptVals[j], rows, vals, len);
          if (lambda != 0 && sameMultiple(wtrue[k], lambda * wtrue[j])) {
            mergeColumns(j, k, lambda);
            found++;
            merged = true;
            break;
          }
        }
      }
      if (!merged && byCost != null && PARALLEL_DOMINATED_RULE) {
        // a parallel column of another cost: the cheapest and the dearest of the hash are tried
        int fixed = dominatedParallel(k, byCost, keptRows, keptVals, rows, vals, len);
        found += fixed >= 0 ? 1 : 0;
        // a fixed x_k is not kept for later columns
        merged = fixed == k;
      }
      if (!merged) {
        keptRows[k] = Arrays.copyOf(rows, len);
        keptVals[k] = Arrays.copyOf(vals, len);
        first
            .computeIfAbsent(h, key -> new TreeMap<>())
            .computeIfAbsent(ratio, key -> new ArrayList<>())
            .add(k);
      }
    }
    return found;
  }

  // dominated parallel columns (HiGHS detectParallelRowsAndCols): with column k lambda times column
  // j, x_j + lambda t and x_k - t keep every row, at a cost of t (lambda c_j - c_k). When that is
  // negative and x_j can move by lambda t without a bound, every optimum has x_k at its lower bound
  // (when positive, at its upper bound with x_j unbounded the other way), and x_k is fixed there;
  // the same with the roles of j and k exchanged fixes x_j. The cheapest and the dearest columns of
  // the hash, by cost over their first entry, are tried. The column fixed, or -1
  private int dominatedParallel(
      int k,
      TreeMap<Double, List<Integer>> byCost,
      int[][] keptRows,
      double[][] keptVals,
      int[] rows,
      double[] vals,
      int len) {
    for (int end = 0; end < 2; end++) {
      List<Integer> same =
          end == 0 ? byCost.firstEntry().getValue() : byCost.lastEntry().getValue();
      int tries = 0;
      int q = same.size() - 1;
      while (q >= 0 && tries < PARALLEL_DOMINATED_TRIES) {
        int j = same.get(q);
        q--;
        if (colAlive[j]) {
          tries++;
          int fixed = dominatedPair(k, j, multiple(keptRows[j], keptVals[j], rows, vals, len));
          if (fixed >= 0) {
            return fixed;
          }
        }
      }
    }
    return -1;
  }

  // the column fixed when column k is lambda times column j and one of them dominates the other,
  // or -1
  private int dominatedPair(int k, int j, double lambda) {
    if (lambda == 0) {
      return -1;
    }
    double delta = lambda * wtrue[j] - wtrue[k];
    double tol = DUAL_DOMINATED * (1 + Math.abs(wtrue[k]) + Math.abs(lambda * wtrue[j]));
    if (Math.abs(delta) <= tol) {
      return -1;
    }
    // t > 0 pays when delta < 0 (x_k down), t < 0 when delta > 0 (x_k up); x_j moves by lambda t
    boolean kUp = delta > 0;
    boolean jUp = kUp != lambda > 0;
    if (unbounded(j, jUp) && !Double.isInfinite(kUp ? hi[k] : lo[k])) {
      // x_j takes up any move: x_k goes to its bound
      dominated(k, kUp ? hi[k] : lo[k]);
      return k;
    }
    if (unbounded(k, kUp) && !Double.isInfinite(jUp ? hi[j] : lo[j])) {
      // x_k takes up any move: x_j goes to its bound
      dominated(j, jUp ? hi[j] : lo[j]);
      return j;
    }
    return -1;
  }

  // whether column j has no bound upwards (downwards)
  private boolean unbounded(int j, boolean up) {
    return up ? hi[j] == Double.POSITIVE_INFINITY : lo[j] == Double.NEGATIVE_INFINITY;
  }

  // column k is lambda times column j: x_j + lambda x_k takes the place of x_j
  private void mergeColumns(int j, int k, double lambda) {
    double newLo = lo[j] + (lambda > 0 ? lambda * lo[k] : lambda * hi[k]);
    double newHi = hi[j] + (lambda > 0 ? lambda * hi[k] : lambda * lo[k]);
    int t = record(PARALLEL_COLUMN, -1, k);
    recOther[t] = j;
    recNum[0][t] = lambda;
    recNum[1][t] = lo[j];
    recNum[2][t] = hi[j];
    recNum[3][t] = lo[k];
    recNum[4][t] = hi[k];
    recNum[5][t] = newLo;
    recNum[6][t] = newHi;
    recNum[7][t] = wcost[j];
    recLenA[t] = logLen[j];
    lo[j] = newLo;
    hi[j] = newHi;
    colAlive[k] = false;
    epoch++;
    colsLeft--;
    int[] ci = cIdx[k];
    double[] cv = cVal[k];
    ops += cLen[k];
    for (int e = 0; e < cLen[k]; e++) {
      if (rowAlive[ci[e]] && cv[e] != 0) {
        rowCount[ci[e]]--;
      }
    }
  }

  // the entries of a row or column over the columns or rows left, sorted by index, into idx and
  // val; the count. dense is all 0 and is left so
  private int gather(
      int[] at, double[] of, int len, boolean[] alive, int[] idx, double[] val, double[] dense) {
    int count = 0;
    ops += len;
    for (int e = 0; e < len; e++) {
      if (alive[at[e]] && of[e] != 0) {
        idx[count++] = at[e];
        dense[at[e]] = of[e];
      }
    }
    Arrays.sort(idx, 0, count);
    for (int e = 0; e < count; e++) {
      val[e] = dense[idx[e]];
      dense[idx[e]] = 0;
    }
    return count;
  }

  // a hash of the indices and of the entries divided by the first, rounded, so that multiples of
  // each other have the same hash
  private static long hash(int[] idx, double[] val, int len) {
    long h = len;
    for (int e = 0; e < len; e++) {
      h = h * 0x9E3779B97F4A7C15L + idx[e];
      h = h * 31 + Math.round(val[e] / val[0] * 1e6);
    }
    return h;
  }

  // lambda when the entries given are lambda times the entries kept (same indices), else 0
  private double multiple(int[] keptIdx, double[] keptVal, int[] idx, double[] val, int len) {
    if (keptIdx.length != len) {
      return 0;
    }
    ops += len;
    double lambda = val[0] / keptVal[0];
    for (int e = 0; e < len; e++) {
      if (idx[e] != keptIdx[e] || !sameMultiple(val[e], lambda * keptVal[e])) {
        return 0;
      }
    }
    return lambda;
  }

  private static boolean sameMultiple(double a, double b) {
    return Math.abs(a - b) <= PARALLEL * Math.max(Math.abs(a), Math.abs(b));
  }

  // adds f to the entry of column j in row i, with fill-in and cancellation
  private void addEntry(int i, int j, double f) {
    epoch++;
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    ops += rLen[i];
    for (int e = 0; e < rLen[i]; e++) {
      if (idx[e] == j) {
        double old = val[e];
        double v = old + f;
        boolean wasAlive = old != 0;
        if (Math.abs(v) <= CANCEL * Math.max(Math.abs(old), Math.abs(f))) {
          v = 0;
        }
        val[e] = v;
        setColumnEntry(j, i, v);
        logChange(j, i, v - old);
        if (wasAlive && v == 0) {
          rowCount[i]--;
          colCount[j]--;
        } else if (!wasAlive && v != 0) {
          rowCount[i]++;
          colCount[j]++;
        }
        return;
      }
    }
    if (f == 0) {
      return;
    }
    if (rLen[i] == idx.length) {
      rIdx[i] = idx = Arrays.copyOf(idx, idx.length * 2 + 1);
      rVal[i] = val = Arrays.copyOf(val, val.length * 2 + 1);
    }
    idx[rLen[i]] = j;
    val[rLen[i]++] = f;
    rowCount[i]++;
    if (cLen[j] == cIdx[j].length) {
      cIdx[j] = Arrays.copyOf(cIdx[j], cIdx[j].length * 2 + 1);
      cVal[j] = Arrays.copyOf(cVal[j], cVal[j].length * 2 + 1);
    }
    cIdx[j][cLen[j]] = i;
    cVal[j][cLen[j]++] = f;
    colCount[j]++;
    logChange(j, i, f);
  }

  private void setColumnEntry(int j, int i, double v) {
    int[] ci = cIdx[j];
    ops += cLen[j];
    for (int e = 0; e < cLen[j]; e++) {
      if (ci[e] == i) {
        cVal[j][e] = v;
        return;
      }
    }
  }

  private void dropRow(int i) {
    record(DROP_ROW, i, -1);
    removeRow(i);
  }

  private void removeRow(int i) {
    rowAlive[i] = false;
    rowsLeft--;
    int[] idx = rIdx[i];
    double[] val = rVal[i];
    ops += rLen[i];
    for (int e = 0; e < rLen[i]; e++) {
      if (colAlive[idx[e]] && val[e] != 0) {
        colCount[idx[e]]--;
      }
    }
  }

  // the column is removed at value v, which moves the bounds of its rows
  private void fixColumn(int j, double v) {
    record(FIX_COLUMN, -1, j);
    fixedAt[j] = v;
    colAlive[j] = false;
    epoch++;
    colsLeft--;
    int[] ci = cIdx[j];
    double[] cv = cVal[j];
    ops += cLen[j];
    for (int e = 0; e < cLen[j]; e++) {
      int i = ci[e];
      if (rowAlive[i] && cv[e] != 0) {
        rowCount[i]--;
        if (v != 0) {
          rowLo[i] -= cv[e] * v;
          rowHi[i] -= cv[e] * v;
        }
      }
    }
  }

  private int record(byte k, int i, int j) {
    if (records == kind.length) {
      int c = records * 2;
      kind = Arrays.copyOf(kind, c);
      recRow = Arrays.copyOf(recRow, c);
      recCol = Arrays.copyOf(recCol, c);
      recOther = Arrays.copyOf(recOther, c);
      for (int q = 0; q < recNum.length; q++) {
        recNum[q] = Arrays.copyOf(recNum[q], c);
      }
      recFlag = Arrays.copyOf(recFlag, c);
      recLenA = Arrays.copyOf(recLenA, c);
      recLenB = Arrays.copyOf(recLenB, c);
    }
    kind[records] = k;
    recRow[records] = i;
    recCol[records] = j;
    return records++;
  }

  // a substitution changed the entry of column j in row i by f
  private void logChange(int j, int i, double f) {
    if (!logOwned[j] || logLen[j] == logRow[j].length) {
      logRow[j] = Arrays.copyOf(logRow[j], logLen[j] * 2 + 2);
      logVal[j] = Arrays.copyOf(logVal[j], logLen[j] * 2 + 2);
      logOwned[j] = true;
    }
    logRow[j][logLen[j]] = i;
    logVal[j][logLen[j]++] = f;
  }

  /**
   * The rows of the reduced problem over its columns, as {@link RevisedDualSimplex} takes them.
   *
   * @param columns filled with the columns of each new row
   * @param weights filled with the entries of each new row
   */
  void reducedRows(int[][] columns, double[][] weights) {
    for (int k = 0; k < oldRow.length; k++) {
      int i = oldRow[k];
      int[] idx = rIdx[i];
      double[] val = rVal[i];
      int[] c = new int[rowCount[i]];
      double[] w = new double[rowCount[i]];
      int len = 0;
      for (int e = 0; e < rLen[i]; e++) {
        if (colAlive[idx[e]] && val[e] != 0) {
          c[len] = newCol[idx[e]];
          w[len++] = val[e];
        }
      }
      columns[k] = c;
      weights[k] = w;
      ops += rLen[i];
    }
  }

  double rowLo(int i) {
    return rowLo[i];
  }

  double rowHi(int i) {
    return rowHi[i];
  }

  /**
   * Returns the cost of a column in the reduced problem, perturbed as in the simplex.
   *
   * @param j the column, by its index in the whole problem
   * @return its cost
   */
  double cost(int j) {
    return wcost[j];
  }

  double columnLo(int j) {
    return lo[j];
  }

  double columnHi(int j) {
    return hi[j];
  }

  /**
   * Makes a basis of the whole problem from an optimal basis of the reduced one. A removed row gets
   * a basic slack, or the column it removed becomes basic, whichever keeps the duals feasible; the
   * dual of the row then follows from the reduced cost of that column (Andersen and Andersen,
   * section 4). A removed column is nonbasic at the bound it was fixed to. A removed parallel row
   * takes the bound and the dual of the row it was merged into when that row's slack sits at a
   * bound the removed row set; a removed parallel column is nonbasic at the bound that, with the
   * bound of the column it was merged into, makes the bound of their sum.
   *
   * @param basicR whether each column of the reduced problem (structural, then slack) is basic
   * @param upperR whether each nonbasic column of the reduced problem is at its upper bound
   * @param valueR the value of each nonbasic structural column of the reduced problem
   * @param yR the dual of each row of the reduced problem (the reduced cost of its slack)
   * @param basic filled with whether each column of the whole problem is basic
   * @param upper filled with whether each nonbasic column of the whole problem is at its upper
   *     bound
   * @return the basic columns, m of them, or null when the counts do not match
   */
  int[] postsolve(
      boolean[] basicR,
      boolean[] upperR,
      double[] valueR,
      double[] yR,
      boolean[] basic,
      boolean[] upper) {
    int nr = oldCol.length;
    double[] y = new double[m];
    double[] value = new double[n];
    for (int k = 0; k < nr; k++) {
      int j = oldCol[k];
      basic[j] = basicR[k];
      upper[j] = upperR[k];
      value[j] = valueR[k];
    }
    for (int k = 0; k < oldRow.length; k++) {
      int i = oldRow[k];
      basic[n + i] = basicR[nr + k];
      upper[n + i] = upperR[nr + k];
      y[i] = basic[n + i] ? 0 : yR[k];
    }
    for (int t = records - 1; t >= 0; t--) {
      int i = recRow[t];
      int j = recCol[t];
      switch (kind[t]) {
        case FIX_COLUMN, DOMINATED_COLUMN, STUFFED_COLUMN:
          basic[j] = false;
          value[j] = fixedAt[j];
          upper[j] = fixedAt[j] == givenHi[j] && givenHi[j] != givenLo[j];
          break;
        case DROP_ROW, IMPLIED_ROW, DEPENDENT_ROW:
          basic[n + i] = true;
          y[i] = 0;
          break;
        case FREE_COLUMN:
          // the column basic, the slack at the bound the row was held to; d_k = 0 sets the dual
          basic[j] = true;
          basic[n + i] = false;
          upper[n + i] = recFlag[t] != 0;
          y[i] = recNum[3][t];
          break;
        case SINGLETON:
          basic[n + i] = true;
          y[i] = 0;
          if (!basic[j] && recFlag[t] != 0) {
            singletonBasis(t, i, j, y, value, basic, upper);
          }
          break;
        case PARALLEL_ROW:
          parallelRowBasis(t, i, recOther[t], y, basic, upper);
          break;
        case PARALLEL_COLUMN:
          parallelColumnBasis(t, j, recOther[t], y, value, basic, upper);
          break;
        case FORCING_ROW:
          forcingBasis(t, i, y, basic, upper);
          break;
        case AGGREGATED_COLUMN:
          // the column basic, the equation's slack nonbasic; d_k = 0 sets the dual
          basic[j] = true;
          basic[n + i] = false;
          upper[n + i] = false;
          y[i] = 0;
          y[i] = reducedCost(recNum[3][t], j, recLenA[t], y) / recNum[0][t];
          break;
        default:
          doubletonBasis(t, i, j, recOther[t], y, value, basic, upper);
          break;
      }
    }
    int[] list = new int[m];
    int count = 0;
    for (int j = 0; j < n + m; j++) {
      if (basic[j]) {
        if (count == m) {
          return null;
        }
        list[count++] = j;
      }
    }
    if (count != m) {
      return null;
    }
    // a nonbasic column left inside its bounds goes to the nearer one
    for (int j = 0; j < n; j++) {
      if (!basic[j]
          && value[j] != givenLo[j]
          && value[j] != givenHi[j]
          && givenHi[j] != Double.POSITIVE_INFINITY) {
        upper[j] =
            givenLo[j] == Double.NEGATIVE_INFINITY || givenHi[j] - value[j] < value[j] - givenLo[j];
      }
    }
    return list;
  }

  // the reduced cost of column j, from its cost and its entries as they were: the first len
  // entries of its history. A row removed before that time is postsolved after it, so its dual is
  // still 0 here
  private double reducedCost(double c, int j, int len, double[] y) {
    double d = c;
    int[] r = logRow[j];
    double[] v = logVal[j];
    for (int e = 0; e < len; e++) {
      d -= y[r[e]] * v[e];
    }
    ops += len;
    return d;
  }

  // the forcing row i: its columns are nonbasic at the bounds it fixed them to. Its slack is at the
  // bound the row was forced to, with the dual that keeps the reduced costs of those columns
  // feasible and the smallest; the column whose reduced cost that dual makes 0 is basic in place of
  // the slack. When no reduced cost needs a dual, the slack is basic (Andersen and Andersen,
  // section 4)
  private void forcingBasis(int t, int i, double[] y, boolean[] basic, boolean[] upper) {
    int f = recOther[t];
    boolean atMin = recFlag[t] != 0;
    int[] fc = forcingCols[f];
    double[] fv = forcingVals[f];
    y[i] = 0;
    double best = 0;
    int at = -1;
    for (int q = 0; q < fc.length; q++) {
      double a = fv[q];
      double d = reducedCost(forcingCosts[f][q], fc[q], forcingLens[f][q], y);
      // at its lower bound (a > 0 at the minimum, a < 0 at the maximum) the column needs d - y a
      // >= 0, at its upper bound d - y a <= 0; atMin asks for y <= 0, else y >= 0
      boolean atLower = a > 0 == atMin;
      if (atLower ? d >= 0 : d <= 0) {
        continue;
      }
      double r = d / a;
      if (atMin ? r < best : r > best) {
        best = r;
        at = fc[q];
      }
    }
    if (at < 0) {
      basic[n + i] = true;
      return;
    }
    basic[n + i] = false;
    upper[n + i] = atMin;
    basic[at] = true;
    y[i] = best;
  }

  // the column of a singleton row, nonbasic: basic in place of the row's slack when it sits at a
  // bound the row set and its reduced cost pulls it there
  private void singletonBasis(
      int t, int i, int j, double[] y, double[] value, boolean[] basic, boolean[] upper) {
    double a = recNum[0][t];
    double d = reducedCost(recNum[3][t], j, recLenA[t], y);
    double v = value[j];
    double l = a > 0 ? recNum[1][t] / a : recNum[2][t] / a;
    double h = a > 0 ? recNum[2][t] / a : recNum[1][t] / a;
    boolean atHi = (recFlag[t] & 2) != 0 && same(v, h) && d <= 0;
    boolean atLo = (recFlag[t] & 1) != 0 && same(v, l) && d >= 0;
    if (!atHi && !atLo) {
      return;
    }
    // x_j = s_i / a: at its upper bound h the slack is at U when a > 0, at L when a < 0
    basic[j] = true;
    basic[n + i] = false;
    upper[n + i] = atHi == a > 0;
    // the reduced cost of the column becomes 0: d - y_i a = 0
    y[i] = d / a;
  }

  // the substituted column k of the equation a_k x_k + a_j x_j = b: basic, unless x_j sits at a
  // bound that came from a bound of x_k; then x_j is basic and x_k at that bound
  private void doubletonBasis(
      int t, int i, int k, int j, double[] y, double[] value, boolean[] basic, boolean[] upper) {
    double ak = recNum[0][t];
    double aj = recNum[1][t];
    basic[n + i] = false;
    upper[n + i] = false;
    y[i] = 0;
    if (!basic[j] && recFlag[t] != 0) {
      double v = value[j];
      boolean jLow = (recFlag[t] & 1) != 0 && same(v, recNum[7][t]);
      boolean jHigh = (recFlag[t] & 2) != 0 && same(v, recNum[8][t]);
      if (jLow || jHigh) {
        double dj = reducedCost(recNum[4][t], j, recLenB[t], y);
        if (jLow && jHigh) {
          // x_j fixed by its bounds: the one its reduced cost pulls it to holds it
          jLow = dj >= 0;
        }
        // x_j = (b - a_k x_k) / a_j falls as x_k rises when a_k / a_j > 0
        boolean kUpper = jLow == ak / aj > 0;
        double yi = dj / aj;
        y[i] = yi;
        double dk = reducedCost(recNum[3][t], k, recLenA[t], y);
        // a fixed x_k is at both bounds, so any reduced cost suits it (sgpf5y6: x_k fixed by the
        // problem gave x_j a value inside its own bounds, where x_j cannot be nonbasic)
        if (recNum[5][t] == recNum[6][t] || (kUpper ? dk <= 1e-9 : dk >= -1e-9)) {
          basic[j] = true;
          basic[k] = false;
          upper[k] = kUpper;
          value[k] = kUpper ? recNum[6][t] : recNum[5][t];
          return;
        }
        y[i] = 0;
      }
    }
    basic[k] = true;
    y[i] = reducedCost(recNum[3][t], k, recLenA[t], y) / ak;
  }

  // the removed row i, lambda times the kept row k: its slack is basic, unless the slack of row k
  // sits at a bound that row i set; then the slack of row i takes that bound and the dual of row k
  private void parallelRowBasis(int t, int i, int k, double[] y, boolean[] basic, boolean[] upper) {
    basic[n + i] = true;
    y[i] = 0;
    if (basic[n + k]) {
      return;
    }
    // the dual tells the bound the slack is held to: an equality row k (its bounds may have met
    // in mergeRows) is at both, and the reduced solve leaves its flag at either
    boolean atUpper = y[k] < 0 || y[k] == 0 && upper[n + k];
    if ((recFlag[t] & (atUpper ? 2 : 1)) == 0) {
      return;
    }
    double lambda = recNum[0][t];
    // s_i = lambda s_k: at the upper bound of s_k, s_i is at its upper bound when lambda > 0
    basic[n + i] = false;
    upper[n + i] = atUpper == lambda > 0;
    basic[n + k] = true;
    y[i] = y[k] / lambda;
    y[k] = 0;
  }

  // the removed column k, lambda times the kept column j, which stood for x_j + lambda x_k: when
  // x_j is basic, x_k is at a finite bound; when x_j is at a bound of the sum, both are at the
  // bounds that make it
  private void parallelColumnBasis(
      int t, int k, int j, double[] y, double[] value, boolean[] basic, boolean[] upper) {
    double lambda = recNum[0][t];
    double loJ = recNum[1][t];
    double hiJ = recNum[2][t];
    double loK = recNum[3][t];
    double hiK = recNum[4][t];
    basic[k] = false;
    if (basic[j]) {
      upper[k] = loK == Double.NEGATIVE_INFINITY;
      value[k] = upper[k] ? hiK : loK;
      return;
    }
    double v = value[j];
    boolean atHi = recNum[6][t] != Double.POSITIVE_INFINITY && same(v, recNum[6][t]);
    boolean atLo = recNum[5][t] != Double.NEGATIVE_INFINITY && same(v, recNum[5][t]);
    if (atLo && atHi) {
      // the sum fixed: its reduced cost tells the bound that holds it, as for parallel rows
      atLo = reducedCost(recNum[7][t], j, recLenA[t], y) >= 0;
      atHi = !atLo;
    }
    if (atLo) {
      upper[j] = false;
      value[j] = loJ;
      upper[k] = lambda < 0;
    } else if (atHi) {
      upper[j] = true;
      value[j] = hiJ;
      upper[k] = lambda > 0;
    } else {
      // inside the bounds of the sum (a free column at 0): x_k at a finite bound, x_j as it was
      upper[k] = loK == Double.NEGATIVE_INFINITY;
    }
    value[k] = upper[k] ? hiK : loK;
  }

  // whether v is a lower bound above lower bound b by more than the tolerance
  private static boolean raises(double v, double b) {
    return b == Double.NEGATIVE_INFINITY
        ? v != Double.NEGATIVE_INFINITY
        : v > b + SAME * (1 + Math.abs(b));
  }

  // whether v is an upper bound below upper bound b by more than the tolerance
  private static boolean lowers(double v, double b) {
    return b == Double.POSITIVE_INFINITY
        ? v != Double.POSITIVE_INFINITY
        : v < b - SAME * (1 + Math.abs(b));
  }

  private static boolean same(double a, double b) {
    return Math.abs(a - b) <= SAME * (1 + Math.abs(b));
  }
}
