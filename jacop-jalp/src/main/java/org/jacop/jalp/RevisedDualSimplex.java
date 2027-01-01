/*
 * RevisedDualSimplex.java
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

import java.util.Arrays;
import java.util.Random;

/**
 * The revised dual simplex of JaLP over the problem {@code min c x} subject to {@code lo_i <= a_i x
 * <= hi_i} and {@code lo_j <= x_j <= hi_j}. The system is {@code [A -I] (x, s) = 0}: the slack of
 * row i is column {@code n + i} with the bounds of the row. It keeps its basis between calls, so a
 * change of bounds or added rows is solved from the last basis (a warm start).
 *
 * <p>Each pivot does one BTRAN for the row of the basis inverse, one pass over the rows it touches
 * for the row of the tableau, one FTRAN for the entering column and one for the dual steepest-edge
 * weights. The leaving row is chosen by dual steepest edge, the entering column by the bound
 * flipping ratio test with Harris tolerances taken in passes over groups of breakpoints.
 *
 * <p>The rows and columns are scaled by powers of two, so scaling is exact and every value this
 * class returns (values, duals, rows of the basis inverse, Farkas rays) is for the problem as
 * given. Infinite bounds are replaced by artificial bounds, enlarged when the answer depends on
 * one. The costs are perturbed against dual degeneracy; with {@link #setExact(boolean)} the
 * perturbation is removed at the end and the problem solved again from the basis found, so the
 * objective is the one of the problem as given.
 *
 * <p>{@link #solvePrimal(int)} is a primal simplex over the same basis, factors and bounds: a
 * composite phase 1 that minimizes the sum of infeasibilities, then the objective, with Devex
 * pricing and a Harris ratio test with bound flips of the entering column. It suits a basis that
 * stays primal feasible while it is not dual feasible, as after {@link #setCost(double[])}.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class RevisedDualSimplex {

  /** The status of an optimal solve. */
  public static final int OPTIMAL = 0;

  /** The status of a solve that proved the problem infeasible. */
  public static final int INFEASIBLE = 1;

  /** The status of a solve that stopped at its limit of pivots. */
  public static final int LIMIT = 2;

  /** The status of a solve whose objective is unbounded, or that needs values beyond 1e14. */
  public static final int UNBOUNDED = 3;

  /** The primal feasibility tolerance, absolute in the scaled problem. */
  public static final double PRIMAL_TOL = 1e-6;

  /** The dual feasibility tolerance. */
  public static final double DUAL_TOL = 1e-9;

  // a reduced cost within this much of the size of its terms is round-off (about 45 units in the
  // last place), and the reduced costs up to ROUNDOFF_SCAN are checked for it
  private static final double ROUNDOFF = 1e-14;
  private static final double ROUNDOFF_SCAN = 1e-6;
  private double roundOffShare = ROUNDOFF;

  /** The smallest pivot the ratio test accepts. */
  public static final double PIVOT_TOL = 1e-9;

  // the relative size of the cost perturbation (org.jacop.jalp.perturbation): 1e-6 takes dano3mip
  // from 588,569 pivots to 53,405 and the 400 instances of the LP bench from 422 s to 162 s; 1e-7
  // stalls on dano3mip's dual degeneracy
  private static final double PERTURBATION =
      Double.parseDouble(System.getProperty("org.jacop.jalp.perturbation", "1e-6"));

  // the factors are rebuilt when the solves of the last pivots cost more than the average pivot
  // since the factorization, with the factorization counted REFACTOR_WEIGHT times its own work
  // (org.jacop.jalp.refactorWeight); at most REFACTOR_UPDATES updates
  // (org.jacop.jalp.refactorUpdates) and REFACTOR_FILL times the nonzeros of the factors in the
  // updates (org.jacop.jalp.refactorFill), never before REFACTOR_MIN updates
  // (org.jacop.jalp.refactorMin); a weight of 0 restores the fixed limit of FIXED_UPDATES updates
  private static final double REFACTOR_WEIGHT =
      Double.parseDouble(System.getProperty("org.jacop.jalp.refactorWeight", "1"));
  private static final int REFACTOR_UPDATES =
      Integer.getInteger("org.jacop.jalp.refactorUpdates", 1000);
  private static final int FIXED_UPDATES = 100;
  private static final double REFACTOR_FILL =
      Double.parseDouble(System.getProperty("org.jacop.jalp.refactorFill", "2"));
  private static final int REFACTOR_MIN = Integer.getInteger("org.jacop.jalp.refactorMin", 10);
  // the weight of the last pivot in the moving average of the solve work per pivot
  private static final double RECENT_WEIGHT = 0.1;

  // the pivot of the row and of the column must agree this closely, or the basis is refactorized
  private static final double PIVOT_AGREEMENT = 1e-7;

  // a proof holds by itself when its range misses zero by this much relative to its size
  private static final double PROOF_MARGIN = 1e-7;
  private static final double PROOF_NOISE = 1e-11;

  // the artificial bounds: the first, the factor they grow by and the largest
  private static final double BIG_START = 1e6;

  // the largest reduced cost past the tolerance that a cost shift absorbs, in the scaled problem
  // (org.jacop.jalp.shiftMax; 0 turns cost shifting off)
  private static final double SHIFT_MAX =
      Double.parseDouble(System.getProperty("org.jacop.jalp.shiftMax", "1e-5"));
  // the cost shifts in force: the columns shifted, and the shift of each column (cost minus the
  // cost without the shifts)
  private int costShifts;
  private int[] shiftIdx = new int[0];
  private double[] shiftAmt = new double[0];
  // the shifts were taken back in this answer: no new ones until it ends
  private boolean shiftsRemoved;
  // the pivots left to the dual solve when it reached an optimum, for a primal clean-up
  private int pivotsLeft;
  private static final double BIG_GROWTH = 100;
  private static final double BIG_MAX = 1e14;

  // the passes of geometric scaling
  private static final int SCALE_PASSES = 4;

  // the crash basis of the first solve (org.jacop.jalp.crash): the slack rows it may give to a
  // structural column, by the kind of the slack: "off", "eq" (fixed slacks of equality rows),
  // "ranged" (and boxed slacks) or "all" (and the slacks of inequality rows). Off by default: on
  // the LP bench "eq" saves 15 % of the pivots (31 % on JaCoP's root LPs) but no time, and in
  // JaCoP the other root vertex moves search both ways (2021 ATSP instance10: 2.6 s to a timeout)
  private static final int CRASH_ROWS =
      crashRows(System.getProperty("org.jacop.jalp.crash", "off"));

  // the presolve of the first solve (org.jacop.jalp.presolve), for problems of at least this many
  // rows (org.jacop.jalp.presolveRows)
  private static final boolean PRESOLVE =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.presolve", "true"));
  private static final int PRESOLVE_ROWS = Integer.getInteger("org.jacop.jalp.presolveRows", 1);
  private static final boolean PRESOLVE_TRACE = Boolean.getBoolean("org.jacop.jalp.presolveTrace");

  // a crash pivot must be at least this share of the largest entry of its column
  private static final double CRASH_PIVOT =
      Double.parseDouble(System.getProperty("org.jacop.jalp.crashPivot", "0.9"));

  // whether the crash takes only columns without cost, which leave the duals of the slack basis
  private static final boolean CRASH_ZERO_COST =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.crashZeroCost", "false"));

  // whether a crash basis with more dual infeasibilities than the slack basis is dropped
  private static final boolean CRASH_GUARD =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.crashGuard", "true"));

  // whether the steepest-edge weights of the crash basis are computed exactly (one BTRAN a row) or
  // start at one, as for slacks
  private static final boolean CRASH_EXACT_WEIGHTS =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.crashExactWeights", "false"));

  private int m;
  private final int n;
  private int cols;

  // the rows of the scaled A, sparse over the structural columns
  private int[][] rowIdx;
  private double[][] rowVal;

  // the structural columns of the scaled A
  private final int[][] colIdx;
  private final double[][] colVal;
  private final int[] colLen;
  private long nonzeros;

  /**
   * Whether the leaving row is the one of the largest gap^1.2 / weight rather than gap^2 / weight
   * (the less sensitive dual steepest edge of Huangfu, High performance simplex solver, PhD thesis,
   * University of Edinburgh, 2013, section 3.3): squaring the gap favours dense rows of the
   * tableau, whose pivots fill the basis inverse and lose the hypersparse solves. On LPs whose
   * columns have about two entries, that have at most four columns per row and at least 5000
   * columns, the shape of the multicommodity flows of pds, fome and the n37 network design LPs, it
   * halves the solve time; elsewhere it is slower as often as it is faster. Decided from the
   * problem as given, before presolve and cut rows.
   */
  private boolean linearScore;

  // the scale of each row and structural column: the scaled problem is R A C
  private double[] rowScale;
  private final double[] colScale;
  private final boolean scaling;

  // the costs (perturbed and as given, both scaled), and the objective as given
  private double[] cost;
  private double[] trueCost;
  private final double[] givenCost;
  private boolean perturbed;
  private final long seed;
  private boolean exact;
  // the solve cut off by its limit was removing the perturbation: the next one goes on with that
  private boolean cleaning;

  // the bounds of the scaled problem, and the working bounds with artificial ones for infinities
  private double[] boundLo;
  private double[] boundHi;
  private double[] lo;
  private double[] hi;
  private double big = BIG_START;
  // whether the last solve ended (not at its limit): the next one starts a new answer
  private boolean ended = true;

  private int[] basis;
  private int[] row; // the row of a basic column, -1 for a nonbasic one
  private boolean[] upper; // a nonbasic column at its upper bound
  private double[] d;
  private double[] beta;
  private double[] weight; // dual steepest edge: the squared norm of each row of B^-1

  // the values of the nonbasic columns that beta was computed with
  private double[] at;
  private boolean betaValid;

  private BasisLu lu;
  private boolean factorValid;

  // the rows from which on the steepest-edge weights are not known yet
  private int weightsFrom;

  private int infeasibleRow = -1;
  // the Farkas ray of the last solve when bound propagation proved it infeasible without a basis
  // (internal rows), or null
  private double[] boundRay;
  // the presolve of this solve saw infeasibility: try a proof by bound propagation
  private boolean presolveInfeasible;
  // the Farkas ray of the reduced problem that ended infeasible, over the rows here, or null
  private double[] reducedRay;
  // the costs given while the solve looks for a proof of infeasibility with no costs, or null
  private double[] provingCosts;
  // bound propagation proves infeasibility the presolve saw (org.jacop.jalp.boundProof)
  private static final boolean BOUND_PROOF =
      Boolean.parseBoolean(System.getProperty("org.jacop.jalp.boundProof", "true"));

  // counts the removals of rows: a saved basis is for the rows of one count
  private long rowEpoch;
  // the first solve starts from a crash basis that may give away the slack rows up to this kind
  private int crashRows = CRASH_ROWS;
  private boolean crashPending;
  private int crashed;
  // the first solve presolves the problem; the rows and columns its reduced problem kept
  private boolean presolvePending;
  private int presolvedRows = -1;
  private int presolvedColumns = -1;
  // the reductions of each kind the presolve made, or null when it did not run
  private int[] presolveReductions;
  // a reduced problem whose solve the pivot limit cut off: later solves go on with it, and any
  // other use of this problem first takes the basis postsolved from it (flushReduced)
  private RevisedDualSimplex reducedLp;
  private Presolve reducedBy;
  private long reducedPivots;
  private long reducedFactorizations;
  private long reducedRefactors;
  private long reducedOps;

  // work arrays by row or position, and by column for the row of the tableau (see allocateWork)
  private double[] rho = {};
  private double[] work = {};
  private double[] alphaQ = {};
  private double[] tau = {};
  private double[] alphaRow = {};

  // the columns whose values may differ from at[] (their bounds changed, or placeNonbasic moved
  // them), for updateBeta: every other nonbasic column is at at[]
  private int[] moved = {};
  private boolean[] isMoved = {};
  private int movedLen;

  // whether every nonbasic column not in moved is where placeNonbasic would put it: true after a
  // pass over all columns until the reduced costs or the basis change, so that a solve after only
  // a change of bounds places just the columns whose bounds changed
  private boolean placed;

  // whether the reduced costs were computed again from the current factors and placed every
  // nonbasic column at its bound (dualsHold), with no pivot since
  private boolean dualsChecked;

  // the work of that check, charged again when it is skipped: work() stays that of a full check,
  // so LinearRelaxation, which budgets its calls by work(), runs the same calls
  private long checkedWork;

  // the columns with an infinite bound, in order, for the check of artificial bounds at optimum
  private int[] infinite = {};
  private int infiniteLen = -1;

  // the nonzeros of rho (sorted by row), of alphaQ and of the steepest-edge tau, for the
  // hypersparse solves; rhs is the right-hand side of those, zero between them
  private int[] rhoIdx = {};
  private int rhoLen;
  private int[] alphaIdx = {};
  private int alphaLen;
  private double[] dseTau = {};
  private int[] tauIdx = {};
  private int tauLen;
  private double[] rhs = {};
  private int[] rhsIdx = {};
  private boolean[] inRhs = {};
  // the change of the basic values from the bound flips, zero between pivots, and its nonzeros
  private double[] flipTau = {};
  private int[] flipIdx = {};

  // the rows whose basic values are outside their bounds, kept up by the pivots (and rows back
  // inside, until the next choice of a leaving row drops them); not valid after any other change
  // of basic values or bounds
  private int[] outside = {};
  private boolean[] outsideRow = {};
  private int outsideLen;
  private boolean outsideValid;

  // rows left out of the choice of leaving rows for the rest of a solve: their violation had no
  // proof of infeasibility on fresh factors
  private boolean[] skipped = {};
  private int skippedRows;
  private long refreshedFromFactors;
  private boolean reuseFreshFactors = true;
  private double[] proofAlpha = {};
  private int[] touched = {};
  private int touchedCount;
  private boolean[] isTouched = {};

  // the ratio test: the candidates, their pivots and ratios, and the columns flipped
  private int[] candidate = {};
  private double[] candPivot = {};
  // the ratio of each candidate (its dual slack over its pivot) and the ratio with the dual
  // tolerance added (Harris), computed once for all the passes of the ratio test
  private double[] candRatio = {};
  private double[] candHarris = {};
  private double[] candRange = {};
  private int[] flipped = {};
  private int flips;
  private boolean artificialProof;

  // solving with no costs, after the proofs kept resting on the artificial bounds
  private boolean feasibility;

  private long totalPivots;

  // the number of this instance in the trace (org.jacop.jalp.trace), 0 without one
  private final int traceSolve = Trace.OUT == null ? 0 : Trace.nextSolve();
  // the next dual solve starts from a postsolved basis: its start goes to the trace
  private boolean traceStart;
  private long factorizations;
  private long ops;

  // the refactorization rule: the weight of the factorization (0 for the fixed limit) and the
  // updates allowed
  private double refactorWeight = REFACTOR_WEIGHT;
  private int refactorUpdates = REFACTOR_WEIGHT > 0 ? REFACTOR_UPDATES : FIXED_UPDATES;

  // the work of the factors since they were built: the factorization with the solves that follow
  // it, the solves of the pivots since, and their recent average per pivot
  private BasisLu workOf;
  private long factorWork;
  private long workMark;
  private long pivotWork;
  private double recentWork;
  private long refactorsForWork;

  /**
   * Creates the problem with the slack basis, scaled.
   *
   * @param columns the columns of each row
   * @param weights the weights of each row, matching its columns
   * @param rowLo the lower bounds of the rows, or negative infinity
   * @param rowHi the upper bounds of the rows, or positive infinity
   * @param cost the objective over the n columns, minimized
   */
  public RevisedDualSimplex(
      int[][] columns, double[][] weights, double[] rowLo, double[] rowHi, double[] cost) {
    this(columns, weights, rowLo, rowHi, cost, true);
  }

  /**
   * Creates the problem with the slack basis. The columns are bounded by [0, +inf) until {@link
   * #setBounds} says otherwise.
   *
   * @param columns the columns of each row
   * @param weights the weights of each row, matching its columns
   * @param rowLo the lower bounds of the rows, or negative infinity
   * @param rowHi the upper bounds of the rows, or positive infinity
   * @param cost the objective over the n columns, minimized
   * @param scale whether to scale the rows and columns
   */
  public RevisedDualSimplex(
      int[][] columns,
      double[][] weights,
      double[] rowLo,
      double[] rowHi,
      double[] cost,
      boolean scale) {
    this.n = cost.length;
    this.m = 0;
    this.cols = n;
    this.scaling = scale;
    this.rowIdx = new int[0][];
    this.rowVal = new double[0][];
    this.colIdx = new int[n][];
    this.colVal = new double[n][];
    this.colLen = new int[n];
    for (int j = 0; j < n; j++) {
      colIdx[j] = new int[2];
      colVal[j] = new double[2];
    }
    rowScale = new double[0];
    colScale = new double[n];
    Arrays.fill(colScale, 1);
    givenCost = cost.clone();
    seed = n * 31L + columns.length;
    this.cost = new double[n];
    trueCost = new double[n];
    boundLo = new double[n];
    boundHi = new double[n];
    Arrays.fill(boundHi, Double.POSITIVE_INFINITY);
    lo = new double[n];
    hi = new double[n];
    basis = new int[0];
    row = new int[n];
    Arrays.fill(row, -1);
    upper = new boolean[n];
    d = new double[n];
    beta = new double[0];
    weight = new double[0];
    at = new double[n];
    if (scale && columns.length > 0) {
      computeColumnScales(columns, weights);
    }
    setCosts(true);
    for (int j = 0; j < n; j++) {
      workingBounds(j);
    }
    allocateWork();
    appendRows(columns, weights, rowLo, rowHi);
    // the slack basis: B = -I, so every row of B^-1 has norm 1
    Arrays.fill(weight, 1);
    weightsFrom = m;
    crashPending = CRASH_ROWS >= 0;
    presolvePending = PRESOLVE;
    linearScore =
        "on".equals(LINEAR_SCORE)
            || "auto".equals(LINEAR_SCORE)
                && n >= LINEAR_SCORE_COLUMNS
                && nonzeros <= 2.2 * n
                && n <= 4L * m;
  }

  // a deep copy of the state of another simplex
  private RevisedDualSimplex(RevisedDualSimplex o) {
    m = o.m;
    n = o.n;
    cols = o.cols;
    scaling = o.scaling;
    rowIdx = o.rowIdx.clone(); // the rows themselves are never changed
    rowVal = o.rowVal.clone();
    colIdx = new int[n][];
    colVal = new double[n][];
    for (int j = 0; j < n; j++) {
      colIdx[j] = o.colIdx[j].clone();
      colVal[j] = o.colVal[j].clone();
    }
    colLen = o.colLen.clone();
    nonzeros = o.nonzeros;
    linearScore = o.linearScore;
    rowScale = o.rowScale.clone();
    colScale = o.colScale.clone();
    cost = o.cost.clone();
    trueCost = o.trueCost.clone();
    givenCost = o.givenCost.clone();
    // the primal simplex keeps no state between its solves: the bounds are restored when it ends
    primalStep = 0;
    leavesAtUpper = false;
    savedLo = null;
    savedHi = null;
    boundsPerturbed = false;
    perturbed = o.perturbed;
    costShifts = o.costShifts;
    shiftIdx = o.shiftIdx.clone();
    shiftAmt = o.shiftAmt.clone();
    shiftsRemoved = o.shiftsRemoved;
    pivotsLeft = o.pivotsLeft;
    roundOffShare = o.roundOffShare;
    reuseFreshFactors = o.reuseFreshFactors;
    refreshedFromFactors = o.refreshedFromFactors;
    seed = o.seed;
    exact = o.exact;
    cleaning = o.cleaning;
    dualPending = o.dualPending;
    traceStart = o.traceStart;
    // copy() postsolves an open reduced solve first, so the copy has none
    reducedLp = null;
    reducedBy = null;
    reducedPivots = 0;
    reducedFactorizations = 0;
    reducedRefactors = 0;
    reducedOps = 0;
    boundLo = o.boundLo.clone();
    boundHi = o.boundHi.clone();
    lo = o.lo.clone();
    hi = o.hi.clone();
    big = o.big;
    ended = o.ended;
    basis = o.basis.clone();
    row = o.row.clone();
    upper = o.upper.clone();
    d = o.d.clone();
    beta = o.beta.clone();
    weight = o.weight.clone();
    at = o.at.clone();
    betaValid = false;
    factorValid = false; // the copy factorizes its basis again when it is solved
    weightsFrom = o.weightsFrom;
    infeasibleRow = o.infeasibleRow;
    boundRay = o.boundRay;
    presolveInfeasible = o.presolveInfeasible;
    reducedRay = o.reducedRay;
    provingCosts = o.provingCosts == null ? null : o.provingCosts.clone();
    rowEpoch = o.rowEpoch;
    crashRows = o.crashRows;
    crashPending = o.crashPending;
    crashed = o.crashed;
    presolvePending = o.presolvePending;
    presolvedRows = o.presolvedRows;
    presolvedColumns = o.presolvedColumns;
    presolveReductions = o.presolveReductions;
    totalPivots = o.totalPivots;
    factorizations = o.factorizations;
    refactorWeight = o.refactorWeight;
    refactorUpdates = o.refactorUpdates;
    refactorsForWork = o.refactorsForWork;
    // the copy builds its own factors, and their work is counted from there
    workOf = null;
    factorWork = 0;
    workMark = 0;
    pivotWork = 0;
    recentWork = -1;
    ops = o.ops + (o.lu == null ? 0 : o.lu.ops);
    lu = null;
    touchedCount = 0;
    skippedRows = 0;
    flips = 0;
    artificialProof = false;
    feasibility = false;
    movedLen = 0;
    placed = false; // the copy computes its reduced costs again
    dualsChecked = false;
    checkedWork = 0;
    allocateWork();
  }

  /**
   * Returns a deep copy, which factorizes its basis again when it is first solved.
   *
   * @return the copy
   */
  public RevisedDualSimplex copy() {
    flushReduced();
    return new RevisedDualSimplex(this);
  }

  /**
   * Sets whether the cost perturbation is removed before an optimal solve returns, so that the
   * objective, the values and the duals are those of the costs as given.
   *
   * @param exact whether to remove the perturbation at the end of a solve
   */
  public void setExact(boolean exact) {
    this.exact = exact;
  }

  /**
   * Replaces the objective. The basis stays, so it is still primal feasible and {@link
   * #solvePrimal(int)} goes on from it; the reduced costs are computed again.
   *
   * @param c the new objective over the n columns, minimized
   */
  public void setCost(double[] c) {
    flushReduced();
    System.arraycopy(c, 0, givenCost, 0, n);
    setCosts(true);
    cleaning = false;
    dualPending = false;
    placed = false;
    dualsChecked = false;
    if (factorValid) {
      computeDuals();
    }
  }

  // the costs of the scaled problem, perturbed or not
  private void setCosts(boolean perturb) {
    unshift();
    Random rnd = new Random(seed);
    for (int j = 0; j < n; j++) {
      double c = givenCost[j] * colScale[j];
      trueCost[j] = c;
      cost[j] = perturb ? c + PERTURBATION * (1 + rnd.nextDouble()) * (1 + Math.abs(c)) : c;
    }
    perturbed = perturb;
  }

  // geometric scaling of the columns over the rows given, the rows scaled on the fly
  private void computeColumnScales(int[][] columns, double[][] weights) {
    int k = columns.length;
    double[] rs = new double[k];
    Arrays.fill(rs, 1);
    double[] cmin = new double[n];
    double[] cmax = new double[n];
    for (int pass = 0; pass < SCALE_PASSES; pass++) {
      for (int i = 0; i < k; i++) {
        double mn = Double.POSITIVE_INFINITY;
        double mx = 0;
        for (int e = 0; e < columns[i].length; e++) {
          double v = Math.abs(weights[i][e] * colScale[columns[i][e]]);
          if (v > 0) {
            mn = Math.min(mn, v);
            mx = Math.max(mx, v);
          }
        }
        rs[i] = mx > 0 ? 1 / Math.sqrt(mn * mx) : 1;
      }
      Arrays.fill(cmin, Double.POSITIVE_INFINITY);
      Arrays.fill(cmax, 0);
      for (int i = 0; i < k; i++) {
        for (int e = 0; e < columns[i].length; e++) {
          int j = columns[i][e];
          double v = Math.abs(weights[i][e] * rs[i]);
          if (v > 0) {
            cmin[j] = Math.min(cmin[j], v);
            cmax[j] = Math.max(cmax[j], v);
          }
        }
      }
      for (int j = 0; j < n; j++) {
        colScale[j] = cmax[j] > 0 ? 1 / Math.sqrt(cmin[j] * cmax[j]) : 1;
      }
    }
    // equilibrate the columns: the largest entry of each column near 1
    Arrays.fill(cmax, 0);
    for (int i = 0; i < k; i++) {
      for (int e = 0; e < columns[i].length; e++) {
        int j = columns[i][e];
        cmax[j] = Math.max(cmax[j], Math.abs(weights[i][e] * rs[i] * colScale[j]));
      }
    }
    for (int j = 0; j < n; j++) {
      colScale[j] = powerOfTwo(cmax[j] > 0 ? colScale[j] / cmax[j] : 1);
    }
  }

  // the largest exponent of a scale factor, as in HiGHS: beyond it a column's reduced cost within
  // the tolerance can hide a large change of the objective over its scaled range
  // (var-smallemery-m6j6: a column scaled by 2^-28, the optimum 1e-4 off)
  private static final int MAX_SCALE_EXPONENT =
      Integer.getInteger("org.jacop.jalp.maxScaleExponent", 20);

  // the power of two nearest to v > 0
  private static double powerOfTwo(double v) {
    if (!(v > 0) || Double.isInfinite(v)) {
      return 1;
    }
    int e = (int) Math.round(Math.log(v) / Math.log(2));
    return Math.scalb(1.0, Math.max(-MAX_SCALE_EXPONENT, Math.min(MAX_SCALE_EXPONENT, e)));
  }

  private void allocateWork() {
    rho = new double[m];
    work = new double[m];
    alphaQ = new double[m];
    tau = new double[m];
    rhoIdx = new int[m];
    rhoLen = 0;
    alphaIdx = new int[m];
    alphaLen = 0;
    dseTau = new double[m];
    tauIdx = new int[m];
    tauLen = 0;
    rhs = new double[m];
    rhsIdx = new int[m];
    inRhs = new boolean[m];
    flipTau = new double[m];
    flipIdx = new int[m];
    outside = new int[m];
    outsideRow = new boolean[m];
    outsideLen = 0;
    outsideValid = false;
    alphaRow = new double[cols];
    touched = new int[cols];
    isTouched = new boolean[cols];
    candidate = new int[cols];
    candPivot = new double[cols];
    candRatio = new double[cols];
    candHarris = new double[cols];
    candRange = new double[cols];
    flipped = new int[cols];
    moved = new int[cols];
    isMoved = new boolean[cols];
    movedLen = 0;
    placed = false;
    dualsChecked = false;
    infinite = new int[cols];
    infiniteLen = -1;
  }

  // column j may no longer be at at[]
  private void markMoved(int j) {
    if (!isMoved[j]) {
      isMoved[j] = true;
      moved[movedLen++] = j;
    }
  }

  // the working bounds of column j: its bounds with artificial ones for the infinite ones
  private void workingBounds(int j) {
    lo[j] = boundLo[j] == Double.NEGATIVE_INFINITY ? -big : boundLo[j];
    hi[j] = boundHi[j] == Double.POSITIVE_INFINITY ? big : boundHi[j];
    if (lo[j] > hi[j] && (isArtificial(j, false) || isArtificial(j, true))) {
      // a finite bound beyond the artificial one: the artificial one moves past it
      if (isArtificial(j, false)) {
        lo[j] = Math.min(-big, hi[j] - big);
      } else {
        hi[j] = Math.max(big, lo[j] + big);
      }
    }
  }

  private boolean isArtificial(int j, boolean atUpper) {
    return atUpper
        ? boundHi[j] == Double.POSITIVE_INFINITY
        : boundLo[j] == Double.NEGATIVE_INFINITY;
  }

  // appends rows with basic slacks; the factorization and the values must be rebuilt after
  private void appendRows(int[][] columns, double[][] weights, double[] rowLo, double[] rowHi) {
    unshiftForRows();
    int k = columns.length;
    int m2 = m + k;
    int cols2 = cols + k;
    rowIdx = Arrays.copyOf(rowIdx, m2);
    rowVal = Arrays.copyOf(rowVal, m2);
    rowScale = Arrays.copyOf(rowScale, m2);
    // the entry of each column in the row being merged, or -1
    int[] slot = new int[n];
    Arrays.fill(slot, -1);
    for (int q = 0; q < k; q++) {
      int i = m + q;
      // duplicates merged, zeros dropped
      int[] cs = columns[q].clone();
      double[] ws = weights[q].clone();
      int len = 0;
      for (int e = 0; e < cs.length; e++) {
        int f = slot[cs[e]];
        if (f >= 0) {
          ws[f] += ws[e];
        } else {
          slot[cs[e]] = len;
          cs[len] = cs[e];
          ws[len++] = ws[e];
        }
      }
      for (int e = 0; e < len; e++) {
        slot[cs[e]] = -1;
      }
      int keep = 0;
      for (int e = 0; e < len; e++) {
        if (ws[e] != 0) {
          cs[keep] = cs[e];
          ws[keep++] = ws[e];
        }
      }
      // the row scale: the largest scaled entry of the row near 1
      double r = 1;
      if (scaling) {
        double mx = 0;
        for (int e = 0; e < keep; e++) {
          mx = Math.max(mx, Math.abs(ws[e] * colScale[cs[e]]));
        }
        r = powerOfTwo(mx > 0 ? 1 / mx : 1);
      }
      rowScale[i] = r;
      for (int e = 0; e < keep; e++) {
        ws[e] *= r * colScale[cs[e]];
      }
      rowIdx[i] = Arrays.copyOf(cs, keep);
      rowVal[i] = Arrays.copyOf(ws, keep);
      nonzeros += keep;
      for (int e = 0; e < keep; e++) {
        int j = rowIdx[i][e];
        if (colLen[j] == colIdx[j].length) {
          colIdx[j] = Arrays.copyOf(colIdx[j], colLen[j] * 2);
          colVal[j] = Arrays.copyOf(colVal[j], colLen[j] * 2);
        }
        colIdx[j][colLen[j]] = i;
        colVal[j][colLen[j]++] = rowVal[i][e];
      }
    }
    // the slack of row i is column n + i; the slacks of the old rows keep their columns
    cost = Arrays.copyOf(cost, cols2);
    trueCost = Arrays.copyOf(trueCost, cols2);
    boundLo = Arrays.copyOf(boundLo, cols2);
    boundHi = Arrays.copyOf(boundHi, cols2);
    lo = Arrays.copyOf(lo, cols2);
    hi = Arrays.copyOf(hi, cols2);
    row = Arrays.copyOf(row, cols2);
    upper = Arrays.copyOf(upper, cols2);
    d = Arrays.copyOf(d, cols2);
    at = Arrays.copyOf(at, cols2);
    basis = Arrays.copyOf(basis, m2);
    beta = Arrays.copyOf(beta, m2);
    weight = Arrays.copyOf(weight, m2);
    for (int q = 0; q < k; q++) {
      int s = cols + q;
      double r = rowScale[m + q];
      boundLo[s] = rowLo[q] * r;
      boundHi[s] = rowHi[q] * r;
      workingBounds(s);
      basis[m + q] = s;
      row[s] = m + q;
    }
    weightsFrom = Math.min(weightsFrom, m);
    m = m2;
    cols = cols2;
    factorValid = false;
    betaValid = false;
    allocateWork();
  }

  /**
   * Returns the number of rows.
   *
   * @return the rows
   */
  public int rows() {
    return m;
  }

  /**
   * Returns the number of structural columns.
   *
   * @return the columns
   */
  public int columns() {
    return n;
  }

  /**
   * Returns the pivots made so far.
   *
   * @return the pivots
   */
  public long pivots() {
    return totalPivots;
  }

  /**
   * Sets the crash basis of the first solve, as {@code org.jacop.jalp.crash} does: the slack rows
   * it may give to structural columns are those of equality rows (0), and of ranged rows (1), and
   * of every row with a bound (2); -1 starts from the slack basis. It has no effect after a solve.
   *
   * @param rows the kinds of slack rows the crash may give away, or -1
   */
  public void setCrash(int rows) {
    crashRows = rows;
    crashPending = rows >= 0 && totalPivots == 0;
  }

  // whether the presolve propagates the dual bounds over every column (off in tests of other rules)
  boolean presolveDualBounds = true;

  // whether the presolve removes dependent equations (on in its tests)
  boolean presolveDependent = Presolve.DEPENDENT_RULE;

  /**
   * Sets whether the first solve presolves the problem, as {@code org.jacop.jalp.presolve} does. It
   * has no effect after a solve.
   *
   * @param on whether to presolve
   */
  public void setPresolve(boolean on) {
    presolvePending = on && totalPivots == 0;
  }

  /**
   * Returns the rows of the reduced problem the presolve of the first solve solved, or -1 when it
   * did not run or reduced nothing.
   *
   * @return the rows kept
   */
  public int presolvedRows() {
    return presolvedRows;
  }

  /**
   * Returns the structural columns of the reduced problem the presolve of the first solve solved,
   * or -1 when it did not run or reduced nothing.
   *
   * @return the columns kept
   */
  public int presolvedColumns() {
    return presolvedColumns;
  }

  // the reductions of each kind the presolve made (see Presolve.counts), or null
  int[] presolveReductions() {
    return presolveReductions;
  }

  // the pivots of the reduced problem of the presolve, 0 without one
  long reducedPivots() {
    return reducedPivots;
  }

  /**
   * Returns the structural columns the crash basis of the first solve made basic.
   *
   * @return the crashed columns
   */
  public int crashed() {
    return crashed;
  }

  /**
   * Returns the factorizations made so far.
   *
   * @return the factorizations
   */
  public long factorizations() {
    return factorizations;
  }

  /**
   * Returns the factorizations made because the solves with the updated factors had grown more
   * costly than a fresh factorization.
   *
   * @return those factorizations
   */
  public long refactorsForWork() {
    return refactorsForWork;
  }

  /**
   * Sets the refactorization rule: a positive weight of the work of a factorization against the
   * work of the solves, or 0 for a refactorization every 100 updates.
   *
   * @param weight the weight, or 0
   */
  void setRefactorWeight(double weight) {
    refactorWeight = weight;
    refactorUpdates = weight > 0 ? REFACTOR_UPDATES : FIXED_UPDATES;
  }

  // a sparse operation, with its indirect access, against an update of a dense tableau entry
  private static final long OP_COST = 3;

  /**
   * Returns an estimate of the work done so far, in updates of a dense tableau entry.
   *
   * @return the work
   */
  public long work() {
    return OP_COST * (ops + (lu == null ? 0 : lu.ops));
  }

  /**
   * Returns an estimate of the work of one pivot.
   *
   * @return the work of a pivot
   */
  public long pivotWork() {
    long base = OP_COST * (2L * m + cols);
    return totalPivots == 0 ? base : Math.max(base, work() / totalPivots);
  }

  /**
   * Sets the bounds of a column, structural ({@code j < n}) or slack ({@code n + i}).
   *
   * @param j the column
   * @param min its lower bound, or negative infinity
   * @param max its upper bound, or positive infinity
   */
  public void setBounds(int j, double min, double max) {
    flushReduced();
    double s = j < n ? 1 / colScale[j] : rowScale[j - n];
    double l = min * s;
    double h = max * s;
    if (l == boundLo[j] && h == boundHi[j]) {
      return;
    }
    if ((l == Double.NEGATIVE_INFINITY) != (boundLo[j] == Double.NEGATIVE_INFINITY)
        || (h == Double.POSITIVE_INFINITY) != (boundHi[j] == Double.POSITIVE_INFINITY)) {
      infiniteLen = -1;
    }
    boundLo[j] = l;
    boundHi[j] = h;
    workingBounds(j);
    markMoved(j);
    outsideValid = false;
  }

  /**
   * Solves the problem from the current basis.
   *
   * @param limit the most pivots to make
   * @return {@link #OPTIMAL}, {@link #INFEASIBLE}, {@link #UNBOUNDED} or {@link #LIMIT}
   */
  public int solve(int limit) {
    if (ended) {
      // a new answer: the bases of the solves that the limit cut off before count no more
      guard.reset();
      shiftsRemoved = false;
    }
    shrinkArtificial();
    int status = dualSolve(limit);
    if (provingCosts != null) {
      endProving();
    }
    ended = status != LIMIT;
    if (ended) {
      cleaning = false;
    }
    return status;
  }

  /**
   * Puts the artificial bounds back to their first size at the start of a new answer. An unbounded
   * answer leaves them at their largest (1e14), and the columns that stay nonbasic at them make
   * every later basic value a difference of numbers of that size: after a cut that bounded the
   * problem the optimum was 4.93 instead of 5 (x0 + ... with x0 at -7.5e13 before). They grow again
   * when the objective pulls on them.
   */
  private void shrinkArtificial() {
    if (!ended || big == BIG_START) {
      return;
    }
    flushReduced();
    big = BIG_START;
    if (infiniteLen < 0) {
      listInfinite();
    }
    for (int k = 0; k < infiniteLen; k++) {
      int j = infinite[k];
      workingBounds(j);
      markMoved(j);
    }
    betaValid = false;
    outsideValid = false;
  }

  private int dualSolve(int limit) {
    infeasibleRow = -1;
    boundRay = null;
    outsideValid = false;
    clearSkipped();
    if (feasibility) {
      feasibility = false;
      setCosts(true);
      if (factorValid) {
        computeDuals();
      }
    }
    if (exact && !perturbed && !cleaning) {
      setCosts(true);
      computeDuals();
    }
    if (presolvePending) {
      presolvePending = false;
      if (totalPivots == 0 && m >= PRESOLVE_ROWS) {
        limit -= presolve(limit);
        crashPending = crashPending && totalPivots == 0;
      }
    } else if (reducedLp != null) {
      long before = totalPivots;
      int status = reducedLp.solve(limit);
      accountReduced();
      limit -= (int) (totalPivots - before);
      if (status != LIMIT) {
        endReduced(status);
      }
    }
    if (reducedLp != null) {
      return LIMIT;
    }
    if (presolveInfeasible) {
      presolveInfeasible = false;
      if (boundProof()) {
        return INFEASIBLE;
      }
      startProving();
    }
    if (crashPending) {
      crashPending = false;
      if (totalPivots == 0) {
        crash();
      }
    }
    if (!factorValid) {
      factorize();
    }
    if (placed) {
      placeMoved();
    } else {
      placeNonbasic();
    }
    updateBeta();
    if (Trace.OUT != null && traceStart) {
      traceStart = false;
      traceStart();
    }
    for (int iter = 0; iter < limit; iter++) {
      ops += 3L * m;
      int r = leavingRow();
      if (r < 0) {
        pivotsLeft = limit - iter;
        int status = atOptimum();
        if (status >= 0) {
          return status;
        }
        continue;
      }
      int p = basis[r];
      // the basic columns are held to their own bounds, never to artificial ones
      boolean toLower = beta[r] < boundLo[p];
      rhoLen = unitRow(r, rho, rhoIdx, rhoLen);
      pivotRow();
      int q = enteringColumn(toLower, toLower ? boundLo[p] - beta[r] : beta[r] - boundHi[p]);
      if (q == NO_NUMBER) {
        clearTouched();
        return LIMIT;
      }
      q = unlessCycling(r, p, q);
      if (q < 0) {
        clearTouched();
        if (artificialProof) {
          // the proof rests on a column at an artificial bound that the objective pulls on:
          // enlarge them and go on, and when they are at their largest drop the objective to
          // tell an infeasible problem from an unbounded one
          if (!enlarge()) {
            if (feasibility) {
              return LIMIT;
            }
            feasibility = true;
            Arrays.fill(cost, 0);
            computeDuals();
            placeNonbasic();
            updateBeta();
          }
          continue;
        }
        if (!proofHolds(r)) {
          if (lu.updates() > 0) {
            // a proof from updated factors that does not hold on its own: confirm it with fresh
            // factors and basic values
            refactor();
            continue;
          }
          // no proof on fresh factors either: the row's violation is round-off (qap15: two equal
          // rows, rho their difference, the range of the combination [0, 0]); the row is left
          // out of the choice of leaving rows until the end of the solve
          skipped[r] = true;
          skippedRows++;
          // leaving a row out is no step of the limit: the rows left out are taken back at the
          // next call, and a solve called with a limit of one pivot left out the same row at
          // every call and never ended; each row is left out at most once per call
          if (limit < Integer.MAX_VALUE) {
            limit++;
          }
          continue;
        }
        infeasibleRow = r;
        return INFEASIBLE;
      }
      clear(alphaQ, alphaIdx, alphaLen);
      alphaLen = lu.ftran(rhs, rhsIdx, columnInto(q, rhs, rhsIdx), alphaQ, alphaIdx, true);
      double fromRow = alphaRow[q];
      double fromColumn = alphaQ[r];
      if (lu.updates() > 0
          && Math.abs(fromRow - fromColumn) > PIVOT_AGREEMENT * (1 + Math.abs(fromColumn))) {
        // the updates drifted: start again from a fresh factorization
        clearTouched();
        refactor();
        continue;
      }
      if (flips > 0) {
        flipBounds();
      }
      // the primal step: x_q moves until x_p reaches the bound it leaves at
      double bound = toLower ? lo[p] : hi[p];
      double theta = (beta[r] - bound) / fromColumn;
      double xq = (upper[q] ? hi[q] : lo[q]) + theta;
      if (theta != 0) {
        for (int k = 0; k < alphaLen; k++) {
          int i = alphaIdx[k];
          beta[i] -= alphaQ[i] * theta;
        }
      }
      beta[r] = xq;
      // the dual step along the row of the tableau
      double thetaD = d[q] / fromRow;
      for (int t = 0; t < touchedCount; t++) {
        int j = touched[t];
        d[j] -= thetaD * alphaRow[j];
      }
      d[p] = -thetaD;
      d[q] = 0;
      placed = false;
      dualsChecked = false;
      // the steepest-edge weights, from tau = B^-1 rho
      double wr = 0;
      for (int k = 0; k < rhoLen; k++) {
        int i = rhoIdx[k];
        wr += rho[i] * rho[i];
        rhs[i] = rho[i];
        rhsIdx[k] = i;
      }
      clear(dseTau, tauIdx, tauLen);
      tauLen = lu.ftran(rhs, rhsIdx, rhoLen, dseTau, tauIdx, false);
      for (int k = 0; k < alphaLen; k++) {
        int i = alphaIdx[k];
        if (i != r) {
          double f = alphaQ[i] / fromColumn;
          weight[i] = Math.max(weight[i] + f * (f * wr - 2 * dseTau[i]), 1e-12);
        }
      }
      weight[r] = Math.max(wr / (fromColumn * fromColumn), 1e-12);
      clearTouched();
      boolean stable = lu.update(r);
      guard.pivoted(p, q);
      basis[r] = q;
      row[q] = r;
      row[p] = -1;
      upper[p] = !toLower;
      at[p] = bound;
      totalPivots++;
      if (Trace.OUT != null) {
        Trace.pivot(traceSolve, totalPivots, feasibility ? 1 : 2, q, p, r, theta, thetaD, fromRow);
      }
      if (outsideValid) {
        for (int k = 0; k < alphaLen; k++) {
          noteRow(alphaIdx[k]);
        }
        noteRow(r);
      }
      if (!stable
          || lu.updates() >= refactorUpdates
          || lu.updateNonzeros() > REFACTOR_FILL * (lu.factorNonzeros + m)
          || solvesOutgrowFactor()) {
        refactor();
      }
    }
    return LIMIT;
  }

  // bases seen in the last pivots of a solve (by hash), and how many pivots went back to one
  private static final int CYCLE_WINDOW = 32;
  private static final int CYCLE_REPEATS = 20;
  private final CycleGuard guard = new CycleGuard();

  /**
   * The entering column q for leaving row r (basic column p), or -1 when the pivot would go back to
   * a recent basis of a simplex that is going round them ({@link CycleGuard}): the row is outside
   * its bounds by round-off of huge values (free columns at artificial bounds of 1e12, parallel
   * rows: their two slacks swapped forever), so it is left out like a row without a proof and
   * checked again on fresh factors at the end.
   */
  private int unlessCycling(int r, int p, int q) {
    if (q < 0 || !guard.goesBack(p, q)) {
      return q;
    }
    skipped[r] = true;
    skippedRows++;
    guard.leftRow = true;
    guard.rowsLeft++;
    // no row of the basis inverse, so no proof of infeasibility
    clear(rho, rhoIdx, rhoLen);
    rhoLen = 0;
    return -1;
  }

  /**
   * Detects a simplex that goes round the same few bases: a hash of the set of basic columns (a sum
   * of a mixed hash per column, taken again after each factorization, which may replace columns)
   * for each of the last {@link #CYCLE_WINDOW} pivots. From {@link #CYCLE_REPEATS} pivots back to
   * one of them until the answer is returned, the solve is cycling. The pivots of a solve that
   * makes progress, with costs or bounds perturbed, do not come back to a basis.
   */
  private final class CycleGuard {
    private final long[] recent = new long[CYCLE_WINDOW];
    private int next;
    private int count;
    private int repeats;
    private long hash;
    private long hashedAt = -1;
    // rows left out since the last answer, and over the life of this simplex: rows left out and
    // solves that ended at their limit because one of them was still outside on fresh factors
    private boolean leftRow;
    private long rowsLeft;
    private long endsAtLimit;

    void reset() {
      next = 0;
      count = 0;
      repeats = 0;
      hashedAt = -1;
      leftRow = false;
    }

    boolean cycling() {
      return repeats >= CYCLE_REPEATS;
    }

    // the entering column q of the primal simplex, or -1 when it is cycling
    int entering(int q) {
      return cycling() ? -1 : q;
    }

    // the hash of the basis after q replaces p
    private long after(int p, int q) {
      if (hashedAt != factorizations) {
        hashedAt = factorizations;
        hash = 0;
        for (int k = 0; k < m; k++) {
          hash += mix(basis[k]);
        }
        ops += m;
      }
      return hash - mix(p) + mix(q);
    }

    private boolean seen(long h) {
      for (int k = 0; k < Math.min(count, CYCLE_WINDOW); k++) {
        if (recent[k] == h) {
          return true;
        }
      }
      return false;
    }

    // whether the solve is cycling and q replacing p goes back to a recent basis
    boolean goesBack(int p, int q) {
      return cycling() && seen(after(p, q));
    }

    // q replaces p in the basis (called before basis[] changes)
    void pivoted(int p, int q) {
      long h = after(p, q);
      if (seen(h)) {
        repeats++;
      }
      hash = h;
      recent[next] = h;
      next = (next + 1) % CYCLE_WINDOW;
      count++;
    }
  }

  // a 64-bit mix of a column index (the finaliser of SplitMix64)
  private static long mix(int j) {
    long z = (j + 1) * 0x9E3779B97F4A7C15L;
    z = (z ^ (z >>> 30)) * 0xBF58476D1CE4E5B9L;
    z = (z ^ (z >>> 27)) * 0x94D049BB133111EBL;
    return z ^ (z >>> 31);
  }

  // rows the cycle guard left out, and solves ended at their limit because of one (tests, stats)
  long cycleRowsLeft() {
    return guard.rowsLeft;
  }

  long cycleLimits() {
    return guard.endsAtLimit;
  }

  // the relative size of reduced costs taken as round-off; 0 turns this off (tests of CycleGuard)
  // whether the leaving row is chosen by gap^1.2 / weight, for tests
  boolean linearScore() {
    return linearScore;
  }

  void setLinearScore(boolean on) {
    linearScore = on;
  }

  void setRoundOff(double r) {
    roundOffShare = r;
  }

  // true when the solves with the updated factors cost more per pivot than a fresh factorization
  // would cost spread over the pivots since: the average work per pivot, factorization included,
  // is then past its minimum (Chvatal's rule: with a solve cost growing by b per update and a
  // factorization of cost F the minimum is at sqrt(2F/b) updates)
  private boolean solvesOutgrowFactor() {
    if (refactorWeight <= 0) {
      return false;
    }
    if (workOf != lu) {
      // fresh factors: everything up to the end of this first pivot belongs to the factorization
      workOf = lu;
      factorWork = lu.ops + lu.build;
      workMark = lu.ops;
      pivotWork = 0;
      recentWork = -1;
      return false;
    }
    long w = lu.ops - workMark;
    workMark = lu.ops;
    pivotWork += w;
    recentWork = recentWork < 0 ? w : recentWork + RECENT_WEIGHT * (w - recentWork);
    int k = lu.updates() - 1;
    if (k >= REFACTOR_MIN && recentWork * k > refactorWeight * factorWork + pivotWork) {
      refactorsForWork++;
      return true;
    }
    return false;
  }

  // whether the factors are those of the current basis with no update, nothing left out for
  // singularity and every dual steepest-edge weight known: factorize() would build them again
  private boolean factorFresh() {
    return reuseFreshFactors
        && factorValid
        && lu.updates() == 0
        && lu.replacedPos.length == 0
        && weightsFrom >= m;
  }

  // false: the skipped-row check factorizes again even when the factors are fresh (tests)
  void setReuseFreshFactors(boolean reuse) {
    reuseFreshFactors = reuse;
  }

  // skipped-row checks done on the factors at hand instead of new ones (tests, stats)
  long refreshedFromFactors() {
    return refreshedFromFactors;
  }

  private void refactor() {
    factorize();
    placeNonbasic();
    updateBeta();
  }

  // at a primal feasible basis: the status to return, or -1 to go on pivoting
  private int atOptimum() {
    if (skippedRows > 0 && !skippedRowsHold()) {
      return LIMIT;
    }
    if (provingCosts != null) {
      // feasible after all: on with the costs from this basis
      endProving();
      placeNonbasic();
      updateBeta();
      return -1;
    }
    if (feasibility) {
      // feasible, but the objective pulled a column past every artificial bound
      return UNBOUNDED;
    }
    if (exact && perturbed) {
      // the costs as given: the columns whose reduced cost changed sign move to their other bound
      boolean shifted = costShifts > 0;
      cleaning = true;
      setCosts(false);
      computeDuals();
      if (shifted && primalCleanUp()) {
        return LIMIT;
      }
      placeNonbasic();
      updateBeta();
      return -1;
    }
    if (costShifts > 0) {
      // the optimum of the shifted costs: the shifts go, and the dual simplex goes on without
      // new ones (a reduced problem of the presolve must end optimal for the costs that the whole
      // problem has, or the whole problem starts far from its optimum: brazil3)
      unshift();
      shiftsRemoved = true;
      computeDuals();
      if (primalCleanUp()) {
        return LIMIT;
      }
      placeNonbasic();
      updateBeta();
      return -1;
    }
    // the reduced costs checked since the last pivot on the same factors are the same again
    if (lu.updates() > 0) {
      if (dualsChecked) {
        ops += checkedWork;
      } else if (!dualsHold()) {
        return -1;
      }
    }
    return artificialBoundsHold();
  }

  /**
   * Whether the rows left out as round-off hold on fresh basic values, or have no proof of
   * infeasibility on fresh factors either; then their violation is round-off and the solve ends as
   * if they held (two equal rows and free columns at artificial bounds of 1e12: the basic slack of
   * one row off by 2e-5, the combination of the rows 0 over every column). A row with a proof stops
   * the solve at its limit (false), and so does any row still outside after {@link CycleGuard} left
   * rows out in this answer.
   */
  private boolean skippedRowsHold() {
    clearSkipped();
    if (factorFresh()) {
      // the factors are those a new factorization of this basis would build: only the duals,
      // the places of the nonbasic columns and the basic values are computed again
      // (unit-commitment L10, -f: 34,077 of 34,085 checks, 16 % of the run in factorizations)
      refreshedFromFactors++;
      computeDuals();
      placeNonbasic();
      betaValid = false;
      updateBeta();
    } else {
      refactor();
    }
    for (int r = leavingRow(); r >= 0; r = leavingRow()) {
      rhoLen = unitRow(r, rho, rhoIdx, rhoLen);
      if (proofHolds(r)) {
        clearSkipped();
        return false;
      }
      if (guard.leftRow) {
        // a row is still outside after the cycle guard left rows out: that may be a real cycle,
        // not round-off, so no answer rather than a point outside a row (fuzzer seed 36935, the
        // case the guard was made for, ends here: rows off by 2.4e-5 and 6e-6 next to free
        // columns at 1e12, where the size of the terms says nothing about the LU's round-off)
        guard.endsAtLimit++;
        clearSkipped();
        return false;
      }
      skipped[r] = true;
      skippedRows++;
    }
    clearSkipped();
    return true;
  }

  // OPTIMAL unless a nonbasic column at an artificial bound is pulled on by the objective: the
  // bounds are too close (-1 to go on, UNBOUNDED when they cannot grow)
  private int artificialBoundsHold() {
    if (infiniteLen < 0) {
      listInfinite();
    }
    for (int k = 0; k < infiniteLen; k++) {
      int j = infinite[k];
      if (row[j] < 0
          && isArtificial(j, upper[j])
          && lo[j] != hi[j]
          && (upper[j] ? d[j] < -DUAL_TOL : d[j] > DUAL_TOL)) {
        return pulledColumn(j);
      }
    }
    return OPTIMAL;
  }

  private int pulledColumn(int j) {
    if (perturbed && !trueCostsPull(j)) {
      // only the perturbation pulls (a column with no cost, alone or with basic columns of no
      // cost): it and the basic columns of its ray keep their costs as given, as in the primal
      // simplex, instead of the bounds growing until the answer is UNBOUNDED (min x1, x1 >= 1, a
      // free column x0 in no row: UNBOUNDED at x0 = -1e14)
      unperturbRay(j);
      computeDuals();
      return -1;
    }
    return enlarge() ? -1 : UNBOUNDED;
  }

  /**
   * Whether the reduced costs, computed again from the duals of the current factors, still place
   * every nonbasic column at the bound it is at. The reduced costs kept up by the pivots drift, and
   * a column whose sign changed would leave the solution not optimal (var-smallemery-m6j6: a column
   * at its lower bound with reduced cost -1.12, the objective 1e-4 off); when one moved, the basic
   * values follow and the pivots go on.
   */
  private boolean dualsHold() {
    long before = ops + (lu == null ? 0 : lu.ops);
    computeDuals();
    boolean held = true;
    for (int j = 0; j < cols; j++) {
      if (row[j] < 0 && (upper[j] ? d[j] > DUAL_TOL : d[j] < -DUAL_TOL)) {
        held = false;
      }
    }
    if (!held) {
      placeNonbasic();
      updateBeta();
    }
    dualsChecked = held;
    checkedWork = ops + (lu == null ? 0 : lu.ops) - before;
    return held;
  }

  // whether the costs as given pull nonbasic column j, at an artificial bound, further out: its
  // reduced cost for them, over the column of the tableau left in alphaQ for unperturbRay
  private boolean trueCostsPull(int j) {
    clear(alphaQ, alphaIdx, alphaLen);
    alphaLen = lu.ftran(rhs, rhsIdx, columnInto(j, rhs, rhsIdx), alphaQ, alphaIdx, true);
    double z = j < n ? trueCost[j] : 0;
    for (int k = 0; k < alphaLen; k++) {
      int i = alphaIdx[k];
      z -= trueCost[basis[i]] * alphaQ[i];
    }
    return upper[j] ? z < -DUAL_TOL : z > DUAL_TOL;
  }

  private void listInfinite() {
    infiniteLen = 0;
    for (int j = 0; j < cols; j++) {
      if (isArtificial(j, false) || isArtificial(j, true)) {
        infinite[infiniteLen++] = j;
      }
    }
  }

  // enlarges the artificial bounds; false when they are at their largest
  private boolean enlarge() {
    if (big * BIG_GROWTH > BIG_MAX) {
      return false;
    }
    big *= BIG_GROWTH;
    for (int j = 0; j < cols; j++) {
      workingBounds(j);
    }
    betaValid = false;
    if (!factorValid) {
      factorize();
    }
    placeNonbasic();
    updateBeta();
    return true;
  }

  /**
   * Returns the row of the basis inverse that proved infeasibility (a Farkas ray over the rows).
   *
   * @return the multipliers of the rows
   */
  public double[] farkas() {
    flushReduced();
    if (boundRay != null) {
      double[] y = new double[m];
      for (int i = 0; i < m; i++) {
        y[i] = boundRay[i] * rowScale[i];
      }
      return y;
    }
    return inverseRow(infeasibleRow);
  }

  /**
   * Returns whether the last solve proved infeasibility by bound propagation over the rows (see
   * {@link BoundProof}), without a basis; {@link #farkas()} then gives that proof.
   *
   * @return whether the proof of the last solve came from bound propagation
   */
  public boolean provedByBounds() {
    return boundRay != null;
  }

  // the presolve saw infeasibility that bound propagation does not prove: the dual simplex looks
  // for the proof with no costs, where every basis is dual feasible and no pivot is spent on the
  // objective (gosh: 11,136 pivots, 3.6 s, with the costs; 0.6 s without)
  private void startProving() {
    provingCosts = givenCost.clone();
    Arrays.fill(givenCost, 0);
    setCosts(true);
    cleaning = false;
    placed = false;
    dualsChecked = false;
    if (factorValid) {
      computeDuals();
    }
  }

  // the costs as given again
  private void endProving() {
    System.arraycopy(provingCosts, 0, givenCost, 0, n);
    provingCosts = null;
    setCosts(true);
    cleaning = false;
    placed = false;
    dualsChecked = false;
    if (factorValid) {
      computeDuals();
    }
  }

  // a proof of infeasibility by bound propagation over the whole problem, as the presolve found
  private boolean boundProof() {
    BoundProof b = new BoundProof(n, rowIdx, rowVal, colIdx, colLen, boundLo, boundHi);
    double[] y = {};
    if (reducedRay != null && b.holds(reducedRay)) {
      y = reducedRay;
    }
    reducedRay = null;
    if (y.length == 0) {
      y = b.run();
    }
    ops += b.work();
    if (PRESOLVE_TRACE) {
      System.err.println("bound proof " + (y.length > 0) + " work " + b.work());
    }
    if (y.length == 0) {
      return false;
    }
    boundRay = y;
    return true;
  }

  /**
   * Returns a row of the basis inverse for the problem as given, scaled so that the basic column of
   * the row has coefficient one in the combination {@code y (A x - s)}.
   *
   * @param r the row of the basis
   * @return the multipliers of the rows
   */
  public double[] inverseRow(int r) {
    flushReduced();
    if (!factorValid) {
      factorize();
    }
    double[] y = new double[m];
    int[] yi = new int[m];
    int len = unitRow(r, y, yi, 0);
    int p = basis[r];
    double f = p < n ? colScale[p] : 1 / rowScale[p - n];
    for (int k = 0; k < len; k++) {
      int i = yi[k];
      y[i] *= rowScale[i] * f;
    }
    return y;
  }

  /**
   * Returns the duals {@code c_B B^-1} of the rows for the costs the last solve ended with.
   *
   * @return the duals by row
   */
  public double[] duals() {
    flushReduced();
    return duals(cost);
  }

  /**
   * Returns the duals {@code c_B B^-1} of the rows for the costs as given, over the basis the last
   * solve ended with. Without {@link #setExact(boolean)} that basis is optimal for the perturbed
   * costs; these duals are free of the perturbation, and their reduced costs are off by at most the
   * perturbation.
   *
   * @return the duals by row
   */
  public double[] givenDuals() {
    flushReduced();
    return duals(trueCost);
  }

  private double[] duals(double[] c) {
    if (!factorValid) {
      factorize();
    }
    double[] y = new double[m];
    double[] z = new double[m];
    for (int k = 0; k < m; k++) {
      z[k] = c[basis[k]];
    }
    lu.btran(z, y);
    for (int i = 0; i < m; i++) {
      y[i] *= rowScale[i];
    }
    return y;
  }

  /**
   * Returns the objective of the current solution for the costs as given.
   *
   * @return the objective
   */
  public double objective() {
    flushReduced();
    double z = 0;
    for (int j = 0; j < n; j++) {
      if (givenCost[j] != 0) {
        z += givenCost[j] * value(j);
      }
    }
    return z;
  }

  /**
   * Returns the value of a column, structural ({@code j < n}) or slack ({@code n + i}).
   *
   * @param j the column
   * @return its value
   */
  public double value(int j) {
    flushReduced();
    double v = row[j] >= 0 ? beta[row[j]] : upper[j] ? hi[j] : lo[j];
    return j < n ? v * colScale[j] : v / rowScale[j - n];
  }

  /**
   * A basis saved by {@link #saveBasis}: the basic column of each row, the bound of each nonbasic
   * column, and the steepest-edge weights. It holds for the rows of the simplex when it was saved
   * and for the rows added since, whose slacks it makes basic.
   */
  public static final class Basis {
    private final RevisedDualSimplex owner;
    private final long epoch;
    private final int[] basic;
    private final boolean[] atUpper;
    private final double[] weights;
    private final int weightsKnown;

    private Basis(RevisedDualSimplex s) {
      owner = s;
      epoch = s.rowEpoch;
      basic = Arrays.copyOf(s.basis, s.m);
      atUpper = Arrays.copyOf(s.upper, s.cols);
      weights = Arrays.copyOf(s.weight, s.m);
      weightsKnown = Math.min(s.weightsFrom, s.m);
    }

    /**
     * Returns the number of rows the basis is for.
     *
     * @return the rows
     */
    public int rows() {
      return basic.length;
    }
  }

  /**
   * Saves the current basis, to be restored by {@link #restoreBasis} after the bounds have moved
   * far from those it was optimal for (a restart, a long backjump).
   *
   * @return the basis
   */
  public Basis saveBasis() {
    flushReduced();
    ops += cols + 2L * m;
    return new Basis(this);
  }

  /**
   * Makes a saved basis the current one. The slacks of the rows added since it was saved are basic,
   * so the basis stays nonsingular and dual feasible, as it was when it was saved; the next solve
   * factorizes it. A basis saved before rows were removed, or by another simplex, is not restored.
   *
   * @param b the basis
   * @return whether it was restored
   */
  public boolean restoreBasis(Basis b) {
    flushReduced();
    if (b.owner != this || b.epoch != rowEpoch || b.basic.length > m) {
      return false;
    }
    int k = b.basic.length;
    ops += cols + 2L * m;
    Arrays.fill(row, 0, cols, -1);
    System.arraycopy(b.basic, 0, basis, 0, k);
    for (int r = k; r < m; r++) {
      basis[r] = n + r;
    }
    for (int r = 0; r < m; r++) {
      row[basis[r]] = r;
    }
    System.arraycopy(b.atUpper, 0, upper, 0, b.atUpper.length);
    Arrays.fill(upper, b.atUpper.length, cols, false);
    System.arraycopy(b.weights, 0, weight, 0, k);
    // the weights of the rows added since are computed again at the factorization
    weightsFrom = b.weightsKnown;
    factorValid = false;
    betaValid = false;
    outsideValid = false;
    placed = false;
    dualsChecked = false;
    infeasibleRow = -1;
    boundRay = null;
    return true;
  }

  /**
   * Returns the row of the basis a column is basic in, or -1.
   *
   * @param j the column
   * @return its row, or -1 when it is nonbasic
   */
  public int basicRow(int j) {
    flushReduced();
    return row[j];
  }

  /**
   * Adds rows, with basic slacks.
   *
   * @param columns the columns of each row
   * @param weights the weights of each row
   * @param rowLo the lower bounds of the rows
   * @param rowHi the upper bounds of the rows
   */
  public void addRows(int[][] columns, double[][] weights, double[] rowLo, double[] rowHi) {
    flushReduced();
    if (columns.length > 0) {
      appendRows(columns, weights, rowLo, rowHi);
    }
  }

  /**
   * Removes rows whose slacks are basic. Their slacks leave with them, the basis of the other rows
   * stays, and so does dual feasibility; a row whose slack is nonbasic is kept.
   *
   * @param rows the rows to remove
   * @return the old row of each new row, or null when no row was removed
   */
  public int[] removeRows(int[] rows) {
    flushReduced();
    unshiftForRows();
    boolean[] gone = new boolean[m];
    int removed = 0;
    for (int i : rows) {
      if (i >= 0 && i < m && !gone[i] && row[n + i] >= 0) {
        gone[i] = true;
        removed++;
      }
    }
    if (removed == 0) {
      return null;
    }
    int m2 = m - removed;
    int cols2 = cols - removed;
    int[] newRow = new int[m]; // old row to new row, or -1
    int[] oldRow = new int[m2];
    int k = 0;
    for (int i = 0; i < m; i++) {
      if (gone[i]) {
        newRow[i] = -1;
      } else {
        newRow[i] = k;
        oldRow[k++] = i;
      }
    }
    // the positions of the basis: the positions of the removed slacks go, the others keep order
    int[] newPos = new int[m];
    int[] basis2 = new int[m2];
    double[] beta2 = new double[m2];
    double[] weight2 = new double[m2];
    k = 0;
    for (int r = 0; r < m; r++) {
      int j = basis[r];
      if (j >= n && gone[j - n]) {
        newPos[r] = -1;
        continue;
      }
      newPos[r] = k;
      basis2[k] = j < n ? j : n + newRow[j - n];
      beta2[k] = beta[r];
      weight2[k++] = weight[r];
    }
    double[] cost2 = new double[cols2];
    double[] trueCost2 = new double[cols2];
    double[] boundLo2 = new double[cols2];
    double[] boundHi2 = new double[cols2];
    double[] lo2 = new double[cols2];
    double[] hi2 = new double[cols2];
    boolean[] upper2 = new boolean[cols2];
    double[] d2 = new double[cols2];
    double[] at2 = new double[cols2];
    int[] row2 = new int[cols2];
    for (int j = 0; j < cols; j++) {
      int j2;
      if (j < n) {
        j2 = j;
      } else if (gone[j - n]) {
        continue;
      } else {
        j2 = n + newRow[j - n];
      }
      cost2[j2] = cost[j];
      trueCost2[j2] = trueCost[j];
      boundLo2[j2] = boundLo[j];
      boundHi2[j2] = boundHi[j];
      lo2[j2] = lo[j];
      hi2[j2] = hi[j];
      upper2[j2] = upper[j];
      d2[j2] = d[j];
      at2[j2] = at[j];
      row2[j2] = row[j] >= 0 ? newPos[row[j]] : -1;
    }
    int[][] rowIdx2 = new int[m2][];
    double[][] rowVal2 = new double[m2][];
    double[] rowScale2 = new double[m2];
    for (int i = 0; i < m2; i++) {
      rowIdx2[i] = rowIdx[oldRow[i]];
      rowVal2[i] = rowVal[oldRow[i]];
      rowScale2[i] = rowScale[oldRow[i]];
    }
    rowIdx = rowIdx2;
    rowVal = rowVal2;
    rowScale = rowScale2;
    nonzeros = 0;
    Arrays.fill(colLen, 0);
    for (int i = 0; i < m2; i++) {
      nonzeros += rowIdx[i].length;
      for (int e = 0; e < rowIdx[i].length; e++) {
        int j = rowIdx[i][e];
        if (colLen[j] == colIdx[j].length) {
          colIdx[j] = Arrays.copyOf(colIdx[j], colLen[j] * 2 + 1);
          colVal[j] = Arrays.copyOf(colVal[j], colLen[j] * 2 + 1);
        }
        colIdx[j][colLen[j]] = i;
        colVal[j][colLen[j]++] = rowVal[i][e];
      }
    }
    // weights not known yet are all computed again
    weightsFrom = weightsFrom < m ? 0 : m2;
    basis = basis2;
    beta = beta2;
    weight = weight2;
    cost = cost2;
    trueCost = trueCost2;
    boundLo = boundLo2;
    boundHi = boundHi2;
    lo = lo2;
    hi = hi2;
    upper = upper2;
    d = d2;
    at = at2;
    row = row2;
    m = m2;
    cols = cols2;
    factorValid = false;
    infeasibleRow = -1;
    boundRay = null;
    rowEpoch++;
    allocateWork();
    return oldRow;
  }

  // x += f times the column j of [A -I]
  private void addColumn(int j, double f, double[] x) {
    if (f == 0) {
      return;
    }
    if (j < n) {
      int[] ci = colIdx[j];
      double[] cv = colVal[j];
      for (int e = 0; e < colLen[j]; e++) {
        x[ci[e]] += f * cv[e];
      }
    } else {
      x[j - n] -= f;
    }
  }

  // the row r of B^-1 into y, whose yn nonzeros listed in yi are cleared first; returns the
  // number of its nonzeros, listed in yi by row
  private int unitRow(int r, double[] y, int[] yi, int yn) {
    clear(y, yi, yn);
    rhs[r] = 1;
    rhsIdx[0] = r;
    int len = lu.btran(rhs, rhsIdx, 1, y, yi);
    Arrays.sort(yi, 0, len);
    return len;
  }

  private static void clear(double[] y, int[] yi, int yn) {
    for (int k = 0; k < yn; k++) {
      y[yi[k]] = 0;
    }
  }

  // the flipped columns move to their other bounds, and the basic values with them: the sum of
  // the flipped columns is listed in rhs, and its ftran gives the rows whose values move, which
  // also keep up the rows outside their bounds
  private void flipBounds() {
    int len = 0;
    for (int k = 0; k < flips; k++) {
      int j = flipped[k];
      double old = upper[j] ? hi[j] : lo[j];
      upper[j] = !upper[j];
      double now = upper[j] ? hi[j] : lo[j];
      at[j] = now;
      len = addListed(j, now - old, len);
    }
    for (int k = 0; k < len; k++) {
      inRhs[rhsIdx[k]] = false;
    }
    int yn = lu.ftranFlips(rhs, rhsIdx, len, flipTau, flipIdx);
    for (int k = 0; k < yn; k++) {
      int i = flipIdx[k];
      beta[i] -= flipTau[i];
      flipTau[i] = 0;
    }
    if (outsideValid) {
      for (int k = 0; k < yn; k++) {
        noteRow(flipIdx[k]);
      }
    }
    ops += len + yn;
  }

  // rhs += f times the column j of [A -I], as addColumn, with the rows of rhs listed in rhsIdx
  // (len of them, marked in inRhs); returns the new number of rows listed
  private int addListed(int j, double f, int len) {
    if (f == 0) {
      return len;
    }
    if (j < n) {
      int[] ci = colIdx[j];
      double[] cv = colVal[j];
      for (int e = 0; e < colLen[j]; e++) {
        int i = ci[e];
        if (!inRhs[i]) {
          inRhs[i] = true;
          rhsIdx[len++] = i;
        }
        rhs[i] += f * cv[e];
      }
    } else {
      int i = j - n;
      if (!inRhs[i]) {
        inRhs[i] = true;
        rhsIdx[len++] = i;
      }
      rhs[i] -= f;
    }
    return len;
  }

  // the column j of [A -I] into x, zero before; returns the number of its nonzeros, listed in xi
  private int columnInto(int j, double[] x, int[] xi) {
    if (j >= n) {
      x[j - n] = -1;
      xi[0] = j - n;
      return 1;
    }
    int len = 0;
    int[] ci = colIdx[j];
    double[] cv = colVal[j];
    for (int e = 0; e < colLen[j]; e++) {
      int i = ci[e];
      if (x[i] == 0) {
        xi[len++] = i;
      }
      x[i] += cv[e];
    }
    return len;
  }

  // the row of the tableau rho [A -I] over the nonbasic columns, into alphaRow and touched
  private void pivotRow() {
    touchedCount = 0;
    ops += m;
    // row-wise over the nonzeros of rho, or column-wise over the nonbasic columns when rho is so
    // dense that the rows it touches hold a large share of A
    long rowWork = 0;
    for (int k = 0; k < rhoLen; k++) {
      rowWork += rowIdx[rhoIdx[k]].length + 1;
    }
    if (rowWork * 2 > nonzeros + m) {
      pivotRowByColumns();
      return;
    }
    for (int k = 0; k < rhoLen; k++) {
      int i = rhoIdx[k];
      double ri = rho[i];
      int[] idx = rowIdx[i];
      ops += idx.length;
      double[] val = rowVal[i];
      for (int e = 0; e < idx.length; e++) {
        int j = idx[e];
        if (row[j] < 0) {
          if (!isTouched[j]) {
            isTouched[j] = true;
            touched[touchedCount++] = j;
          }
          alphaRow[j] += ri * val[e];
        }
      }
      int s = n + i;
      if (row[s] < 0) {
        isTouched[s] = true;
        touched[touchedCount++] = s;
        alphaRow[s] = -ri;
      }
    }
  }

  /**
   * Whether rho, the row r of the basis inverse, proves the problem infeasible by itself: the
   * combination {@code rho (A x - s)} is zero for every solution, so it is one when the range of
   * the combination over the true bounds of every column excludes zero. The entries below 1e-11 of
   * the largest are round-off. The other basic columns are taken too: they are zero in it only for
   * an exact rho, and the rho of a nearly singular basis is not (cont4: rho of 1e32 with basic
   * entries up to 1.2e32 proved its feasible presolved LP infeasible). A proof that passes needs no
   * fresh factorization.
   */
  // proofHolds(r) with y as rho, for tests
  boolean proofHolds(int r, double[] y) {
    if (rho.length < m) {
      rho = new double[m];
    }
    System.arraycopy(y, 0, rho, 0, m);
    return proofHolds(r);
  }

  private boolean proofHolds(int r) {
    if (proofAlpha.length < n + m) {
      proofAlpha = new double[n + m];
    }
    double largest = 0;
    for (int j = 0; j < n + m; j++) {
      double a = 0;
      if (j < n) {
        int[] ci = colIdx[j];
        double[] cv = colVal[j];
        for (int e = 0; e < colLen[j]; e++) {
          a += rho[ci[e]] * cv[e];
        }
      } else {
        a = -rho[j - n];
      }
      proofAlpha[j] = a;
      largest = Math.max(largest, Math.abs(a));
    }
    double noise = PROOF_NOISE * largest;
    double min = 0;
    double max = 0;
    double sizeMin = 0;
    double sizeMax = 0;
    for (int j = 0; j < n + m; j++) {
      double a = proofAlpha[j];
      if (Math.abs(a) <= noise) {
        continue;
      }
      double l = boundLo[j];
      double h = boundHi[j];
      double low = a > 0 ? a * l : a * h;
      double high = a > 0 ? a * h : a * l;
      min += low;
      max += high;
      sizeMin += Math.abs(low);
      sizeMax += Math.abs(high);
    }
    // an infinite bound leaves its side unbounded; each side is judged against its own size
    return min > PROOF_MARGIN * (1 + sizeMin) || max < -PROOF_MARGIN * (1 + sizeMax);
  }

  private void pivotRowByColumns() {
    ops += nonzeros + cols;
    for (int j = 0; j < n; j++) {
      if (row[j] < 0) {
        int[] ci = colIdx[j];
        double[] cv = colVal[j];
        double v = 0;
        for (int e = 0; e < colLen[j]; e++) {
          v += rho[ci[e]] * cv[e];
        }
        if (v != 0) {
          isTouched[j] = true;
          touched[touchedCount++] = j;
          alphaRow[j] = v;
        }
      }
    }
    for (int i = 0; i < m; i++) {
      int s = n + i;
      if (row[s] < 0 && rho[i] != 0) {
        isTouched[s] = true;
        touched[touchedCount++] = s;
        alphaRow[s] = -rho[i];
      }
    }
  }

  private void clearTouched() {
    for (int t = 0; t < touchedCount; t++) {
      int j = touched[t];
      isTouched[j] = false;
      alphaRow[j] = 0;
    }
    touchedCount = 0;
  }

  // the entering column of a ratio test over numbers beyond the range of doubles
  private static final int NO_NUMBER = -2;

  /**
   * The dual ratio test with bound flipping over the touched columns. The breakpoints are taken in
   * groups: each pass finds the largest step that keeps every remaining reduced cost within the
   * dual tolerance (Harris), and the group of breakpoints up to it is flipped as a whole while the
   * slope stays positive and every column of the group has a finite range. Otherwise the largest
   * pivot of the group enters.
   *
   * @return the entering column, -1 when the row proves infeasibility, or {@link #NO_NUMBER} when a
   *     ratio is no number
   */
  private int enteringColumn(boolean toLower, double gap) {
    ops += 2L * touchedCount;
    flips = 0;
    artificialProof = false;
    int count = 0;
    for (int t = 0; t < touchedCount; t++) {
      int j = touched[t];
      double alpha = alphaRow[j];
      // moving x_j towards its other bound brings the basic variable back towards the bound it
      // leaves at: with x_B = -sum alpha_j x_j, it rises when x_j rises with alpha_j < 0 or falls
      // with alpha_j > 0
      if (Math.abs(alpha) < PIVOT_TOL || lo[j] == hi[j]) {
        continue;
      }
      if ((upper[j] ? alpha > 0 : alpha < 0) == toLower) {
        candidate[count] = j;
        double pivot = Math.abs(alpha);
        double slack = Math.max(0, upper[j] ? -d[j] : d[j]);
        candPivot[count] = pivot;
        candRatio[count] = slack / pivot;
        candHarris[count] = (slack + DUAL_TOL) / pivot;
        // a column moving to an artificial bound enters rather than flips
        candRange[count] = isArtificial(j, !upper[j]) ? Double.POSITIVE_INFINITY : hi[j] - lo[j];
        count++;
      } else if (isArtificial(j, upper[j]) && Math.abs(d[j]) <= DUAL_TOL) {
        // a column at an artificial bound with no pull on it may move on past that bound
        candidate[count] = j;
        double pivot = Math.abs(alpha);
        candPivot[count] = pivot;
        candRatio[count] = 0;
        candHarris[count] = DUAL_TOL / pivot;
        candRange[count] = Double.POSITIVE_INFINITY;
        count++;
      }
    }
    double slope = gap;
    double stop = PRIMAL_TOL * Math.max(1, gap);
    while (count > 0) {
      ops += count;
      double bound = Double.POSITIVE_INFINITY;
      for (int i = 0; i < count; i++) {
        bound = Math.min(bound, candHarris[i]);
      }
      // the group of breakpoints up to the bound, moved to the front
      int g = 0;
      double drop = 0;
      int pick = -1;
      for (int i = 0; i < count; i++) {
        if (candRatio[i] <= bound) {
          swap(i, g);
          drop += candPivot[g] * candRange[g];
          if (pick < 0 || candPivot[g] > candPivot[pick]) {
            pick = g;
          }
          g++;
        }
      }
      if (g == 0) {
        // a ratio that is no number (reduced costs or pivots beyond the range of doubles) keeps
        // every breakpoint out of the group: the ratio test cannot go on
        flips = 0;
        return NO_NUMBER;
      }
      if (slope - drop <= stop) {
        return candidate[pick];
      }
      // the whole group flips and the slope stays positive
      for (int i = 0; i < g; i++) {
        flipped[flips++] = candidate[i];
      }
      slope -= drop;
      // what is left moves to the front
      System.arraycopy(candidate, g, candidate, 0, count - g);
      System.arraycopy(candPivot, g, candPivot, 0, count - g);
      System.arraycopy(candRatio, g, candRatio, 0, count - g);
      System.arraycopy(candHarris, g, candHarris, 0, count - g);
      System.arraycopy(candRange, g, candRange, 0, count - g);
      count -= g;
      ops += g;
    }
    // every eligible column at its other bound leaves the basic variable outside: infeasible,
    // unless the proof uses another column at an artificial bound (a flipped column never moves
    // to one)
    flips = 0;
    for (int t = 0; t < touchedCount && !artificialProof; t++) {
      int j = touched[t];
      // entries below the pivot tolerance are round-off of entries that cancel
      if (Math.abs(alphaRow[j]) >= PIVOT_TOL && lo[j] != hi[j] && isArtificial(j, upper[j])) {
        artificialProof = (upper[j] ? alphaRow[j] > 0 : alphaRow[j] < 0) != toLower;
      }
    }
    return -1;
  }

  private void swap(int a, int b) {
    int c = candidate[a];
    candidate[a] = candidate[b];
    candidate[b] = c;
    double v = candPivot[a];
    candPivot[a] = candPivot[b];
    candPivot[b] = v;
    v = candRatio[a];
    candRatio[a] = candRatio[b];
    candRatio[b] = v;
    v = candHarris[a];
    candHarris[a] = candHarris[b];
    candHarris[b] = v;
    v = candRange[a];
    candRange[a] = candRange[b];
    candRange[b] = v;
  }

  // the basic row farthest outside its bounds, by dual steepest edge, or -1
  private void clearSkipped() {
    if (skipped.length < m) {
      skipped = new boolean[m];
    } else if (skippedRows > 0) {
      Arrays.fill(skipped, false);
    }
    skippedRows = 0;
  }

  // the leaving row by gap^1.2 / weight in place of gap^2 / weight on LPs shaped like
  // multicommodity networks (org.jacop.jalp.linearScore: auto, on or off)
  private static final String LINEAR_SCORE =
      System.getProperty("org.jacop.jalp.linearScore", "auto");
  private static final double LINEAR_SCORE_POWER = 1.2;
  // the fewest columns for the automatic choice: below them the solves are short either way
  static final int LINEAR_SCORE_COLUMNS = 5000;

  private int leavingRow() {
    if (!outsideValid) {
      outsideLen = 0;
      for (int i = 0; i < m; i++) {
        outsideRow[i] = false;
        noteRow(i);
      }
      outsideValid = true;
      ops += m;
    }
    // the rows outside their bounds, which the pivots keep up, less those back inside; among
    // equal scores the first row, as a pass over all rows would take it
    int r = -1;
    double worst = 0;
    int kept = 0;
    for (int k = 0; k < outsideLen; k++) {
      int i = outside[k];
      int p = basis[i];
      double gap = gap(beta[i], boundLo[p], boundHi[p]);
      if (gap <= 0) {
        outsideRow[i] = false;
        continue;
      }
      outside[kept++] = i;
      if (skippedRows > 0 && skipped[i]) {
        continue;
      }
      double score = (linearScore ? Math.pow(gap, LINEAR_SCORE_POWER) : gap * gap) / weight[i];
      if (score > worst || score == worst && i < r) {
        worst = score;
        r = i;
      }
    }
    ops += outsideLen;
    outsideLen = kept;
    return r;
  }

  // row i joins the rows outside their bounds when its basic value is
  private void noteRow(int i) {
    if (!outsideRow[i]) {
      int p = basis[i];
      if (gap(beta[i], boundLo[p], boundHi[p]) > 0) {
        outsideRow[i] = true;
        outside[outsideLen++] = i;
      }
    }
  }

  private static double gap(double v, double lo, double hi) {
    if (v < lo - PRIMAL_TOL) {
      return lo - v;
    } else if (v > hi + PRIMAL_TOL) {
      return v - hi;
    }
    return 0;
  }

  // puts each nonbasic column at the bound its reduced cost asks for
  private void placeNonbasic() {
    ops += cols;
    for (int j = 0; j < cols; j++) {
      place(j);
    }
    placed = true;
  }

  // places the columns whose bounds changed: the others are placed already
  private void placeMoved() {
    // charged as a pass over all columns, see checkedWork
    ops += cols;
    for (int k = 0; k < movedLen; k++) {
      place(moved[k]);
    }
  }

  private void place(int j) {
    if (row[j] < 0) {
      boolean was = upper[j];
      if (shiftsCost(j)) {
        return;
      }
      if (d[j] > DUAL_TOL) {
        upper[j] = false;
      } else if (d[j] < -DUAL_TOL) {
        upper[j] = true;
      } else if (isArtificial(j, upper[j]) && !isArtificial(j, !upper[j])) {
        // no pull either way: the finite bound
        upper[j] = !upper[j];
      }
      if (upper[j] != was) {
        markMoved(j);
      }
    }
  }

  /**
   * Shifts the cost of nonbasic column j so that its reduced cost is 0 when the sign of the reduced
   * cost, past the dual tolerance by at most SHIFT_MAX, would move it from its finite bound to an
   * artificial one (cost shifting, Koberstein 2005; HiGHS). The reduced costs kept up by the pivots
   * leave slacks of inequality rows a few 1e-9 on the wrong side, and each such move put a value of
   * 1e6 into the basic values: comp07-2idx took 159,258 pivots, its infeasibility up to 1e12. The
   * shifts are part of the perturbation: they go with it at the end of an exact solve.
   */
  private boolean shiftsCost(int j) {
    if (!perturbed || cleaning || shiftsRemoved || SHIFT_MAX <= 0 || lo[j] == hi[j]) {
      return false;
    }
    double v = d[j];
    boolean toArtificial =
        upper[j]
            ? v > DUAL_TOL && isArtificial(j, false) && !isArtificial(j, true)
            : v < -DUAL_TOL && isArtificial(j, true) && !isArtificial(j, false);
    if (!toArtificial || Math.abs(v) > SHIFT_MAX) {
      return false;
    }
    if (shiftAmt.length < cols) {
      shiftAmt = Arrays.copyOf(shiftAmt, cols);
    }
    if (shiftAmt[j] == 0) {
      if (shiftIdx.length == costShifts) {
        shiftIdx = Arrays.copyOf(shiftIdx, Math.max(16, 2 * costShifts));
      }
      shiftIdx[costShifts++] = j;
    }
    shiftAmt[j] -= v;
    cost[j] -= v;
    d[j] = 0;
    return true;
  }

  // takes the cost shifts back; the reduced costs are then those of the costs without them only
  // after computeDuals
  private void unshift() {
    for (int k = 0; k < costShifts; k++) {
      int j = shiftIdx[k];
      cost[j] -= shiftAmt[j];
      shiftAmt[j] = 0;
    }
    costShifts = 0;
  }

  // the shifts go before the rows change, so that they never follow a slack to another row
  private void unshiftForRows() {
    if (costShifts > 0) {
      unshift();
      if (factorValid) {
        computeDuals();
      }
    }
  }

  /**
   * After the cost shifts went: when a column at a finite bound would now move to an artificial
   * one, and the basic values with it, the primal simplex takes such columns in instead, from the
   * basis that is primal feasible, as HiGHS cleans up after removing its cost shifts. The reduced
   * costs are computed again after it.
   *
   * @return true when the primal simplex stopped at the limit of pivots left
   */
  private boolean primalCleanUp() {
    if (!pullsToArtificial()) {
      return false;
    }
    int status = primalPivots(Math.max(1, pivotsLeft));
    if (savedLo != null) {
      restoreBounds();
    }
    placed = false;
    dualsChecked = false;
    if (status == LIMIT) {
      return true;
    }
    // optimal or not, the dual simplex checks the basis again
    computeDuals();
    return false;
  }

  // whether a nonbasic column at a finite bound has a reduced cost that would place it at an
  // artificial one
  private boolean pullsToArtificial() {
    for (int j = 0; j < cols; j++) {
      if (row[j] >= 0 || lo[j] == hi[j]) {
        continue;
      }
      if (upper[j]
          ? d[j] > DUAL_TOL && isArtificial(j, false) && !isArtificial(j, true)
          : d[j] < -DUAL_TOL && isArtificial(j, true) && !isArtificial(j, false)) {
        return true;
      }
    }
    return false;
  }

  // moves the basic values with the nonbasic columns whose values changed since the last call
  private void updateBeta() {
    outsideValid = false;
    if (!betaValid) {
      computeBeta();
      return;
    }
    // only the columns in moved can be off at[]; in order, so the sums are those of a pass over all
    // charged as a pass over all columns, see checkedWork
    ops += cols + m;
    Arrays.sort(moved, 0, movedLen);
    boolean any = false;
    for (int k = 0; k < movedLen; k++) {
      int j = moved[k];
      isMoved[j] = false;
      if (row[j] < 0) {
        double v = upper[j] ? hi[j] : lo[j];
        double delta = v - at[j];
        if (delta != 0) {
          if (!any) {
            Arrays.fill(work, 0);
            any = true;
          }
          addColumn(j, delta, work);
          at[j] = v;
        }
      }
    }
    movedLen = 0;
    if (any) {
      lu.ftran(work, tau);
      for (int i = 0; i < m; i++) {
        beta[i] -= tau[i];
      }
    }
  }

  // x_B = -B^-1 N x_N
  private void computeBeta() {
    betaValid = true;
    for (int k = 0; k < movedLen; k++) {
      isMoved[moved[k]] = false;
    }
    movedLen = 0;
    outsideValid = false;
    ops += cols + m + nonzeros;
    Arrays.fill(work, 0);
    for (int j = 0; j < cols; j++) {
      if (row[j] < 0) {
        double v = upper[j] ? hi[j] : lo[j];
        at[j] = v;
        addColumn(j, v, work);
      }
    }
    lu.ftran(work, beta);
    for (int i = 0; i < m; i++) {
      beta[i] = -beta[i];
    }
  }

  // d_j = c_j - y a_j with y = c_B B^-1, in the scaled problem
  private void computeDuals() {
    if (!factorValid) {
      factorize();
      return;
    }
    ops += nonzeros + cols;
    placed = false;
    dualsChecked = false;
    double[] y = new double[m];
    double[] z = new double[m];
    for (int k = 0; k < m; k++) {
      z[k] = cost[basis[k]];
    }
    lu.btran(z, y);
    for (int j = 0; j < n; j++) {
      if (row[j] >= 0) {
        d[j] = 0;
        continue;
      }
      double s = cost[j];
      int[] ci = colIdx[j];
      double[] cv = colVal[j];
      for (int e = 0; e < colLen[j]; e++) {
        s -= y[ci[e]] * cv[e];
      }
      d[j] = withoutRoundOff(j, s, y);
    }
    for (int i = 0; i < m; i++) {
      d[n + i] = slackReducedCost(i, y);
    }
  }

  // reduced cost s of structural column j, or 0 when it is round-off
  private double withoutRoundOff(int j, double s, double[] y) {
    return Math.abs(s) > DUAL_TOL && Math.abs(s) <= ROUNDOFF_SCAN && isRoundOff(j, s, y) ? 0 : s;
  }

  // the reduced cost of the slack of row i: 0 when it is basic or the value is round-off
  private double slackReducedCost(int i, double[] y) {
    if (row[n + i] >= 0) {
      return 0;
    }
    double c = cost[n + i];
    double s = c + y[i];
    boolean noise =
        Math.abs(s) > DUAL_TOL && Math.abs(s) <= roundOffShare * (Math.abs(c) + Math.abs(y[i]));
    return noise ? 0 : s;
  }

  /**
   * Whether the reduced cost s of structural column j, past the dual tolerance, is round-off of its
   * sum {@code c_j - y a_j}: within ROUNDOFF of the sum of the sizes of its terms. With costs near
   * 1e7 the dual tolerance of 1e-9 is a few units in the last place, and such a reduced cost takes
   * either sign as the basis changes: the dual simplex flipped two parallel columns of a master LP
   * to their artificial bounds and back at every check of its reduced costs, and the primal simplex
   * let two of them enter in turn after every refactorization, both without end.
   */
  private boolean isRoundOff(int j, double s, double[] y) {
    double size = Math.abs(cost[j]);
    int[] ci = colIdx[j];
    double[] cv = colVal[j];
    for (int e = 0; e < colLen[j]; e++) {
      size += Math.abs(y[ci[e]] * cv[e]);
    }
    ops += colLen[j];
    return Math.abs(s) <= roundOffShare * size;
  }

  /**
   * Presolves the problem (see {@link Presolve}), solves the reduced problem from its slack basis
   * with the same perturbed costs, and when that is optimal takes the basis made from it by the
   * postsolve, so that the solve of the whole problem goes on from there.
   *
   * @param limit the most pivots for the reduced problem
   * @return the pivots made
   */
  private int presolve(int limit) {
    Presolve p =
        new Presolve(n, rowIdx, rowVal, colIdx, colVal, colLen, cost, trueCost, boundLo, boundHi);
    p.dualBounds &= presolveDualBounds;
    p.dependent = presolveDependent;
    boolean reduced = p.run();
    presolveReductions = p.counts();
    if (Trace.OUT != null) {
      p.trace();
    }
    ops += p.ops();
    if (PRESOLVE_TRACE) {
      System.err.println(
          "presolve rows "
              + m
              + " -> "
              + p.rowsLeft()
              + " columns "
              + n
              + " -> "
              + p.columnsLeft()
              + " reductions "
              + Arrays.toString(p.counts()));
    }
    if (!reduced) {
      presolveInfeasible = BOUND_PROOF && p.infeasible();
      if (factorValid) {
        // the perturbation of a column may have changed sign
        computeDuals();
      }
      return 0;
    }
    int nr = p.columnsLeft();
    int mr = p.rowsLeft();
    int[][] rc = new int[mr][];
    double[][] rw = new double[mr][];
    p.reducedRows(rc, rw);
    double[] rl = new double[mr];
    double[] rh = new double[mr];
    for (int k = 0; k < mr; k++) {
      rl[k] = p.rowLo(p.oldRow[k]);
      rh[k] = p.rowHi(p.oldRow[k]);
    }
    double[] rcost = new double[nr];
    for (int k = 0; k < nr; k++) {
      rcost[k] = p.cost(p.oldCol[k]);
    }
    boolean[] basicR = new boolean[nr + mr];
    boolean[] upperR = new boolean[nr + mr];
    double[] valueR = new double[nr];
    double[] yR = new double[mr];
    int pivots = 0;
    if (mr > 0) {
      RevisedDualSimplex red = new RevisedDualSimplex(rc, rw, rl, rh, rcost, false);
      red.crashPending = false;
      red.presolvePending = false;
      red.linearScore = linearScore;
      // the costs as perturbed here, so that the reduced optimum is optimal here too
      System.arraycopy(rcost, 0, red.cost, 0, nr);
      System.arraycopy(rcost, 0, red.trueCost, 0, nr);
      red.refactorWeight = refactorWeight;
      red.refactorUpdates = refactorUpdates;
      for (int k = 0; k < nr; k++) {
        red.setBounds(k, p.columnLo(p.oldCol[k]), p.columnHi(p.oldCol[k]));
      }
      long t0 = System.nanoTime();
      int status = red.solve(limit);
      if (PRESOLVE_TRACE) {
        System.err.println(
            "presolve reduced status "
                + status
                + " pivots "
                + red.totalPivots
                + " solve "
                + (System.nanoTime() - t0) / 1e9);
      }
      reducedLp = red;
      reducedBy = p;
      reducedPivots = 0;
      reducedFactorizations = 0;
      reducedRefactors = 0;
      reducedOps = 0;
      long before = totalPivots;
      accountReduced();
      pivots = (int) (totalPivots - before);
      if (status != LIMIT) {
        endReduced(status);
      }
      return pivots;
    }
    postsolve(p, null, basicR, upperR, valueR, yR);
    return pivots;
  }

  // adds the pivots, factorizations and work of the reduced problem since the last call
  private void accountReduced() {
    RevisedDualSimplex red = reducedLp;
    long o = red.ops + (red.lu == null ? 0 : red.lu.ops);
    totalPivots += red.totalPivots - reducedPivots;
    factorizations += red.factorizations - reducedFactorizations;
    refactorsForWork += red.refactorsForWork - reducedRefactors;
    ops += o - reducedOps;
    reducedPivots = red.totalPivots;
    reducedFactorizations = red.factorizations;
    reducedRefactors = red.refactorsForWork;
    reducedOps = o;
  }

  // takes the basis postsolved from the reduced problem whose solve the limit cut off
  private void flushReduced() {
    if (reducedLp != null) {
      endReduced(LIMIT);
    }
  }

  // ends the solve of the reduced problem with this status and takes the basis postsolved from it
  private void endReduced(int status) {
    RevisedDualSimplex red = reducedLp;
    Presolve p = reducedBy;
    reducedLp = null;
    reducedBy = null;
    presolveInfeasible = BOUND_PROOF && status == INFEASIBLE;
    if (presolveInfeasible) {
      // the ray of the reduced problem over the rows it kept, a proof here too when the
      // reductions that changed those rows do not matter to it
      double[] yr = red.farkas();
      reducedRay = new double[m];
      for (int k = 0; k < yr.length; k++) {
        reducedRay[p.oldRow[k]] = yr[k];
      }
    }
    if (PRESOLVE_TRACE) {
      System.err.println("presolve reduced end status " + status + " pivots " + red.totalPivots);
    }
    // the dual simplex keeps its basis dual feasible: the limit leaves a basis worth carrying
    // over, an unbounded end does not, and neither does an infeasible one when the proof is looked
    // for with no costs (gosh: 11,581 more pivots from the basis carried over, 1,933 from the slack
    // basis)
    if (status == UNBOUNDED || presolveInfeasible) {
      return;
    }
    int nr = p.columnsLeft();
    int mr = p.rowsLeft();
    boolean[] basicR = new boolean[nr + mr];
    boolean[] upperR = new boolean[nr + mr];
    double[] valueR = new double[nr];
    double[] yR = new double[mr];
    postsolve(p, red, basicR, upperR, valueR, yR);
  }

  // maps the basis of the reduced problem (red, or none when no row was left) back to this one
  private void postsolve(
      Presolve p,
      RevisedDualSimplex red,
      boolean[] basicR,
      boolean[] upperR,
      double[] valueR,
      double[] yR) {
    int nr = p.columnsLeft();
    int mr = p.rowsLeft();
    if (red != null) {
      for (int c = 0; c < nr + mr; c++) {
        basicR[c] = red.row[c] >= 0;
        upperR[c] = red.upper[c];
      }
      for (int k = 0; k < mr; k++) {
        yR[k] = red.d[nr + k];
      }
    } else {
      // no row left: every column at the bound its cost asks for
      for (int k = 0; k < nr; k++) {
        double c = p.cost(p.oldCol[k]);
        upperR[k] = c < 0 || c == 0 && p.columnLo(p.oldCol[k]) == Double.NEGATIVE_INFINITY;
      }
    }
    for (int k = 0; k < nr; k++) {
      valueR[k] = upperR[k] ? p.columnHi(p.oldCol[k]) : p.columnLo(p.oldCol[k]);
    }
    boolean[] b = new boolean[cols];
    boolean[] up = new boolean[cols];
    int[] list = p.postsolve(basicR, upperR, valueR, yR, b, up);
    ops += p.ops();
    if (list == null) {
      return;
    }
    for (int j = 0; j < cols; j++) {
      row[j] = -1;
      upper[j] = up[j];
    }
    // the columns basic in the reduced basis first, with the steepest-edge weights of the reduced
    // solve: with the slacks of the removed rows basic, the rows of the inverse for them are those
    // of the reduced basis, so the weights are exact. The weights of the other rows are computed
    // at the factorization, a BTRAN a row; unit weights there (as for a crash basis) leave the
    // removal of the cost perturbation in exact mode thousands of degenerate pivots (neos2)
    int known = 0;
    if (red != null && red.weightsFrom >= mr) {
      for (int r = 0; r < mr; r++) {
        int c = red.basis[r];
        int j = c < nr ? p.oldCol[c] : n + p.oldRow[c - nr];
        if (b[j] && row[j] < 0) {
          basis[known] = j;
          row[j] = known;
          weight[known++] = red.weight[r];
        }
      }
    }
    int k = known;
    for (int t = 0; t < m; t++) {
      int j = list[t];
      if (row[j] < 0) {
        basis[k] = j;
        row[j] = k++;
      }
    }
    weightsFrom = known;
    factorValid = false;
    betaValid = false;
    placed = false;
    dualsChecked = false;
    outsideValid = false;
    presolvedRows = mr;
    presolvedColumns = nr;
    traceStart = true;
  }

  // the trace of the start from a postsolved basis: each nonbasic column at an artificial bound
  // (A solve column reducedCost atUpper) and each basic column outside its bounds (B solve column
  // value lower upper)
  private void traceStart() {
    for (int j = 0; j < cols; j++) {
      if (row[j] < 0 && isArtificial(j, upper[j])) {
        Trace.OUT.printf(java.util.Locale.ROOT, "A %d %d %.6g %b%n", traceSolve, j, d[j], upper[j]);
      }
    }
    for (int r = 0; r < m; r++) {
      int j = basis[r];
      double v = beta[r];
      double tol = 1e-7 * (1 + Math.abs(v));
      if (v < lo[j] - tol || v > hi[j] + tol) {
        Trace.OUT.printf(
            java.util.Locale.ROOT, "B %d %d %.6g %.6g %.6g%n", traceSolve, j, v, lo[j], hi[j]);
      }
    }
  }

  // the order in which the crash gives away a slack row, by the kind of the slack (crashKind)
  private static final int[] SLACK_KIND = {3, 2, 1, 0};

  private static int crashRows(String mode) {
    switch (mode) {
      case "off":
        return -1;
      case "eq":
        return 0;
      case "ranged":
        return 1;
      case "all":
        return 2;
      default:
        throw new IllegalArgumentException("org.jacop.jalp.crash: off, eq, ranged or all");
    }
  }

  // a nonbasic column whose reduced cost pulls it to an infinite bound
  private boolean dualInfeasible(int j, double dj) {
    return dj < -DUAL_TOL
        ? boundHi[j] == Double.POSITIVE_INFINITY
        : dj > DUAL_TOL && boundLo[j] == Double.NEGATIVE_INFINITY;
  }

  // the kind of a column for the crash: 0 free, 1 one bound infinite, 2 boxed, 3 fixed
  private int crashKind(int j) {
    double l = boundLo[j];
    double h = boundHi[j];
    if (l == h) {
      return 3;
    }
    boolean li = l == Double.NEGATIVE_INFINITY;
    boolean hi2 = h == Double.POSITIVE_INFINITY;
    return li && hi2 ? 0 : li || hi2 ? 1 : 2;
  }

  /**
   * A triangular crash basis (Bixby, "Implementing the simplex method: the initial basis", 1992),
   * built over the slack basis before the first solve. The structural columns are taken free ones
   * first, then those with one infinite bound, then boxed ones, the shorter first; a column enters
   * in the slack row of its largest entry among the rows no column taken so far touches, when that
   * entry is at least {@link #CRASH_PIVOT} of the largest of the column and the slack of the row is
   * of a kind the crash may replace. A fixed slack (an equality row) is always basic at a value
   * outside its bounds unless the row is zero at the bounds, so giving its row to a structural
   * column saves the pivot that takes it out; a free column at an artificial bound costs an
   * enlargement. The basis is triangular by construction, so it factorizes without fill.
   */
  private void crash() {
    if (m == 0 || n == 0) {
      return;
    }
    // the slack kinds: the order in which rows are given away; 3 (free) never
    int[] rowKind = new int[m];
    boolean[] covered = new boolean[m];
    boolean anyRow = false;
    for (int i = 0; i < m; i++) {
      // fixed 0, boxed 1, one bound infinite 2, free 3; a nonbasic slack is never given away
      int s = n + i;
      int k = row[s] < 0 ? 4 : SLACK_KIND[crashKind(s)];
      rowKind[i] = k;
      if (k <= crashRows) {
        anyRow = true;
      }
    }
    if (!anyRow) {
      return;
    }
    Integer[] order = new Integer[n];
    int count = 0;
    for (int j = 0; j < n; j++) {
      if (row[j] < 0
          && colLen[j] > 0
          && crashKind(j) < 3
          && (!CRASH_ZERO_COST || givenCost[j] == 0)) {
        order[count++] = j;
      }
    }
    Arrays.sort(
        order,
        0,
        count,
        (a, b) -> {
          int c = Integer.compare(crashKind(a), crashKind(b));
          return c != 0 ? c : Integer.compare(colLen[a], colLen[b]);
        });
    ops += nonzeros + n;
    int[] slackBasis = basis.clone();
    int[] slackRow = row.clone();
    for (int t = 0; t < count; t++) {
      int j = order[t];
      int[] ci = colIdx[j];
      double[] cv = colVal[j];
      double largest = 0;
      for (int e = 0; e < colLen[j]; e++) {
        largest = Math.max(largest, Math.abs(cv[e]));
      }
      int pick = -1;
      double pickVal = 0;
      int pickKind = Integer.MAX_VALUE;
      for (int e = 0; e < colLen[j]; e++) {
        int i = ci[e];
        double v = Math.abs(cv[e]);
        int k = rowKind[i];
        if (covered[i] || k > crashRows || v < CRASH_PIVOT * largest) {
          continue;
        }
        if (k < pickKind || (k == pickKind && v > pickVal)) {
          pick = i;
          pickVal = v;
          pickKind = k;
        }
      }
      if (pick < 0) {
        continue;
      }
      int s = n + pick;
      int pos = row[s];
      basis[pos] = j;
      row[j] = pos;
      row[s] = -1;
      upper[s] = false;
      rowKind[pick] = 4;
      crashed++;
      for (int e = 0; e < colLen[j]; e++) {
        covered[ci[e]] = true;
      }
    }
    if (crashed == 0) {
      return;
    }
    factorValid = false;
    betaValid = false;
    if (CRASH_GUARD) {
      // the slack basis has the costs as reduced costs
      int before = 0;
      for (int j = 0; j < n; j++) {
        before += dualInfeasible(j, cost[j]) ? 1 : 0;
      }
      int keepFrom = weightsFrom;
      weightsFrom = m; // no weights for a basis that may be dropped
      factorize();
      int after = 0;
      for (int j = 0; j < cols; j++) {
        after += row[j] < 0 && dualInfeasible(j, d[j]) ? 1 : 0;
      }
      weightsFrom = keepFrom;
      if (after > before) {
        // back to the basis before the crash
        System.arraycopy(slackBasis, 0, basis, 0, m);
        System.arraycopy(slackRow, 0, row, 0, cols);
        crashed = 0;
        factorValid = false;
        return;
      }
    }
    if (CRASH_EXACT_WEIGHTS) {
      weightsFrom = 0;
    } else {
      Arrays.fill(weight, 1);
    }
  }

  /**
   * Factorizes the basis again. Basic columns found dependent are replaced by slacks of rows; the
   * reduced costs and basic values are computed again from the factorization, and the steepest-edge
   * weights not known yet are computed exactly.
   */
  private void factorize() {
    if (Trace.OUT != null) {
      Trace.factor(traceSolve, totalPivots, "-");
    }
    outsideValid = false;
    int[][] ci = new int[m][];
    double[][] cv = new double[m][];
    int[] cl = new int[m];
    for (int k = 0; k < m; k++) {
      int j = basis[k];
      if (j < n) {
        ci[k] = colIdx[j];
        cv[k] = colVal[j];
        cl[k] = colLen[j];
      } else {
        ci[k] = new int[] {j - n};
        cv[k] = new double[] {-1};
        cl[k] = 1;
      }
    }
    if (lu != null) {
      ops += lu.ops;
    }
    lu = new BasisLu(m, ci, cv, cl);
    factorizations++;
    factorValid = true;
    boolean replaced = lu.replacedPos.length > 0;
    for (int s = 0; s < lu.replacedPos.length; s++) {
      int k = lu.replacedPos[s];
      int p = basis[k];
      int sl = n + lu.replacedRow[s];
      row[p] = -1;
      basis[k] = sl;
      row[sl] = k;
      weight[k] = 1;
    }
    computeDuals();
    betaValid = false;
    if (replaced) {
      // the replaced columns are nonbasic now, at the bounds their reduced costs ask for
      weightsFrom = 0;
    }
    if (weightsFrom < m) {
      for (int r = weightsFrom; r < m; r++) {
        rhoLen = unitRow(r, rho, rhoIdx, rhoLen);
        double s = 0;
        for (int k = 0; k < rhoLen; k++) {
          double v = rho[rhoIdx[k]];
          s += v * v;
        }
        weight[r] = Math.max(s, 1e-12);
      }
      weightsFrom = m;
    }
  }

  // the primal simplex: the Devex reference weights of the columns, the reduced costs of phase 1,
  // and the step and the bound of the leaving column found by the ratio test
  private double[] devex = {};
  private double[] phaseOne = {};
  private double[] phaseY = {};
  private double primalStep;
  private boolean leavesAtUpper;

  // infeasibilities of basic columns up to this are shifted away rather than taken to phase 1
  // (trento1 cycled in phase 1 on one infeasibility of 1.3e-6)
  private static final double SHIFT_TOL = 1e-5;

  // the primal Harris tolerance: half the primal tolerance, so that the basic columns a step
  // leaves just past their bounds are not infeasible (d6cube cycled between the phases with it at
  // the primal tolerance)
  private static final double HARRIS_TOL = PRIMAL_TOL / 2;

  // Devex weights grow with the pivots; past this the reference framework starts again
  private static final double DEVEX_RESET = 1e6;

  /**
   * Solves the problem from the current basis by the primal simplex. While the basis is primal
   * infeasible it minimizes the sum of the infeasibilities of the basic columns (phase 1, with
   * costs -1, 0 or 1 by basic column taken again after each pivot), then the objective (phase 2),
   * keeping the basic columns within their bounds. The entering column is chosen by Devex pricing;
   * the ratio test has Harris tolerances, and the entering column flips to its other bound when
   * that comes first. A nonbasic column at an artificial bound may move past it, and a column that
   * can move without limit along an improving edge makes the problem unbounded.
   *
   * <p>When phase 1 ends with infeasibilities left the dual simplex goes on from the basis found,
   * with the pivots left of the limit, so that an infeasible answer carries its proof ({@link
   * #farkas()}). With {@link #setExact(boolean)} the perturbation of the costs is removed at the
   * end of phase 2 and the primal simplex goes on, which keeps the basis primal feasible.
   *
   * <p>After a run of degenerate pivots the finite bounds are widened by small random amounts
   * (bound perturbation, against stalling); they are restored at the end, and when that leaves
   * basic columns outside their bounds the dual simplex goes on from the basis found.
   *
   * @param limit the most pivots to make
   * @return {@link #OPTIMAL}, {@link #INFEASIBLE}, {@link #UNBOUNDED} or {@link #LIMIT}
   */
  public int solvePrimal(int limit) {
    flushReduced();
    shrinkArtificial();
    if (ended) {
      guard.reset();
    }
    ended = false;
    if (dualPending) {
      // the last call handed over to the dual simplex and stopped at its limit: the dual simplex
      // goes on (a primal phase 1 again undid its pivots, and an infeasible problem solved with a
      // few pivots per call never ended)
      int status = solve(limit);
      dualPending = status == LIMIT;
      ended = !dualPending;
      return status;
    }
    long start = totalPivots;
    int status = primalPivots(limit);
    // the primal pivots change the basis and the reduced costs: the dual simplex places every
    // column and checks its reduced costs again
    placed = false;
    dualsChecked = false;
    if (savedLo != null) {
      restoreBounds();
      if (status == OPTIMAL && leavingRow() >= 0) {
        // the perturbed bounds held the optimum, the true ones not quite: a dual clean-up
        status = DUAL;
      }
    }
    if (status == DUAL) {
      guard.reset();
      computeDuals();
      status = solve((int) Math.max(0, limit - (totalPivots - start)));
      dualPending = status == LIMIT;
    }
    ended = status != LIMIT;
    if (ended) {
      cleaning = false;
    }
    return status;
  }

  // the bounds as given while they are perturbed, or null
  private double[] savedLo;
  private double[] savedHi;
  private boolean boundsPerturbed;

  // a primal solve handed over to the dual simplex, which stopped at the limit
  private boolean dualPending;

  // the status of a primal solve that hands over to the dual simplex
  private static final int DUAL = -2;

  // the reduced costs on fresh factors that end a primal solve
  private static final double END_TOL = 1e-8;

  // the answer of atPrimalEnd when the pivots go on
  private static final int GO_ON = -1;

  // degenerate pivots in a row before the bounds are perturbed, and the relative perturbation
  private static final int DEGENERATE_RUN = 30;
  private static final double BOUND_PERTURBATION =
      Double.parseDouble(System.getProperty("org.jacop.jalp.boundPerturbation", "5e-6"));

  // widens the finite bounds by small random amounts, except the bound a nonbasic column is at:
  // the point stays where it is, and the basic columns at their bounds move off them
  private void perturbBounds() {
    boundsPerturbed = true;
    if (savedLo == null) {
      savedLo = boundLo.clone();
      savedHi = boundHi.clone();
    }
    Random rnd = new Random(seed + totalPivots);
    for (int j = 0; j < cols; j++) {
      if (boundLo[j] == boundHi[j]) {
        continue;
      }
      boolean basic = row[j] >= 0;
      if (boundLo[j] != Double.NEGATIVE_INFINITY && (basic || upper[j])) {
        boundLo[j] -= BOUND_PERTURBATION * (1 + rnd.nextDouble()) * (1 + Math.abs(boundLo[j]));
      }
      if (boundHi[j] != Double.POSITIVE_INFINITY && (basic || !upper[j])) {
        boundHi[j] += BOUND_PERTURBATION * (1 + rnd.nextDouble()) * (1 + Math.abs(boundHi[j]));
      }
      workingBounds(j);
    }
  }

  // moves the bounds of the basic columns just outside them to their values (bound shifting),
  // restored with the perturbed ones at the end
  private void shiftBounds() {
    if (savedLo == null) {
      savedLo = boundLo.clone();
      savedHi = boundHi.clone();
    }
    for (int k = 0; k < m; k++) {
      int p = basis[k];
      double v = beta[k];
      if (v < boundLo[p] - PRIMAL_TOL) {
        boundLo[p] = v;
        workingBounds(p);
      } else if (v > boundHi[p] + PRIMAL_TOL) {
        boundHi[p] = v;
        workingBounds(p);
      }
    }
  }

  private void restoreBounds() {
    System.arraycopy(savedLo, 0, boundLo, 0, cols);
    System.arraycopy(savedHi, 0, boundHi, 0, cols);
    savedLo = null;
    savedHi = null;
    boundsPerturbed = false;
    for (int j = 0; j < cols; j++) {
      workingBounds(j);
      markMoved(j);
    }
    if (factorValid) {
      updateBeta();
    }
  }

  private int primalPivots(int limit) {
    infeasibleRow = -1;
    boundRay = null;
    clearSkipped();
    // a clean-up of the perturbation that the last call left at its limit goes on with the costs
    // as given: perturbing them again here made a primal solve called with a limit of one pivot
    // answer LIMIT forever (each call ended by removing the perturbation)
    if (feasibility || exact && !perturbed && !cleaning) {
      feasibility = false;
      setCosts(true);
      if (factorValid) {
        computeDuals();
      }
    }
    if (!factorValid) {
      factorize();
    }
    // a nonbasic column starts at its finite bound when it has one
    for (int j = 0; j < cols; j++) {
      if (row[j] < 0 && isArtificial(j, upper[j]) && !isArtificial(j, !upper[j])) {
        upper[j] = !upper[j];
        markMoved(j);
      }
    }
    updateBeta();
    if (devex.length < cols) {
      devex = new double[cols];
      phaseOne = new double[cols];
    }
    if (phaseY.length < m) {
      phaseY = new double[m];
    }
    Arrays.fill(devex, 0, cols, 1);
    boolean wasPhaseOne = false;
    int degenerate = 0;
    for (int iter = 0; iter < limit; iter++) {
      ops += 3L * m;
      boolean phase1 = phaseOneCosts();
      if (wasPhaseOne && !phase1) {
        computeDuals();
      }
      wasPhaseOne = phase1;
      double[] dd = phase1 ? phaseOne : d;
      int q = primalEntering(dd, DUAL_TOL);
      // round the same few bases (two columns entering in turn on reduced costs that only fresh
      // factors show): no entering column, and atPrimalEnd hands over to the dual simplex
      q = guard.entering(q);
      if (q < 0) {
        int status = atPrimalEnd(phase1);
        if (status != GO_ON) {
          return status;
        }
        wasPhaseOne = false;
        continue;
      }
      double dir = dd[q] < 0 ? 1 : -1;
      clear(alphaQ, alphaIdx, alphaLen);
      alphaLen = lu.ftran(rhs, rhsIdx, columnInto(q, rhs, rhsIdx), alphaQ, alphaIdx, true);
      int r = primalLeaving(dir);
      double range = enteringRange(q, dir);
      if (r < 0 && range == Double.POSITIVE_INFINITY) {
        if (!phase1) {
          if (perturbed && !rayImproves(q, dir)) {
            // only the perturbation pulls along the ray (a free column with no cost): the
            // columns of the ray keep their costs as given, and the pricing goes on
            unperturbRay(q);
            computeDuals();
            continue;
          }
          return UNBOUNDED;
        }
        // an improving edge of phase 1 always meets the bound of an infeasible column: round-off
        int status = atPrimalEnd(true);
        if (status != GO_ON) {
          return status;
        }
        wasPhaseOne = false;
        continue;
      }
      double from = upper[q] ? hi[q] : lo[q];
      if (r < 0 || range <= primalStep) {
        // the entering column reaches its other bound first: a flip, the basis stays
        upper[q] = !upper[q];
        double to = upper[q] ? hi[q] : lo[q];
        at[q] = to;
        moveBasic(to - from);
        continue;
      }
      int p = basis[r];
      rhoLen = unitRow(r, rho, rhoIdx, rhoLen);
      pivotRow();
      double fromRow = alphaRow[q];
      double fromColumn = alphaQ[r];
      if (lu.updates() > 0
          && Math.abs(fromRow - fromColumn) > PIVOT_AGREEMENT * (1 + Math.abs(fromColumn))) {
        clearTouched();
        primalRefactor();
        wasPhaseOne = false;
        continue;
      }
      double step = dir * primalStep;
      degenerate = primalStep * Math.abs(fromColumn) <= PRIMAL_TOL * 1e-3 ? degenerate + 1 : 0;
      moveBasic(step);
      beta[r] = from + step;
      if (!phase1) {
        double thetaD = d[q] / fromRow;
        for (int t = 0; t < touchedCount; t++) {
          int j = touched[t];
          d[j] -= thetaD * alphaRow[j];
        }
        d[p] = -thetaD;
        d[q] = 0;
      }
      double wq = devex[q];
      boolean reset = false;
      for (int t = 0; t < touchedCount; t++) {
        int j = touched[t];
        double f = alphaRow[j] / fromRow;
        double w = f * f * wq;
        if (w > devex[j]) {
          devex[j] = w;
          reset |= w > DEVEX_RESET;
        }
      }
      devex[p] = Math.max(wq / (fromRow * fromRow), 1);
      // the dual steepest-edge weight of the row, for a dual solve that follows
      double wr = 0;
      for (int k = 0; k < rhoLen; k++) {
        double v = rho[rhoIdx[k]];
        wr += v * v;
      }
      weight[r] = Math.max(wr / (fromColumn * fromColumn), 1e-12);
      clearTouched();
      boolean stable = lu.update(r);
      guard.pivoted(p, q);
      basis[r] = q;
      row[q] = r;
      row[p] = -1;
      upper[p] = leavesAtUpper;
      at[p] = leavesAtUpper ? hi[p] : lo[p];
      totalPivots++;
      if (Trace.OUT != null) {
        Trace.pivot(traceSolve, totalPivots, 3, q, p, r, 0, 0, 0);
      }
      if (reset || devex[p] > DEVEX_RESET) {
        Arrays.fill(devex, 0, cols, 1);
      }
      if (!stable
          || lu.updates() >= refactorUpdates
          || lu.updateNonzeros() > REFACTOR_FILL * (lu.factorNonzeros + m)
          || solvesOutgrowFactor()) {
        primalRefactor();
        wasPhaseOne = false;
      }
      if (degenerate >= DEGENERATE_RUN && !boundsPerturbed) {
        perturbBounds();
        degenerate = 0;
      }
    }
    if (wasPhaseOne) {
      computeDuals();
    }
    return LIMIT;
  }

  // no improving column: the status to return, DUAL, or GO_ON
  private int atPrimalEnd(boolean phase1) {
    if (guard.cycling()) {
      return DUAL;
    }
    if (lu.updates() > 0) {
      // confirm on fresh factors, basic values and reduced costs; a reduced cost that only the
      // fresh ones show past the dual tolerance, but within END_TOL, is round-off (sp98ar with the
      // costs as given: one degenerate pivot and one refactorization after the other)
      primalRefactor();
      if (phase1 || phaseOneCosts() || primalEntering(d, END_TOL) >= 0) {
        return GO_ON;
      }
    }
    if (phase1) {
      // infeasible, as far as the primal simplex can tell: the dual simplex finds the proof
      return DUAL;
    }
    if (exact && perturbed) {
      cleaning = true;
      setCosts(false);
      computeDuals();
      return GO_ON;
    }
    return OPTIMAL;
  }

  private void primalRefactor() {
    factorize();
    updateBeta();
  }

  // whether the ray of the entering column improves the objective as given
  private boolean rayImproves(int q, double dir) {
    double z = trueCost[q];
    for (int i = 0; i < m; i++) {
      if (alphaQ[i] != 0) {
        z -= trueCost[basis[i]] * alphaQ[i];
      }
    }
    return dir * z < -DUAL_TOL;
  }

  private void unperturbRay(int q) {
    cost[q] = trueCost[q];
    for (int i = 0; i < m; i++) {
      if (alphaQ[i] != 0) {
        cost[basis[i]] = trueCost[basis[i]];
      }
    }
  }

  // x_B -= alphaQ * step: the basic columns follow a step of the entering column
  private void moveBasic(double step) {
    if (step == 0) {
      return;
    }
    for (int k = 0; k < alphaLen; k++) {
      int i = alphaIdx[k];
      beta[i] -= alphaQ[i] * step;
    }
  }

  /**
   * The reduced costs of phase 1 into phaseOne when some basic column is outside its bounds: the
   * cost of a basic column is -1 below its lower bound, 1 above its upper bound and 0 otherwise,
   * and the other columns have none.
   *
   * @return whether the basis is primal infeasible
   */
  private boolean phaseOneCosts() {
    boolean any = false;
    double worst = 0;
    Arrays.fill(work, 0);
    for (int k = 0; k < m; k++) {
      int p = basis[k];
      double v = beta[k];
      if (v < boundLo[p] - PRIMAL_TOL) {
        work[k] = -1;
        any = true;
        worst = Math.max(worst, boundLo[p] - v);
      } else if (v > boundHi[p] + PRIMAL_TOL) {
        work[k] = 1;
        any = true;
        worst = Math.max(worst, v - boundHi[p]);
      }
    }
    if (!any) {
      return false;
    }
    if (worst <= SHIFT_TOL) {
      shiftBounds();
      return false;
    }
    ops += nonzeros + cols;
    // into phaseY, since rho keeps its nonzeros listed in rhoIdx for the pivot row
    double[] y = phaseY;
    lu.btran(work, y);
    for (int j = 0; j < n; j++) {
      if (row[j] >= 0) {
        phaseOne[j] = 0;
        continue;
      }
      double s = 0;
      int[] ci = colIdx[j];
      double[] cv = colVal[j];
      for (int e = 0; e < colLen[j]; e++) {
        s -= y[ci[e]] * cv[e];
      }
      phaseOne[j] = s;
    }
    for (int i = 0; i < m; i++) {
      phaseOne[n + i] = row[n + i] >= 0 ? 0 : y[i];
    }
    return true;
  }

  // the nonbasic column with the largest improving reduced cost by Devex weight, or -1
  private int primalEntering(double[] dd, double tol) {
    ops += cols;
    int q = -1;
    double best = 0;
    for (int j = 0; j < cols; j++) {
      if (row[j] >= 0 || lo[j] == hi[j]) {
        continue;
      }
      double v = dd[j];
      // a column rises when v < 0 and falls when v > 0; it may not leave a true bound
      boolean improving =
          upper[j]
              ? v > tol || (v < -tol && isArtificial(j, true))
              : v < -tol || (v > tol && isArtificial(j, false));
      if (improving) {
        double score = v * v / devex[j];
        if (score > best) {
          best = score;
          q = j;
        }
      }
    }
    return q;
  }

  // how far the entering column can move in its direction before it reaches its other bound
  private double enteringRange(int q, double dir) {
    boolean rising = dir > 0;
    if (rising == upper[q]) {
      // past the bound it is at, which can only be an artificial one
      return Double.POSITIVE_INFINITY;
    }
    return isArtificial(q, rising) ? Double.POSITIVE_INFINITY : hi[q] - lo[q];
  }

  /**
   * The primal ratio test of Harris in two passes over the basic columns that move with the
   * entering column (x_B moves by -alphaQ dir per unit): the first finds the largest step that
   * keeps every basic column within its bounds up to the primal tolerance, the second takes the
   * largest pivot among the rows that block before it. An infeasible basic column blocks where it
   * becomes feasible, and never as it moves away from its bounds.
   *
   * @return the leaving row, or -1 when no basic column blocks; the step goes into primalStep
   */
  private int primalLeaving(double dir) {
    ops += 2L * alphaLen;
    double bound = Double.POSITIVE_INFINITY;
    for (int k = 0; k < alphaLen; k++) {
      int i = alphaIdx[k];
      double rate = -alphaQ[i] * dir;
      if (Math.abs(rate) >= PIVOT_TOL) {
        double slack = slackTo(i, rate);
        if (slack < Double.POSITIVE_INFINITY) {
          // a column already past its bound within the tolerance may only use what is left of it
          // (neos17: steps of HARRIS_TOL beyond a clamped slack pushed such columns out of it)
          bound = Math.min(bound, Math.max(0, slack + HARRIS_TOL) / Math.abs(rate));
        }
      }
    }
    if (bound == Double.POSITIVE_INFINITY) {
      return -1;
    }
    int r = -1;
    double pivot = 0;
    boolean atUpper = false;
    for (int k = 0; k < alphaLen; k++) {
      int i = alphaIdx[k];
      double rate = -alphaQ[i] * dir;
      if (Math.abs(rate) > pivot) {
        double slack = slackTo(i, rate);
        if (slack < Double.POSITIVE_INFINITY && Math.max(0, slack) / Math.abs(rate) <= bound) {
          r = i;
          pivot = Math.abs(rate);
          primalStep = Math.max(0, slack) / pivot;
          atUpper = leavesAtUpper;
        }
      }
    }
    leavesAtUpper = atUpper;
    return r;
  }

  // the distance of the basic column of row i to the bound it moves to at the given rate, or
  // infinity; the bound goes into leavesAtUpper
  private double slackTo(int i, double rate) {
    int p = basis[i];
    double v = beta[i];
    if (rate > 0) {
      if (v < boundLo[p] - PRIMAL_TOL) {
        leavesAtUpper = false;
        return boundLo[p] - v;
      }
      if (v > boundHi[p] + PRIMAL_TOL || boundHi[p] == Double.POSITIVE_INFINITY) {
        return Double.POSITIVE_INFINITY;
      }
      leavesAtUpper = true;
      return boundHi[p] - v;
    }
    if (v > boundHi[p] + PRIMAL_TOL) {
      leavesAtUpper = true;
      return v - boundHi[p];
    }
    if (v < boundLo[p] - PRIMAL_TOL || boundLo[p] == Double.NEGATIVE_INFINITY) {
      return Double.POSITIVE_INFINITY;
    }
    leavesAtUpper = false;
    return v - boundLo[p];
  }
}
