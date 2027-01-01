/*
 * LocalSearch.java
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

package org.jacop.search.ls;

import java.time.Duration;
import java.util.AbstractCollection;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SplittableRandom;
import java.util.function.Consumer;
import java.util.function.IntSupplier;
import java.util.function.ToIntFunction;
import org.jacop.api.Copyable;
import org.jacop.api.Functional;
import org.jacop.api.SelectingViolation;
import org.jacop.api.VarMap;
import org.jacop.api.Violation;
import org.jacop.constraints.AbstractReifiedConstraint;
import org.jacop.constraints.Alldifferent;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.AmongSeq;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.CountValues;
import org.jacop.constraints.CountValuesBounds;
import org.jacop.constraints.Implies;
import org.jacop.constraints.ImpliesNot;
import org.jacop.constraints.LinearForms;
import org.jacop.constraints.Reified;
import org.jacop.constraints.XplusClteqZImplied;
import org.jacop.constraints.cumulative.CumulativeBasic;
import org.jacop.constraints.cumulative.EnergyPrecedence;
import org.jacop.constraints.lp.LinearRelaxation;
import org.jacop.constraints.table.HybridTable;
import org.jacop.core.AffineView;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.LinearForm;

/**
 * Local search over the constraints of a store, in the style of feasibility jump (Luteberget and
 * Sartor, 2023) and CP-SAT's violation local search: every variable has a value, each constraint
 * has a violation and a weight, and a move changes one variable to the value that most lowers the
 * weighted violation. When no move of a violated constraint helps, its weight grows, which moves
 * the search out of the local minimum.
 *
 * <p>Linear constraints (also reified or implied ones, clauses and fixed conjunctions) are
 * evaluated incrementally, with the amount by which they are violated. Any other constraint that
 * can be copied is evaluated by propagating its copy in a scratch store over the assigned values,
 * as violated or not. Constraints over other kinds of variables are not evaluated, so an assignment
 * the local search takes as a solution is always checked by propagation in the store before it is
 * reported.
 *
 * <p>The violations are kept as invariants, in the manner of Comet (Michel and Van Hentenryck, "A
 * constraint-based architecture for local search", OOPSLA 2002; Van Hentenryck and Michel,
 * Constraint-Based Local Search, MIT Press 2005): a move updates the sums of its linear rows, the
 * value counts of its all different and the windows of its sequences, and the defined variables
 * follow their definitions. A trial move that changes many variables (a swap, or a variable with
 * what it defines) only lists the constraints it touches and measures each once; an element
 * constraint reads a variable of its list only while its index selects it.
 *
 * <p>For optimisation, each solution adds the bound {@code cost < best} as a constraint of the
 * local search, which then looks for a better solution.
 *
 * <p>The store is left at the level it was at before {@link #solve()}.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class LocalSearch {

  /** How a local search ended. */
  public enum Status {
    /** A solution was found and checked in the store; for optimisation it is not proven optimal. */
    SATISFIED,
    /** A limit was reached or the search was stopped before any solution was found. */
    UNKNOWN,
    /** The store has variables other than integer ones that are not fixed. */
    NOT_APPLICABLE
  }

  /**
   * Scheduling neighbourhood: swap the first two and last two operations of each critical block.
   */
  public static final int SCHEDULE_NS = DisjunctiveSchedule.NS;

  /** Scheduling neighbourhood: swap any two adjacent operations of a critical block. */
  public static final int SCHEDULE_N1 = DisjunctiveSchedule.N1;

  /** Scheduling neighbourhood: move an operation of a critical block to its front or back. */
  public static final int SCHEDULE_N4 = DisjunctiveSchedule.N4;

  private static final int LE = LinearForm.LE;
  private static final int GE = LinearForm.GE;
  private static final int EQ = LinearForm.EQ;
  private static final int NE = LinearForm.NE;

  // variables of a large constraint scanned at each step
  private static final int SCAN_LIMIT = 24;
  // domains up to this size are tried value by value
  private static final int SMALL_DOMAIN = 8;
  private static final double WEIGHT_LIMIT = 1e12;
  private static final boolean DEBUG_REJECT = Boolean.getBoolean("jacop.ls.debug");
  // checks after every step that the incremental state equals the state computed afresh
  private static final boolean VERIFY = Boolean.getBoolean("jacop.ls.verify");

  private final Store store;
  private final IntVar cost;
  private final long timeLimitMillis;
  private final Consumer<LocalSearch> solutionHandler;
  private final IntSupplier sharedBound;
  private final boolean firstSolution;
  private final SplittableRandom random;
  private final IntVar[] order;
  private final IntVar[] hintVars;
  private final int[] hintValues;
  private final long stallSteps;
  private final long patienceMillis;

  // the scheduling search also stops once it has gone without a better schedule for this many
  // times as long as it took to find the last one, but not sooner than patienceMinimumMillis
  private final double patienceFactor;

  private final long patienceMinimumMillis;

  private long solveStarted;

  // the work that counts as a millisecond of the clock, or 0 for the wall clock; see
  // Builder#virtualClock
  private final long workPerMs;
  // the queries of the scheduling searches whether to stop, a part of the work of the clock
  private long scheduleCalls;
  // the readings of the virtual clock
  private long clockReads;
  private Collection<? extends Constraint> extra;
  private final boolean jump;
  private final boolean permutations;
  private final int scheduling;
  private final boolean scheduleOnly;
  private final boolean skipImplied;
  private final boolean tableKeys;
  private final boolean follow;
  // constraints not evaluated: a solution is mapped by the canonicalizer onto one that holds them
  private final Set<Constraint> symmetry;
  private final Canonicalizer canonicalizer;

  // the variables, their root domains and current values
  private IntVar[] vars;
  private IntDomain[] domains;
  private int[] val;
  private final Map<IntVar, Integer> index = new IdentityHashMap<>();

  // the constraints; linear ones have rows, the others a copy in the scratch store
  private int m;
  private double[] weight;
  private long[] viol;
  private int[][] scope;
  private long[][] coef;
  private long[] rhs;
  private int[] rel;
  private int[] enforcer;
  private int[] enforcedValue;
  private long[] lhs;
  private IntVar[][] copies;
  private Store scratch;
  // constraints that measure their own violation
  private Violation[] measures;
  // constraints whose violation a swap of the values of two of their variables may lower
  // without changing how often each value is taken
  private boolean[] swaps;
  // per constraint: the variable whose domain it is (a defined variable's domain row), or -1
  private int[] domainVar;
  // per element constraint (a SelectingViolation): its index variable (-1 for other constraints),
  // the index value that selects position 0, and the variables of its list
  private int[] selIndex;
  private int[] selFirst;
  private int[][] selList;
  private int[][] selAlways;
  // per element constraint: the variable the selected one must equal (selectedEquals), or -1
  private int[] selEq;
  // the variables that follow the element constraints selecting them (see buildFollowers), none
  // when null; the followers to choose a value for again at the end of the current move
  private boolean[] follower;
  private int[] followQueue;
  private int followCount;
  private boolean[] followQueued;
  // the index of each variable of the store among the variables of the local search, or -1
  private int[] slot;
  private final Values values = new Values();
  // the variables of the order given come first; a solution fixes them first
  private int orderCount;

  // occurrences of each variable: the constraints and its coefficient in each (0 if not linear)
  private int[][] occ;
  private long[][] occCoef;
  // per occurrence: how a move of the variable updates the constraint (OCC_LINEAR and so on)
  private byte[][] occKind;
  // per variable: the positions in occ of its counted and window occurrences, which undoing a trial
  // move updates back one by one (the sums of linear rows are restored at once)
  private int[][] occCounted;
  // per variable: the element constraints that read it only while their index selects it (Comet's
  // element invariant), kept out of its occurrences; and those whose index selects it now
  private int[][] selOcc;
  private int[][] selBy;
  private int[] selByCount;
  // per element constraint: the variable of its list its index selects now, if it is one of these
  // conditional occurrences, otherwise -1; and per position whether that occurrence is conditional
  private int[] selCur;
  private boolean[][] selCond;

  // the violated constraints
  private int[] violated;
  private int[] violatedPos;
  private int violatedCount;

  // the variables defined by the model, which definitions keep at the value of their function
  private final Set<Var> definedVars;
  // the definition giving each variable, or -1
  private int[] defOf;
  // per definition: the variable it gives, how, the row or function it uses, and what it reads
  private int[] defOut;
  private int[] defKind;
  private int[] defRow;
  private long[] defCoef;
  private Functional[] defFunction;
  private int[][] defInputs;
  private int[] defLevel;
  private int defCount;
  // the definitions that read each variable
  private int[][] dependents;
  // the rows of b <=> form, by the row of b = 1 -> form, with b as the enforcer
  private final List<int[]> reifiedRows = new ArrayList<>();
  // definitions waiting to be recomputed, by level, and whether each one is waiting
  private long[] heap = new long[16];
  private int heapSize;
  private boolean[] queued;
  // the moves made while trying a move, to undo it
  private int[] undoVar = new int[64];
  private int[] undoValue = new int[64];
  private int undoSize;
  private boolean recording;
  // during a trial move: the constraints it touched, measured once at its end
  private boolean deferred;
  private int[] touched;
  private long[] touchedLhs;
  private int touchedCount;
  private long[] touchStamp;
  private long trialStamp;
  // the weighted violation of all constraints
  private double total;

  private static final byte OCC_OTHER = 0;
  private static final byte OCC_LINEAR = 1;
  private static final byte OCC_COUNTED = 2;
  private static final byte OCC_WINDOW = 3;
  private static final byte OCC_SELECTOR = 4;

  private static final int LINEAR_DEFINITION = 0;
  private static final int REIFIED_DEFINITION = 1;
  private static final int FUNCTION_DEFINITION = 2;

  // the row cost <= bound - 1 for optimisation, or -1
  private int boundRow = -1;
  private int costIndex = -1;

  private long[] tabu;
  private int[] bestAssignment;
  private int[] solution;
  // the values of the integer variables of the store in the best solution
  private Map<IntVar, Integer> storeSolution;
  private int solutionCost;

  private long steps;
  private long moves;
  private long restarts;
  private long solutions;
  private long rejected;
  private long evaluations;
  private int linearCount;
  private int checkedCount;
  private int unsupportedCount;
  // constraint classes by how they are evaluated, for statistics
  private final Map<String, Integer> classes = new java.util.TreeMap<>();
  // variables replaced by their linear definitions, see Builder#substituted
  private final Set<IntVar> substituted;
  private long deadline;
  private volatile boolean stopRequested;

  private LocalSearch(Builder b) {
    store = b.store;
    cost = b.cost;
    timeLimitMillis = b.timeLimitMillis;
    solutionHandler = b.solutionHandler;
    sharedBound = b.sharedBound;
    firstSolution = b.firstSolution || b.cost == null;
    random = new SplittableRandom(b.seed);
    order = b.order;
    hintVars = b.hintVars;
    hintValues = b.hintValues;
    stallSteps = b.stallSteps;
    definedVars =
        b.defined == null ? null : java.util.Collections.newSetFromMap(new IdentityHashMap<>());
    if (b.defined != null) {
      definedVars.addAll(b.defined);
    }
    patienceMillis = b.patienceMillis;
    patienceFactor = b.patienceFactor;
    patienceMinimumMillis = b.patienceMinimumMillis;
    workPerMs = b.workPerMs;
    substituted = Collections.newSetFromMap(new IdentityHashMap<>());
    substituted.addAll(b.substituted);
    extra = IndexedConstraints.of(b.extra);
    jump = b.jump;
    permutations = b.permutations;
    scheduling = b.scheduling;
    scheduleOnly = b.scheduleOnly;
    skipImplied = b.skipImplied;
    tableKeys = b.tableKeys;
    follow = b.follow;
    symmetry = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
    if (b.canonicalizer != null) {
      symmetry.addAll(b.symmetry);
    }
    canonicalizer = b.canonicalizer;
  }

  /**
   * Maps an assignment that satisfies the model without its symmetry breaking constraints onto a
   * symmetric one, also a solution of the model, that satisfies them as well. Local search does not
   * evaluate symmetry breaking constraints given with a canonicalizer: they make the landscape
   * rugged and are costly to check, and a search for one solution of each class of symmetric ones
   * finds any of the class as easily.
   */
  @FunctionalInterface
  public interface Canonicalizer {

    /**
     * Changes the values in place to those of a symmetric solution meant to satisfy the symmetry
     * breaking constraints. The store checks the result, so a canonicalizer may also give up.
     *
     * @param vars the variables of the local search.
     * @param values their values, changed in place.
     * @return false to give up, keeping the assignment rejected.
     */
    boolean canonicalize(IntVar[] vars, int[] values);
  }

  /**
   * Starts building a local search.
   *
   * @param store the store with the model, at the root of the search.
   * @return the builder.
   */
  public static Builder builder(Store store) {
    return new Builder(store);
  }

  /**
   * Runs the local search until a solution is found (for satisfaction), the time limit, or {@link
   * #stop()}. It runs once: its model is dropped when it returns, and the best solution and the
   * counters stay.
   *
   * @return how the search ended.
   */
  public Status solve() {
    solveStarted = now();
    deadline = timeLimitMillis > 0 ? solveStarted + timeLimitMillis : Long.MAX_VALUE;
    if ((scheduleOnly
            && (scheduling == 0
                || cost == null
                || !(ScheduleResources.hasResource(store)
                    || ScheduleResources.hasPermutation(store))))
        || !applicable()) {
      return Status.NOT_APPLICABLE;
    }
    build();
    if (scheduleOnly && schedule == null && flowShop == null) {
      release();
      return Status.NOT_APPLICABLE;
    }
    if (timeUp()) {
      // building took the time (418,000 clauses of j60_19_6)
      release();
      return Status.UNKNOWN;
    }
    // the failures of local search's propagation must not train the heuristics of a later search
    boolean weights = store.variableWeightManagement;
    boolean afc = store.afcManagement();
    boolean activity = store.activityManagement();
    store.variableWeightManagement = false;
    store.afcManagement(false);
    if (activity) {
      store.activityManagement(false);
    }
    // only the relaxations solving now are resumed after local search: one the caller suspended
    // (the root solve of free search waits for org.jacop.fz.lpProbe) must stay so, or its first
    // solve comes at a later probe or decision and its root rows hold only under that literal
    List<LinearRelaxation> active = relaxations.stream().filter(r -> !r.isSuspended()).toList();
    active.forEach(r -> r.suspend(true));
    try {
      initialAssignment();
      search();
    } finally {
      // queued again: the propagation of local search took their calls, and a relaxation that was
      // not solved yet must be solved at the root, not at the first probe or decision after it
      active.forEach(
          r -> {
            r.suspend(false);
            store.addChanged(r);
          });
      store.variableWeightManagement = weights;
      store.afcManagement(afc);
      if (activity) {
        store.activityManagement(true);
      }
    }
    release();
    return solution != null ? Status.SATISFIED : Status.UNKNOWN;
  }

  // drops the model of the search once it has ended: the caller keeps this object for the best
  // solution and the counters, and the model (the extra clauses, the rows, the copies in the
  // scratch store) held 260 MB on rcpsp-wet-diverse j60_19_6 under -f for the whole search after
  private void release() {
    extra = null;
    scratch = null;
    copies = null;
    measures = null;
    domains = null;
    weight = null;
    viol = null;
    scope = null;
    coef = null;
    rhs = null;
    rel = null;
    enforcer = null;
    enforcedValue = null;
    lhs = null;
    occ = null;
    occCoef = null;
    occKind = null;
    occCounted = null;
    selOcc = null;
    selBy = null;
    defFunction = null;
    defInputs = null;
    dependents = null;
  }

  /** Stops the search; it may be called from another thread. */
  public void stop() {
    stopRequested = true;
  }

  /**
   * Returns the values of variables in the best solution found.
   *
   * @param of the variables.
   * @return their values, or null when no solution was found.
   */
  public int[] getSolution(IntVar[] of) {
    if (solution == null) {
      return null;
    }
    int[] result = new int[of.length];
    for (int k = 0; k < of.length; k++) {
      result[k] = storeSolution.getOrDefault(of[k], of[k].min());
    }
    return result;
  }

  /**
   * Returns the value of the cost variable in the best solution.
   *
   * @return the cost.
   */
  public int getCostValue() {
    return solutionCost;
  }

  /**
   * Returns the number of solutions checked in the store and reported.
   *
   * @return the solutions.
   */
  public long getSolutions() {
    return solutions;
  }

  /**
   * Returns the number of steps (a violated constraint examined).
   *
   * @return the steps.
   */
  public long getSteps() {
    return steps;
  }

  /**
   * Returns the number of moves (a variable changed).
   *
   * @return the moves.
   */
  public long getMoves() {
    return moves;
  }

  /**
   * Returns the number of restarts from the best assignment.
   *
   * @return the restarts.
   */
  public long getRestarts() {
    return restarts;
  }

  /**
   * Returns the number of assignments the local search took for solutions that the store rejected.
   *
   * @return the rejected assignments.
   */
  public long getRejected() {
    return rejected;
  }

  /**
   * Returns how many times a solution was moved to a symmetric one by the canonicalizer.
   *
   * @return the number of canonicalized solutions.
   */
  public long getCanonicalized() {
    return canonicalized;
  }

  /**
   * Returns how many constraints were evaluated as linear rows, by a copy, and not at all.
   *
   * @return linear, copied and unsupported constraints.
   */
  public int[] getConstraintCounts() {
    return new int[] {linearCount, checkedCount, unsupportedCount};
  }

  /**
   * Returns the size of the disjunctive graph that the scheduling search used, and its iterations.
   *
   * @return tasks, machines and tabu search iterations; zeros when the model has no such graph.
   */
  public long[] getScheduleCounts() {
    return new long[] {scheduleTasks, scheduleMachines, scheduleIterations};
  }

  /**
   * Returns the size of the permutation flow shop that the iterated greedy search used, and its
   * iterations.
   *
   * @return jobs, machines and iterations; zeros when the model has no flow shop.
   */
  public long[] getFlowShopCounts() {
    return flowShopIterations == 0 && flowShop == null
        ? new long[3]
        : new long[] {flowShopJobs, flowShopMachines, flowShopIterations};
  }

  /**
   * Returns the number of evaluations of copied constraints.
   *
   * @return the evaluations.
   */
  public long getEvaluations() {
    return evaluations;
  }

  // ---------------------------------------------------------------- model

  private boolean applicable() {
    for (Var v : storeVariables()) {
      if (!(v instanceof IntVar) && !v.singleton()) {
        return false;
      }
    }
    return true;
  }

  /**
   * The variables of the store: those with a store index and the named ones, such as Boolean
   * variables, which have none.
   */
  private List<Var> storeVariables() {
    if (allVars == null) {
      Set<Var> all = new LinkedHashSet<>();
      for (int i = 0; i < store.size(); i++) {
        if (store.vars[i] != null) {
          all.add(store.vars[i]);
        }
      }
      all.addAll(store.namedVariables());
      allVars = new ArrayList<>(all);
    }
    return allVars;
  }

  private List<Var> allVars;

  // suspended while local search propagates in the store
  private final List<LinearRelaxation> relaxations = new ArrayList<>();

  private void build() {
    Set<Constraint> constraints = new LinkedHashSet<>();
    for (Var v : storeVariables()) {
      constraints.addAll(v.dom().constraints());
      // constraints that watch values, such as long pseudo-Boolean sums, are not in the domains
      constraints.addAll(store.valueWatchers(v));
    }
    // constraints with watched literals are not in the lists of the domains either
    constraints.addAll(store.watchedLiteralConstraints());
    if (extra != null) {
      constraints.addAll(extra);
    }
    List<IntVar> varList = new ArrayList<>();
    if (order != null) {
      for (IntVar x : order) {
        addVar(x, varList);
      }
    }
    orderCount = varList.size();
    if (cost != null) {
      addVar(cost, varList);
    }
    List<Object[]> rows = new ArrayList<>();
    List<Constraint> checked = new ArrayList<>();
    List<Violation> measured = new ArrayList<>();
    Set<Constraint> definitions = Collections.newSetFromMap(new IdentityHashMap<>());
    Map<Constraint, LinearForm> expanded = substitutions(constraints, definitions);
    for (Constraint c : constraints) {
      if (leftOut(c)) {
        continue;
      }
      if (definitions.contains(c)) {
        classes.merge("D:" + c.getClass().getSimpleName(), 1, Integer::sum);
        continue;
      }
      int before = rows.size();
      LinearForm form = expanded.get(c);
      if (form != null) {
        if (addRow(form, null, rows, varList)) {
          classes.merge("L:" + c.getClass().getSimpleName(), 1, Integer::sum);
          continue;
        }
        rows.subList(before, rows.size()).clear();
      }
      if (compileLinear(c, rows, varList)) {
        classes.merge("L:" + c.getClass().getSimpleName(), 1, Integer::sum);
        continue;
      }
      rows.subList(before, rows.size()).clear();
      Violation measure = measure(c);
      if (measure != null && intArguments(c)) {
        classes.merge("M:" + c.getClass().getSimpleName(), 1, Integer::sum);
        for (Var x : c.arguments()) {
          addVar((IntVar) x, varList);
        }
        measured.add(measure);
        measuredConstraints.add(c);
        continue;
      }
      if (supportedCopy(c, varList)) {
        classes.merge("C:" + className(c), 1, Integer::sum);
        checked.add(c);
        continue;
      }
      classes.merge("U:" + className(c), 1, Integer::sum);
      unsupportedCount++;
      for (Var v : c.arguments()) {
        if (v instanceof IntVar x) {
          addVar(x, varList);
        }
      }
    }
    // an affine view has no value of its own: the row view = a * base + b ties it to its base, so
    // that local search does not move the two apart (issue #1054: after presolve every assignment
    // was rejected by the store)
    for (int i = 0; i < varList.size(); i++) {
      if (varList.get(i) instanceof AffineView view && !view.singleton()) {
        addRow(
            new LinearForm(
                new IntVar[] {view, view.base()},
                new long[] {1, -(long) view.factor()},
                view.offset(),
                LinearForm.EQ),
            null,
            rows,
            varList);
        classes.merge("L:AffineView", 1, Integer::sum);
      }
    }
    // a defined variable may be given values outside its domain; its domain is then a constraint
    List<Integer> domainRows = new ArrayList<>();
    if (definedVars != null) {
      for (int i = 0; i < varList.size(); i++) {
        if (definedVars.contains(varList.get(i)) && !varList.get(i).singleton()) {
          domainRows.add(i);
        }
      }
    }
    int n = varList.size();
    vars = varList.toArray(new IntVar[0]);
    domains = new IntDomain[n];
    for (int i = 0; i < n; i++) {
      domains[i] = vars[i].dom().cloneLight();
    }
    val = new int[n];
    tabu = new long[n];
    // one row more for the bound on the cost
    m = rows.size() + measured.size() + domainRows.size() + checked.size() + (cost != null ? 1 : 0);
    weight = new double[m];
    Arrays.fill(weight, 1.0);
    viol = new long[m];
    scope = new int[m][];
    coef = new long[m][];
    rhs = new long[m];
    rel = new int[m];
    enforcer = new int[m];
    Arrays.fill(enforcer, -1);
    enforcedValue = new int[m];
    lhs = new long[m];
    copies = new IntVar[m][];
    measures = new Violation[m];
    swaps = new boolean[m];
    domainVar = new int[m];
    Arrays.fill(domainVar, -1);
    selIndex = new int[m];
    Arrays.fill(selIndex, -1);
    selFirst = new int[m];
    selList = new int[m][];
    selAlways = new int[m][];
    selEq = new int[m];
    Arrays.fill(selEq, -1);
    int c = 0;
    for (Object[] row : rows) {
      scope[c] = (int[]) row[0];
      coef[c] = (long[]) row[1];
      rhs[c] = (long) row[2];
      rel[c] = (int) row[3];
      int[] enf = (int[]) row[4];
      if (enf != null) {
        enforcer[c] = enf[0];
        enforcedValue[c] = enf[1];
      }
      c++;
    }
    linearCount = rows.size();
    slot = new int[store.size()];
    Arrays.fill(slot, -1);
    for (int i = 0; i < n; i++) {
      int si = vars[i].index();
      if (si >= 0 && si < slot.length) {
        slot[si] = i;
      }
    }
    for (int k = 0; k < measured.size(); k++) {
      measures[c] = measured.get(k);
      swaps[c] = swapsValues(measuredConstraints.get(k));
      scope[c] = scopeOf(measuredConstraints.get(k));
      if (measuredConstraints.get(k) instanceof SelectingViolation e) {
        selIndex[c] = indexOf(e.selector());
        selFirst[c] = e.firstSelector();
        selList[c] = Arrays.stream(e.selectable()).mapToInt(this::indexOf).toArray();
        selAlways[c] = Arrays.stream(e.alwaysRead()).mapToInt(this::indexOf).toArray();
        if (e.selectedEquals() != null) {
          selEq[c] = indexOf(e.selectedEquals());
        }
      }
      c++;
    }
    for (int i : domainRows) {
      measures[c] = value -> distance(domains[i], value.applyAsInt(vars[i]));
      domainVar[c] = i;
      scope[c] = new int[] {i};
      c++;
    }
    measuredCount = measured.size() + domainRows.size();
    scratch = checked.isEmpty() ? null : new Store();
    for (Constraint k : checked) {
      if (copy(k, c)) {
        c++;
      } else {
        unsupportedCount++;
      }
    }
    checkedCount = c - linearCount - measuredCount;
    if (cost != null) {
      costIndex = indexOf(cost);
      boundRow = c;
      scope[c] = new int[] {costIndex};
      coef[c] = new long[] {1};
      rhs[c] = Long.MAX_VALUE / 4;
      rel[c] = LE;
      c++;
    }
    m = c;
    if (scratch != null && !scratch.consistency()) {
      // a copy fails on the root domains; it cannot be evaluated
      scratch = null;
    }
    if (permutations) {
      buildGroups();
    }
    buildCounters();
    buildOccurrences();
    buildDefinitions(measured.size());
    if (follow) {
      buildFollowers();
    }
    violated = new int[m];
    violatedPos = new int[m];
    Arrays.fill(violatedPos, -1);
    touched = new int[m];
    touchedLhs = new long[m];
    touchStamp = new long[m];
    if (scheduling != 0 && cost != null) {
      buildSchedule();
      if (schedule == null) {
        flowShop = PermutationFlowShop.detect(constraints, random);
        if (flowShop != null && flowShopIndices() == null) {
          flowShop = null;
        } else if (flowShop != null) {
          flowShopJobs = flowShop.n;
          flowShopMachines = flowShop.m;
        }
      }
    }
  }

  // ------------------------------------------------------------ value counts

  // per all different or count bounds constraint, how often each value is taken: its violation
  // and the change of it by a move in constant time (a differentiable invariant), instead of
  // measuring it again
  private Counter[] counters;

  /**
   * How often each value is taken by the variables of a constraint, and the violation: the
   * duplicates for an all different, the counts out of their bounds for a global cardinality.
   */
  static final class Counter {
    private int base;
    private int[] count = new int[0];
    long duplicates;

    // the counts of values too far from the others (defined variables out of their domains)
    private final Map<Integer, Integer> far = new java.util.HashMap<>();
    // the bounds of the counts, {lower, upper} by value; null for an all different, whose bounds
    // are 0 and 1 for every value
    private final Map<Integer, int[]> bounds;

    Counter() {
      this.bounds = null;
    }

    Counter(int[][] valueBounds) {
      bounds = new java.util.HashMap<>();
      for (int[] b : valueBounds) {
        bounds.put(b[0], new int[] {b[1], b[2]});
      }
    }

    // the violation of value v taken c times
    private long penalty(int v, int c) {
      if (bounds == null) {
        return Math.max(0, c - 1);
      }
      int[] b = bounds.get(v);
      return b == null ? 0 : Math.max(0, b[0] - c) + Math.max(0, c - b[1]);
    }

    void add(int v) {
      int k = slot(v);
      int c;
      if (k < 0) {
        c = far.merge(v, 1, Integer::sum);
      } else {
        c = ++count[k];
      }
      duplicates += penalty(v, c) - penalty(v, c - 1);
    }

    void remove(int v) {
      int k = slot(v);
      int c;
      if (k < 0) {
        c = far.merge(v, -1, Integer::sum);
        if (c == 0) {
          far.remove(v);
        }
      } else {
        c = --count[k];
      }
      duplicates += penalty(v, c) - penalty(v, c + 1);
    }

    // the violation after one variable moves from value old to value v
    long after(int old, int v) {
      if (old == v) {
        return duplicates;
      }
      int a = taken(old);
      int b = taken(v);
      return duplicates + penalty(old, a - 1) - penalty(old, a) + penalty(v, b + 1) - penalty(v, b);
    }

    // whether moving a variable away from value v can lower the violation: for an all different,
    // another variable takes v; for a global cardinality, v loses nothing by one variable less
    boolean conflict(int v) {
      int c = taken(v);
      return bounds == null ? c > 1 : penalty(v, c - 1) <= penalty(v, c);
    }

    int taken(int v) {
      long k = (long) v - base;
      return k >= 0 && k < count.length ? count[(int) k] : far.getOrDefault(v, 0);
    }

    private int slot(int v) {
      if (count.length == 0) {
        base = v;
        count = new int[8];
      }
      long k = (long) v - base;
      if (k < 0 || k >= count.length) {
        long low = Math.min(base, (long) v);
        long high = Math.max((long) base + count.length - 1, v);
        long size = Math.max(high - low + 1, 2L * count.length);
        if (size > (1 << 22)) {
          return -1;
        }
        int[] grown = new int[(int) size];
        System.arraycopy(count, 0, grown, (int) (base - low), count.length);
        count = grown;
        base = (int) low;
        k = (long) v - base;
      }
      return (int) k;
    }

    void clear() {
      Arrays.fill(count, 0);
      far.clear();
      duplicates = 0;
      if (bounds != null) {
        // the values not taken at all
        for (int[] b : bounds.values()) {
          duplicates += Math.max(0, b[0]);
        }
      }
    }
  }

  private void buildCounters() {
    counters = new Counter[m];
    windows = new Windows[m];
    for (int k = 0; k < measuredConstraints.size(); k++) {
      Constraint con = measuredConstraints.get(k);
      int c = linearCount + k;
      if (con instanceof AmongSeq seq && seq.windows() > 0) {
        windows[c] = new Windows(seq);
        continue;
      }
      Class<?> type = con.getClass();
      if (scope[c].length < 2
          || (type != Alldifferent.class
              && type != org.jacop.constraints.Alldiff.class
              && type != Alldistinct.class)
          || !distinctList(c)
          || spread(scope[c]) > (1 << 20)) {
        continue;
      }
      counters[c] = new Counter();
    }
    for (int k = 0; k < measuredConstraints.size(); k++) {
      int c = linearCount + k;
      // a global cardinality whose list holds each variable once: the scope is the list
      if (measuredConstraints.get(k).getClass() == CountValuesBounds.class
          && measuredConstraints.get(k) instanceof CountValuesBounds g
          && scope[c].length == g.listLength()
          && spread(scope[c]) <= (1 << 20)) {
        counters[c] = new Counter(g.countBounds());
      }
    }
  }

  // whether the constraint holds when its variables take distinct values: no variable twice
  private boolean distinctList(int c) {
    Map<IntVar, Integer> at = new IdentityHashMap<>();
    for (int k = 0; k < scope[c].length; k++) {
      at.put(vars[scope[c][k]], k);
    }
    return measures[c].violation(x -> at.getOrDefault(x, -1 - at.size())) == 0;
  }

  private long spread(int[] s) {
    long low = Long.MAX_VALUE;
    long high = Long.MIN_VALUE;
    for (int i : s) {
      low = Math.min(low, domains[i].min());
      high = Math.max(high, domains[i].max());
    }
    return high - low;
  }

  private void recount() {
    for (int c = 0; c < m; c++) {
      if (windows[c] != null) {
        windows[c].recount();
      }
      if (counters[c] != null) {
        counters[c].clear();
        for (int i : scope[c]) {
          counters[c].add(val[i]);
        }
      }
    }
  }

  // per sequence constraint, the count of each window: its violation and the change of it by a
  // move in O(q), as Comet's differentiable sequence constraint
  private Windows[] windows;

  /**
   * The counts of the windows of an {@link AmongSeq} over the current values, and its violation,
   * the sum over the windows of the distance of their counts to min..max.
   */
  final class Windows {
    private final AmongSeq seq;
    private final int q;
    private final int[] list;
    private final int[] count;
    // the variables of the list, sorted, and the positions of each of them in the list
    private final int[] keys;
    private final int[][] positions;
    long violation;

    Windows(AmongSeq seq) {
      this.seq = seq;
      this.q = seq.windowSize();
      IntVar[] xs = seq.list();
      list = new int[xs.length];
      Map<Integer, List<Integer>> at = new java.util.TreeMap<>();
      for (int p = 0; p < xs.length; p++) {
        list[p] = indexOf(xs[p]);
        at.computeIfAbsent(list[p], key -> new ArrayList<>()).add(p);
      }
      keys = new int[at.size()];
      positions = new int[at.size()][];
      int k = 0;
      for (Map.Entry<Integer, List<Integer>> e : at.entrySet()) {
        keys[k] = e.getKey();
        positions[k++] = e.getValue().stream().mapToInt(Integer::intValue).toArray();
      }
      count = new int[seq.windows()];
    }

    void recount() {
      Arrays.fill(count, 0);
      violation = 0;
      for (int p = 0; p < list.length; p++) {
        if (seq.inSet(val[list[p]])) {
          for (int w = Math.max(0, p - q + 1); w <= Math.min(p, count.length - 1); w++) {
            count[w]++;
          }
        }
      }
      for (int w = 0; w < count.length; w++) {
        violation += seq.windowViolation(count[w]);
      }
    }

    // variable i moves from value old to value v
    void move(int i, int old, int v) {
      int d = (seq.inSet(v) ? 1 : 0) - (seq.inSet(old) ? 1 : 0);
      if (d == 0) {
        return;
      }
      int k = Arrays.binarySearch(keys, i);
      if (k < 0) {
        return;
      }
      for (int p : positions[k]) {
        for (int w = Math.max(0, p - q + 1); w <= Math.min(p, count.length - 1); w++) {
          violation += seq.windowViolation(count[w] + d) - seq.windowViolation(count[w]);
          count[w] += d;
        }
      }
    }

    // the violation after variable i moves from value old to value v
    long after(int i, int old, int v) {
      if (seq.inSet(v) == seq.inSet(old)) {
        return violation;
      }
      long before = violation;
      move(i, old, v);
      long result = violation;
      move(i, v, old);
      violation = before;
      return result;
    }

    /**
     * The variables of a window that is violated, chosen at random, or null when none is: moving
     * one of them is what can repair it (their violation, in Comet's terms).
     */
    int[] violatedWindow() {
      int start = random.nextInt(count.length);
      for (int t = 0; t < count.length; t++) {
        int w = (start + t) % count.length;
        if (seq.windowViolation(count[w]) > 0) {
          return Arrays.copyOfRange(list, w, w + q);
        }
      }
      return null;
    }
  }

  // ------------------------------------------------------------ permutations

  // the group of each variable, or -1; the variables of a group always hold a permutation of the
  // values of their common domain and move only by swaps, so their all different constraint is
  // kept by the moves and never evaluated (an implicit constraint of constraint-based local search)
  private int[] groupOf;
  private int[][] groups = new int[0][];
  // partners of a swap tried for one variable
  private static final int SWAP_SCAN = 64;
  // variables of permutation groups whose swaps one step tries
  private static final int SWAP_VARS = 1;
  private int swapPartner;

  /**
   * Finds the all different constraints over variables that are not defined and share one domain of
   * exactly as many values as there are variables. Their variables become a permutation group and
   * the constraint is dropped from evaluation.
   */
  private void buildGroups() {
    groupOf = new int[vars.length];
    Arrays.fill(groupOf, -1);
    List<int[]> found = new ArrayList<>();
    for (int k = 0; k < measuredConstraints.size(); k++) {
      Constraint con = measuredConstraints.get(k);
      int c = linearCount + k;
      if (!(con instanceof Alldifferent || con instanceof Alldistinct)) {
        continue;
      }
      int[] s = scope[c];
      if (s.length < 2 || !permutationScope(s)) {
        continue;
      }
      for (int i : s) {
        groupOf[i] = found.size();
      }
      found.add(s.clone());
      scope[c] = new int[0];
      measures[c] = value -> 0;
      swaps[c] = false;
      classes.merge("P:" + con.getClass().getSimpleName(), 1, Integer::sum);
    }
    groups = found.toArray(new int[0][]);
  }

  // groups larger than this are not kept a permutation (the matching that repairs them is cubic)
  private static final int GROUP_LIMIT = 2000;

  private boolean permutationScope(int[] s) {
    if (s.length > GROUP_LIMIT) {
      return false;
    }
    // an interval domain, since the union of small dense domains may span more than 64 values
    IntDomain union = new IntervalDomain();
    for (int i : s) {
      if (groupOf[i] >= 0
          || i == costIndex
          || domains[i].singleton()
          || (definedVars != null && definedVars.contains(vars[i]))) {
        return false;
      }
      union.unionAdapt(domains[i]);
      if (union.getSize() > s.length) {
        return false;
      }
    }
    // the same variable twice cannot be a permutation
    return union.getSize() == s.length && Arrays.stream(s).distinct().count() == s.length;
  }

  /**
   * Gives the variables of each group a permutation of their values, each in its domain, keeping as
   * many of their current values as a greedy pass allows; groups that have none are dropped.
   */
  private void repairGroups() {
    for (int g = 0; g < groups.length; g++) {
      if (groups[g].length > 0 && !matchGroup(groups[g])) {
        for (int i : groups[g]) {
          groupOf[i] = -1;
        }
        groups[g] = new int[0];
      }
    }
  }

  // a perfect matching of the variables of a group to the values of their domains (Kuhn)
  private boolean matchGroup(int[] g) {
    Map<Integer, Integer> owner = new java.util.HashMap<>();
    int[] value = new int[g.length];
    Arrays.fill(value, Integer.MIN_VALUE);
    for (int k = 0; k < g.length; k++) {
      int v = val[g[k]];
      if (domains[g[k]].contains(v) && owner.putIfAbsent(v, k) == null) {
        value[k] = v;
      }
    }
    for (int k = 0; k < g.length; k++) {
      if (value[k] == Integer.MIN_VALUE
          && !augment(g, k, owner, value, new java.util.HashSet<>())) {
        return false;
      }
    }
    for (int k = 0; k < g.length; k++) {
      val[g[k]] = value[k];
    }
    return true;
  }

  private boolean augment(
      int[] g, int k, Map<Integer, Integer> owner, int[] value, Set<Integer> seen) {
    IntDomain d = domains[g[k]];
    int size = d.getSize();
    int offset = random.nextInt(size);
    // free values first, then the values whose owner can move
    for (int pass = 0; pass < 2; pass++) {
      for (int t = 0; t < size; t++) {
        int v = d.getElementAt((offset + t) % size);
        Integer o = owner.get(v);
        if (pass == 0 ? o != null : o == null || !seen.add(v)) {
          continue;
        }
        if (o == null || augment(g, o, owner, value, seen)) {
          owner.put(v, k);
          value[k] = v;
          return true;
        }
      }
    }
    return false;
  }

  // the change of the weighted violation if variables i and j swap their values
  private double trySwap(int i, int j) {
    int vi = val[i];
    int vj = val[j];
    beginTrial();
    moveDefined(i, vj);
    moveDefined(j, vi);
    return endTrial();
  }

  /**
   * The best swap of variable i, of a permutation group, with another variable of its group: a tabu
   * swap only when it lowers the weighted violation. Sets swapPartner (-1 for none).
   */
  private double bestSwap(int i) {
    int[] g = groups[groupOf[i]];
    double best = Double.MAX_VALUE;
    int bj = -1;
    int ties = 0;
    boolean tabuI = tabu[i] > steps;
    int scan = Math.min(g.length, SWAP_SCAN);
    int offset = g.length > SWAP_SCAN ? random.nextInt(g.length) : 0;
    for (int t = 0; t < scan; t++) {
      int j = g[(offset + t) % g.length];
      if (j == i || !domains[i].contains(val[j]) || !domains[j].contains(val[i])) {
        continue;
      }
      double d = trySwap(i, j);
      if ((tabuI || tabu[j] > steps) && d >= 0) {
        continue;
      }
      if (d < best) {
        best = d;
        bj = j;
        ties = 1;
      } else if (Double.compare(d, best) == 0 && random.nextInt(++ties) == 0) {
        bj = j;
      }
    }
    swapPartner = bj;
    return best;
  }

  private void swap(int i, int j) {
    int vi = val[i];
    move(i, val[j]);
    move(j, vi);
    tabu[i] = steps + 3 + random.nextInt(8);
    tabu[j] = tabu[i];
  }

  private boolean grouped(int i) {
    return groupOf != null && groupOf[i] >= 0;
  }

  // ------------------------------------------------------------ scheduling

  // the disjunctive graph of a scheduling model, searched by critical-path moves, or null
  private DisjunctiveSchedule schedule;
  // tabu search iterations of the scheduling search, and the tasks and machines it found
  private long scheduleIterations;
  private int scheduleTasks;
  private int scheduleMachines;

  /**
   * Finds the disjunctive graph of a scheduling model: the tasks of every cumulative resource on
   * which no two tasks fit together (fixed durations and demands, the two smallest demands above
   * the capacity), and the precedences between their starts, rows {@code s[a] + lag <= s[b]}. The
   * other constraints are not part of it; the store checks them on each schedule found.
   */
  private void buildSchedule() {
    Map<Integer, Integer> taskOf = new java.util.HashMap<>();
    List<Integer> taskVar = new ArrayList<>();
    List<Integer> taskDur = new ArrayList<>();
    List<int[]> machines = new ArrayList<>();
    for (Constraint con : measuredConstraints) {
      if (!(con instanceof CumulativeBasic cb) || className(con).contains("Optional")) {
        continue;
      }
      int[] machine = machineOf(cb, taskOf, taskVar, taskDur);
      if (machine == null) {
        return;
      }
      if (machine.length >= 2) {
        machines.add(machine);
      }
    }
    int n = taskVar.size();
    if (machines.isEmpty() || n < 4) {
      return;
    }
    List<int[]> arcs = new ArrayList<>();
    boolean bounded = false;
    for (int c = 0; c < linearCount; c++) {
      int[] arc = precedence(c, taskOf);
      if (arc != null) {
        arcs.add(arc);
      }
      bounded |= boundsCost(c, taskOf);
    }
    if (!bounded) {
      // no row cost >= s[t] + lag: the cost is not a makespan of these tasks
      return;
    }
    if (scheduleOnly && arcs.isEmpty()) {
      // no precedences (an open shop): run alone, the machine sequences lose to the search
      return;
    }
    int[] aVar = new int[n];
    int[] dur = new int[n];
    int[] release = new int[n];
    int[] localDeadline = new int[n];
    for (int t = 0; t < n; t++) {
      aVar[t] = taskVar.get(t);
      dur[t] = taskDur.get(t);
      release[t] = domains[aVar[t]].min();
      localDeadline[t] = domains[aVar[t]].max();
    }
    schedule =
        new DisjunctiveSchedule(
            aVar, dur, release, localDeadline, arcs, machines, scheduling, random);
    scheduleTasks = n;
    scheduleMachines = machines.size();
  }

  /**
   * The tasks of a cumulative constraint that is a machine, as task numbers, adding new tasks; an
   * empty array when it is not a machine, and null when its tasks cannot be part of a schedule.
   */
  private int[] machineOf(
      CumulativeBasic cb,
      Map<Integer, Integer> taskOf,
      List<Integer> taskVar,
      List<Integer> taskDur) {
    IntVar[][] t = cb.tasks();
    IntVar limit = cb.limit();
    if (!limit.singleton()) {
      return new int[0];
    }
    List<Integer> starts = new ArrayList<>();
    List<Integer> durations = new ArrayList<>();
    int smallest = Integer.MAX_VALUE;
    int second = Integer.MAX_VALUE;
    for (int k = 0; k < t[0].length; k++) {
      if (!t[1][k].singleton() || !t[2][k].singleton()) {
        return new int[0];
      }
      int d = t[1][k].value();
      int r = t[2][k].value();
      if (d <= 0 || r <= 0) {
        continue;
      }
      if (r > limit.value()) {
        return new int[0];
      }
      if (r < smallest) {
        second = smallest;
        smallest = r;
      } else if (r < second) {
        second = r;
      }
      Integer i = index.get(t[0][k]);
      if (i == null || defOf[i] >= 0 || i == costIndex || starts.contains(i)) {
        return new int[0];
      }
      starts.add(i);
      durations.add(d);
    }
    if (starts.size() < 2 || (long) smallest + second <= limit.value()) {
      return new int[0];
    }
    int[] machine = new int[starts.size()];
    for (int k = 0; k < machine.length; k++) {
      int i = starts.get(k);
      Integer task = taskOf.get(i);
      if (task == null) {
        task = taskVar.size();
        taskOf.put(i, task);
        taskVar.add(i);
        taskDur.add(durations.get(k));
      } else if (taskDur.get(task).intValue() != durations.get(k).intValue()) {
        // one start with two durations is not a task of a disjunctive graph
        return null;
      }
      machine[k] = task;
    }
    return machine;
  }

  // the arc {a, b, lag} of a row s[a] + lag <= s[b] between two tasks, or null
  private int[] precedence(int c, Map<Integer, Integer> taskOf) {
    if (enforcer[c] >= 0
        || coef[c] == null
        || scope[c].length != 2
        || (rel[c] != LE && rel[c] != GE)) {
      return null;
    }
    long a0 = coef[c][0];
    long a1 = coef[c][1];
    long r = rhs[c];
    if (rel[c] == GE) {
      a0 = -a0;
      a1 = -a1;
      r = -r;
    }
    Integer t0 = taskOf.get(scope[c][0]);
    Integer t1 = taskOf.get(scope[c][1]);
    if (a0 != -a1 || t0 == null || t1 == null) {
      return null;
    }
    // a x - a y <= r, so y >= x - floor(r / a) for a > 0
    long a = Math.abs(a0);
    long lag = -Math.floorDiv(r, a);
    if (lag < Integer.MIN_VALUE / 4 || lag > Integer.MAX_VALUE / 4) {
      return null;
    }
    return a0 > 0 ? new int[] {t0, t1, (int) lag} : new int[] {t1, t0, (int) lag};
  }

  // whether row c is cost >= s[t] + lag for a task t
  private boolean boundsCost(int c, Map<Integer, Integer> taskOf) {
    if (enforcer[c] >= 0
        || coef[c] == null
        || scope[c].length != 2
        || (rel[c] != LE && rel[c] != GE)) {
      return false;
    }
    int k = scope[c][0] == costIndex ? 0 : 1;
    if (scope[c][k] != costIndex || !taskOf.containsKey(scope[c][1 - k])) {
      return false;
    }
    long a = coef[c][k];
    long b = coef[c][1 - k];
    // a cost + b s <= r with a < 0 < b (LE), or >= with a > 0 > b (GE)
    return a == -b && (rel[c] == LE ? a < 0 : a > 0);
  }

  /**
   * Runs the tabu search over the machine sequences, checking each better schedule in the store.
   *
   * @return true when the local search is over; false when the store rejects the schedules or their
   *     makespan is not the cost, and the general search takes over.
   */
  private boolean scheduleSearch() {
    DisjunctiveSchedule ds = schedule;
    int[] tasks = ds.aVar;
    int[] priority = new int[ds.n];
    for (int k = 0; k < ds.n; k++) {
      priority[k] = val[tasks[k]];
    }
    if (!ds.initialise(priority)) {
      schedule = null;
      return false;
    }
    long started = solutions;
    int[] before = val.clone();
    boolean[] over = {false};
    int[] failed = {0};
    DisjunctiveSchedule.Listener listener =
        new DisjunctiveSchedule.Listener() {
          private long calls;
          private long lastProgress = now();

          @Override
          public boolean report(int[] start, int makespan) {
            lastProgress = now();
            for (int k = 0; k < start.length; k++) {
              val[tasks[k]] = start[k];
            }
            if (!feasible(tasks)) {
              // the other constraints of the model do not hold on these schedules: the graph is
              // only part of the model
              return solutions > started && ++failed[0] < 3;
            }
            if (solutionCost != makespan) {
              // the cost is not the makespan: the moves would minimise the wrong function
              return false;
            }
            if (firstSolution) {
              over[0] = true;
            }
            return true;
          }

          @Override
          public long bound() {
            return rhs[boundRow];
          }

          @Override
          public boolean stop() {
            if (over[0] || stopRequested) {
              return true;
            }
            scheduleCalls++;
            if ((++calls & 31) != 0) {
              return false;
            }
            return timeUp() || scheduleStalled(lastProgress);
          }
        };
    boolean done = ds.run(listener);
    scheduleIterations += ds.iterations();
    steps += ds.iterations();
    moves += ds.moves();
    if (done) {
      return true;
    }
    // back to the general search, from the best solution if the schedules gave one
    schedule = null;
    System.arraycopy(solutions > started ? solution : before, 0, val, 0, val.length);
    evaluateAll();
    defineAll();
    return timeUp();
  }

  // the iterated greedy search of a permutation flow shop, and its iterations
  private PermutationFlowShop flowShop;
  private long flowShopIterations;
  private int flowShopJobs;
  private int flowShopMachines;

  // the indices of the position variables of the flow shop, null when one is not a variable here
  private int[] flowShopIndices() {
    int[] idx = new int[flowShop.n];
    for (int k = 0; k < idx.length; k++) {
      Integer i = index.get(flowShop.position[k]);
      if (i == null) {
        return null;
      }
      idx[k] = i;
    }
    return idx;
  }

  /**
   * Runs the iterated greedy search of the permutation flow shop. Each better sequence is fixed in
   * the store, which checks the other constraints and gives the cost.
   *
   * @return true when the local search is over; false when the store rejects the sequences or its
   *     cost is not their makespan, and the general search takes over.
   */
  private boolean flowShopSearch() {
    PermutationFlowShop fs = flowShop;
    int[] positions = flowShopIndices();
    long started = solutions;
    int[] before = val.clone();
    boolean[] over = {false};
    PermutationFlowShop.Listener listener =
        new PermutationFlowShop.Listener() {
          private long calls;
          private long lastProgress = now();

          @Override
          public boolean report(int[] sequence, int makespan) {
            lastProgress = now();
            if (boundRow >= 0 && solutions > 0 && makespan > rhs[boundRow]) {
              // not better than a solution found before
              return true;
            }
            for (int k = 0; k < sequence.length; k++) {
              val[positions[k]] = fs.value[sequence[k]];
            }
            if (!feasible(positions) || solutionCost != makespan) {
              // the model is more than the flow shop: the sequences do not give its cost
              return false;
            }
            if (firstSolution) {
              over[0] = true;
            }
            return true;
          }

          @Override
          public boolean stop() {
            if (over[0] || stopRequested) {
              return true;
            }
            scheduleCalls++;
            if ((++calls & 15) != 0) {
              return false;
            }
            return timeUp() || scheduleStalled(lastProgress);
          }
        };
    boolean done = fs.run(listener);
    flowShopIterations += fs.iterations();
    steps += fs.iterations();
    if (done) {
      return true;
    }
    flowShop = null;
    System.arraycopy(solutions > started ? solution : before, 0, val, 0, val.length);
    evaluateAll();
    defineAll();
    return timeUp();
  }

  // the constraints read through their own violation, in the order of measures
  private final List<Constraint> measuredConstraints = new ArrayList<>();
  private int measuredCount;

  // the most cells of a table whose distance to the values is measured
  private static final long TABLE_CELLS = 50_000;

  /**
   * The violation of a constraint that measures it itself, or of a reified or implied one whose
   * nested constraint does; null for other constraints.
   */
  private static Violation measure(Constraint c) {
    if (c instanceof HybridTable t && (long) t.tupleCount() * t.columnCount() > TABLE_CELLS) {
      // its distance scans every tuple: a large table is checked by propagation
      return null;
    }
    if (c instanceof Violation v) {
      return v;
    }
    if (c.getClass() == ImpliesNot.class
        && ((AbstractReifiedConstraint) c).c instanceof Violation inner) {
      IntVar b = ((AbstractReifiedConstraint) c).b;
      return value -> value.applyAsInt(b) == 1 || inner.violation(value) == 0 ? 0 : 1;
    }
    if ((c.getClass() == Reified.class || c.getClass() == Implies.class)
        && ((AbstractReifiedConstraint) c).c instanceof Violation inner) {
      IntVar b = ((AbstractReifiedConstraint) c).b;
      boolean reified = c.getClass() == Reified.class;
      return value -> {
        boolean holds = inner.violation(value) == 0;
        boolean on = value.applyAsInt(b) == 1;
        return (reified ? on == holds : !on || holds) ? 0 : 1;
      };
    }
    return null;
  }

  /**
   * Whether a constraint is not evaluated: a linear relaxation or an energy precedence, which only
   * add pruning to the others, a redundant constraint (every solution of the others satisfies it),
   * or a symmetry breaking constraint, which the canonicalizer satisfies once the others hold.
   */
  private boolean leftOut(Constraint c) {
    if (c instanceof LinearRelaxation r) {
      // its budget is the search's
      relaxations.add(r);
      return true;
    }
    if (c instanceof EnergyPrecedence) {
      return true;
    }
    String kind = null;
    if (skipImplied && store.isImplied(c)) {
      kind = "I:";
    } else if (symmetry.contains(c)) {
      kind = "S:";
    }
    if (kind != null) {
      classes.merge(kind + className(c), 1, Integer::sum);
    }
    return kind != null;
  }

  private static String className(Constraint c) {
    String name = c.getClass().getSimpleName();
    return c instanceof AbstractReifiedConstraint r
        ? name + "(" + r.c.getClass().getSimpleName() + ")"
        : name;
  }

  private static boolean swapsValues(Constraint c) {
    return c instanceof AmongSeq
        || c instanceof Alldistinct
        || c instanceof Alldifferent
        || c instanceof CountValues
        || c instanceof CountValuesBounds;
  }

  private static boolean intArguments(Constraint c) {
    for (Var v : c.arguments()) {
      if (!(v instanceof IntVar)) {
        return false;
      }
    }
    return true;
  }

  // the position of a variable of the model; every argument of an evaluated constraint has one
  private int indexOf(Var v) {
    Integer i = index.get(v);
    if (i == null) {
      throw new IllegalStateException(v + " is not a variable of local search");
    }
    return i;
  }

  private int[] scopeOf(Constraint c) {
    Set<Var> args = c.arguments();
    int[] s = new int[args.size()];
    int k = 0;
    for (Var v : args) {
      s[k++] = indexOf(v);
    }
    return s;
  }

  /** The values of the variables, with one of them moved to another value. */
  private final class Values implements ToIntFunction<IntVar> {

    int moved = -1;
    int movedValue;

    @Override
    public int applyAsInt(IntVar x) {
      int s = x.index();
      int i = s >= 0 && s < slot.length ? slot[s] : -1;
      if (i < 0) {
        Integer j = index.get(x);
        if (j == null) {
          return x.min();
        }
        i = j;
      }
      return i == moved ? movedValue : val[i];
    }
  }

  private static long distance(IntDomain d, int v) {
    if (d.contains(v)) {
      return 0;
    }
    if (v < d.min()) {
      return (long) d.min() - v;
    }
    if (v > d.max()) {
      return (long) v - d.max();
    }
    return Math.min((long) v - d.previousValue(v), (long) d.nextValue(v) - v);
  }

  /**
   * Finds the definitions of the defined variables: a linear equation in which the variable has
   * coefficient 1 or -1, a reified linear constraint giving its 0/1 variable, or a {@link
   * Functional} constraint giving it. Each variable gets at most one, and definitions that would
   * depend on each other in a cycle are dropped.
   */
  private void buildDefinitions(int measuredSize) {
    int n = vars.length;
    defOf = new int[n];
    Arrays.fill(defOf, -1);
    List<int[]> found = new ArrayList<>(); // {out, kind, row}
    List<Long> coefs = new ArrayList<>();
    List<Functional> functions = new ArrayList<>();
    List<int[]> inputs = new ArrayList<>();
    if (definedVars != null) {
      for (int c = 0; c < linearCount; c++) {
        if (enforcer[c] >= 0 || rel[c] != EQ) {
          continue;
        }
        for (int k = 0; k < scope[c].length; k++) {
          int y = scope[c][k];
          if (Math.abs(coef[c][k]) == 1 && defOf[y] < 0 && isDefined(y)) {
            defOf[y] = found.size();
            found.add(new int[] {y, LINEAR_DEFINITION, c});
            coefs.add(coef[c][k]);
            functions.add(null);
            inputs.add(without(scope[c], y));
            break;
          }
        }
      }
      for (int[] pair : reifiedRows) {
        int c = pair[0];
        int b = pair[1];
        if (defOf[b] < 0 && isDefined(b) && !contains(scope[c], b)) {
          defOf[b] = found.size();
          found.add(new int[] {b, REIFIED_DEFINITION, c});
          coefs.add(0L);
          functions.add(null);
          inputs.add(scope[c].clone());
        }
      }
      for (int k = 0; k < measuredSize; k++) {
        Functional f = functional(measuredConstraints.get(k));
        Integer y =
            f == null || f.functionalResult() == null ? null : index.get(f.functionalResult());
        int c = linearCount + k;
        if (y != null && defOf[y] < 0 && isDefined(y)) {
          int[] in = without(scope[c], y);
          if (in.length == scope[c].length) {
            continue;
          }
          defOf[y] = found.size();
          found.add(new int[] {y, FUNCTION_DEFINITION, c});
          coefs.add(0L);
          functions.add(f);
          inputs.add(in);
        }
      }
    }
    if (definedVars != null && tableKeys) {
      keyedDefinitions(measuredSize, found, coefs, functions, inputs);
    }
    defCount = found.size();
    defOut = new int[defCount];
    defKind = new int[defCount];
    defRow = new int[defCount];
    defCoef = new long[defCount];
    defFunction = functions.toArray(new Functional[0]);
    defInputs = inputs.toArray(new int[0][]);
    for (int d = 0; d < defCount; d++) {
      defOut[d] = found.get(d)[0];
      defKind[d] = found.get(d)[1];
      defRow[d] = found.get(d)[2];
      defCoef[d] = coefs.get(d);
    }
    orderDefinitions();
    queued = new boolean[defCount];
  }

  /**
   * The other columns of a table with a key follow the key: each is a function of the key alone, so
   * the table holds whenever the key takes a value of a tuple (a row lookup {@code x[j] = t[row,
   * j]}, often merged from element constraints whose defines_var annotations are then lost). Every
   * solution gives a column the value of its key's tuple, so the column need not be moved. A key is
   * never defined itself, so the definitions form no cycle.
   */
  private void keyedDefinitions(
      int measuredSize,
      List<int[]> found,
      List<Long> coefs,
      List<Functional> functions,
      List<int[]> inputs) {
    boolean[] isKey = new boolean[vars.length];
    for (int k = 0; k < measuredSize; k++) {
      if (measuredConstraints.get(k) instanceof HybridTable t && t.keyColumn() >= 0) {
        Integer i = index.get(t.column(t.keyColumn()));
        if (i != null) {
          isKey[i] = true;
        }
      }
    }
    for (int k = 0; k < measuredSize; k++) {
      if (!(measuredConstraints.get(k) instanceof HybridTable t) || t.keyColumn() < 0) {
        continue;
      }
      int key = t.keyColumn();
      IntVar keyVar = t.column(key);
      Integer from = index.get(keyVar);
      if (from == null || defOf[from] >= 0) {
        continue;
      }
      int c = linearCount + k;
      int followers = 0;
      for (int j = 0; j < t.columnCount(); j++) {
        IntVar out = t.column(j);
        Integer y = index.get(out);
        if (j == key || y == null || defOf[y] >= 0 || isKey[y] || !keyed(y)) {
          continue;
        }
        followers++;
        int column = j;
        defOf[y] = found.size();
        found.add(new int[] {y, FUNCTION_DEFINITION, c});
        coefs.add(0L);
        functions.add(
            new Functional() {
              @Override
              public IntVar functionalResult() {
                return out;
              }

              @Override
              public int functionalValue(ToIntFunction<IntVar> value) {
                return t.keyedValue(column, value.applyAsInt(keyVar), value.applyAsInt(out));
              }
            });
        inputs.add(new int[] {from});
      }
      if (followers == t.columnCount() - 1) {
        // the columns follow a key that stays in its domain, pruned to the keys of the tuples: the
        // table holds, and the store checks every solution
        measures[c] = value -> 0;
        classes.merge("K:HybridTable", 1, Integer::sum);
        classes.computeIfPresent("M:HybridTable", (name, n) -> n > 1 ? n - 1 : null);
      }
    }
  }

  // a column that may follow the key of its table
  private boolean keyed(int i) {
    return !domains[i].singleton() && i != costIndex && (groupOf == null || groupOf[i] < 0);
  }

  private boolean isDefined(int i) {
    return definedVars.contains(vars[i]) && !domains[i].singleton() && i != costIndex;
  }

  private static int[] without(int[] a, int x) {
    return Arrays.stream(a).filter(y -> y != x).toArray();
  }

  // the function of a constraint, or of b <=> c for a measured c
  private static Functional functional(Constraint c) {
    if (c instanceof Functional f) {
      return f;
    }
    if (c.getClass() == Reified.class && ((Reified) c).c instanceof Violation inner) {
      IntVar b = ((Reified) c).b;
      return new Functional() {
        @Override
        public IntVar functionalResult() {
          return b;
        }

        @Override
        public int functionalValue(ToIntFunction<IntVar> value) {
          return inner.violation(value) == 0 ? 1 : 0;
        }
      };
    }
    return null;
  }

  /**
   * Gives each definition its level, one more than the levels of the definitions of what it reads,
   * and drops definitions on a cycle; then lists for each variable the definitions that read it.
   */
  private void orderDefinitions() {
    int n = vars.length;
    defLevel = new int[defCount];
    int[] waiting = new int[defCount];
    List<List<Integer>> readers = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      readers.add(new ArrayList<>());
    }
    for (int d = 0; d < defCount; d++) {
      for (int x : defInputs[d]) {
        readers.get(x).add(d);
        if (defOf[x] >= 0) {
          waiting[d]++;
        }
      }
    }
    int[] queue = new int[defCount];
    int head = 0;
    int tail = 0;
    for (int d = 0; d < defCount; d++) {
      if (waiting[d] == 0) {
        queue[tail++] = d;
      }
    }
    while (head < tail) {
      int d = queue[head++];
      for (int r : readers.get(defOut[d])) {
        defLevel[r] = Math.max(defLevel[r], defLevel[d] + 1);
        if (--waiting[r] == 0) {
          queue[tail++] = r;
        }
      }
    }
    // the definitions left wait on a cycle: their variables are moved as the others
    for (int d = 0; d < defCount; d++) {
      if (waiting[d] > 0) {
        defOf[defOut[d]] = -1;
        defLevel[d] = -1;
      }
    }
    topological = Arrays.copyOf(queue, tail);
    dependents = new int[n][];
    for (int i = 0; i < n; i++) {
      dependents[i] =
          readers.get(i).stream()
              .mapToInt(Integer::intValue)
              .filter(d -> defLevel[d] >= 0)
              .toArray();
    }
  }

  // the definitions in an order where each comes after those it reads
  private int[] topological = new int[0];

  /** The value the definition gives its variable now. */
  private int defined(int d) {
    int y = defOut[d];
    int c = defRow[d];
    return switch (defKind[d]) {
      case LINEAR_DEFINITION -> {
        long a = defCoef[d];
        long rest = lhs[c] - a * val[y];
        // a is 1 or -1
        long v = (rhs[c] - rest) * a;
        yield (int) Math.max(Integer.MIN_VALUE, Math.min(Integer.MAX_VALUE, v));
      }
      case REIFIED_DEFINITION -> amount(rel[c], lhs[c], rhs[c]) == 0 ? 1 : 0;
      default -> {
        values.moved = -1;
        yield defFunction[d].functionalValue(values);
      }
    };
  }

  // gives every defined variable its value, in the order of the definitions
  private void defineAll() {
    for (int d : topological) {
      int v = defined(d);
      if (v != val[defOut[d]]) {
        setValue(defOut[d], v);
      }
    }
  }

  /**
   * Moves variable i to value v, and the variables defined by it to the values of their
   * definitions, level by level.
   */
  private void moveDefined(int i, int v) {
    setValue(i, v);
    if (dependents[i].length > 0) {
      push(dependents[i]);
      while (heapSize > 0) {
        int d = pop();
        int y = defOut[d];
        int w = defined(d);
        if (w != val[y]) {
          setValue(y, w);
          push(dependents[y]);
        }
      }
    }
    while (followCount > 0) {
      int f = followQueue[--followCount];
      followQueued[f] = false;
      int w = followed(f);
      if (w != val[f]) {
        setValue(f, w);
      }
    }
  }

  private void push(int[] ds) {
    for (int d : ds) {
      if (queued[d]) {
        continue;
      }
      queued[d] = true;
      if (heapSize == heap.length) {
        heap = Arrays.copyOf(heap, 2 * heapSize);
      }
      long key = ((long) defLevel[d] << 32) | d;
      int k = heapSize++;
      while (k > 0 && heap[(k - 1) / 2] > key) {
        heap[k] = heap[(k - 1) / 2];
        k = (k - 1) / 2;
      }
      heap[k] = key;
    }
  }

  private int pop() {
    long top = heap[0];
    long last = heap[--heapSize];
    int k = 0;
    while (2 * k + 1 < heapSize) {
      int child = 2 * k + 1;
      if (child + 1 < heapSize && heap[child + 1] < heap[child]) {
        child++;
      }
      if (heap[child] >= last) {
        break;
      }
      heap[k] = heap[child];
      k = child;
    }
    heap[k] = last;
    int d = (int) top;
    queued[d] = false;
    return d;
  }

  /** The change of the weighted violation if variable i takes value v, with what it defines. */
  private double tryMove(int i, int v) {
    if (dependents[i].length == 0 && (follower == null || !leads[i])) {
      return delta(i, v);
    }
    beginTrial();
    moveDefined(i, v);
    return endTrial();
  }

  private int addVar(IntVar x, List<IntVar> varList) {
    Integer i = index.get(x);
    if (i != null) {
      return i;
    }
    index.put(x, varList.size());
    varList.add(x);
    return varList.size() - 1;
  }

  /**
   * Adds the rows of a linear constraint, or of a reified or implied one: {@code b <=> form} is the
   * two rows {@code b = 1 -> form} and {@code b = 0 -> not form}.
   */
  /**
   * The linear constraints with the substituted variables replaced by their definitions; the
   * definitions themselves go to definitions. A variable is substituted when it occurs once in a
   * linear equality with weight 1 or -1, every constraint on it is linear, and it is neither a
   * variable of the order nor the cost.
   */
  private Map<Constraint, LinearForm> substitutions(
      Set<Constraint> constraints, Set<Constraint> definitions) {
    Map<Constraint, LinearForm> out = new IdentityHashMap<>();
    if (substituted.isEmpty()) {
      return out;
    }
    Map<Constraint, LinearForm> forms = new LinkedHashMap<>();
    for (Constraint c : constraints) {
      if (c instanceof LinearRelaxation
          || skipImplied && store.isImplied(c)
          || symmetry.contains(c)
          || extra != null && extra.contains(c)) {
        continue;
      }
      LinearForm f = LinearForms.of(c);
      if (f != null) {
        forms.put(c, f);
      }
    }
    Set<IntVar> kept = Collections.newSetFromMap(new IdentityHashMap<>());
    if (order != null) {
      kept.addAll(Arrays.asList(order));
    }
    if (cost != null) {
      kept.add(cost);
    }
    Map<IntVar, LinearForm> definition = new IdentityHashMap<>();
    for (Map.Entry<Constraint, LinearForm> e : forms.entrySet()) {
      LinearForm f = e.getValue();
      if (f.relation() != LinearForm.EQ) {
        continue;
      }
      for (int k = 0; k < f.vars().length; k++) {
        IntVar y = f.vars()[k];
        if (Math.abs(f.weights()[k]) == 1
            && substituted.contains(y)
            && !kept.contains(y)
            && !y.singleton()
            && !definition.containsKey(y)
            && occurrences(f, y) == 1
            && store.valueWatchers(y).isEmpty()
            && forms.keySet().containsAll(y.dom().constraints())) {
          definition.put(y, f);
          definitions.add(e.getKey());
          break;
        }
      }
    }
    try {
      for (Map.Entry<Constraint, LinearForm> e : forms.entrySet()) {
        LinearForm f = e.getValue();
        if (!definitions.contains(e.getKey()) && mentions(f, definition)) {
          Map<IntVar, Long> terms = new LinkedHashMap<>();
          long rhs = expand(f, null, 1, terms, definition, 0) + f.c();
          List<IntVar> vs = new ArrayList<>();
          List<Long> ws = new ArrayList<>();
          for (Map.Entry<IntVar, Long> t : terms.entrySet()) {
            if (t.getValue() != 0) {
              vs.add(t.getKey());
              ws.add(t.getValue());
            }
          }
          out.put(
              e.getKey(),
              new LinearForm(
                  vs.toArray(new IntVar[0]),
                  ws.stream().mapToLong(Long::longValue).toArray(),
                  rhs,
                  f.relation()));
        }
      }
    } catch (ArithmeticException | IllegalStateException _) {
      // an overflow or a cycle of definitions: no substitution
      definitions.clear();
      out.clear();
    }
    return out;
  }

  // the deepest definition of a definition, which a tree of split sums never reaches
  private static final int SUBSTITUTION_DEPTH = 64;

  /**
   * Adds the terms of f times mult, without the term of y, to terms with the substituted variables
   * replaced by their definitions; returns what moves to the right-hand side.
   */
  private static long expand(
      LinearForm f,
      IntVar y,
      long mult,
      Map<IntVar, Long> terms,
      Map<IntVar, LinearForm> definition,
      int depth) {
    if (depth > SUBSTITUTION_DEPTH) {
      throw new IllegalStateException("cyclic definitions");
    }
    long rhs = 0;
    for (int k = 0; k < f.vars().length; k++) {
      IntVar x = f.vars()[k];
      if (x == y) {
        continue;
      }
      long w = Math.multiplyExact(mult, f.weights()[k]);
      LinearForm d = definition.get(x);
      if (d == null) {
        terms.merge(x, w, Math::addExact);
        continue;
      }
      // wx x + S = c with wx = 1 or -1, so w x = w wx c - w wx S
      long wx = weightOf(d, x);
      long m = Math.multiplyExact(w, wx);
      rhs = Math.subtractExact(rhs, Math.multiplyExact(m, d.c()));
      rhs = Math.addExact(rhs, expand(d, x, Math.negateExact(m), terms, definition, depth + 1));
    }
    return rhs;
  }

  private static long weightOf(LinearForm f, IntVar x) {
    for (int k = 0; k < f.vars().length; k++) {
      if (f.vars()[k] == x) {
        return f.weights()[k];
      }
    }
    throw new IllegalStateException("not in its definition");
  }

  private static int occurrences(LinearForm f, IntVar y) {
    int n = 0;
    for (IntVar x : f.vars()) {
      if (x == y) {
        n++;
      }
    }
    return n;
  }

  private static boolean mentions(LinearForm f, Map<IntVar, LinearForm> definition) {
    for (IntVar x : f.vars()) {
      if (definition.containsKey(x)) {
        return true;
      }
    }
    return false;
  }

  private boolean compileLinear(Constraint c, List<Object[]> rows, List<IntVar> varList) {
    LinearForm f = LinearForms.of(c);
    if (f != null) {
      return addRow(f, null, rows, varList);
    }
    if (c instanceof XplusClteqZImplied h) {
      // b = on -> x + c <= z, on = 0 for XplusClteqZImpliedNot
      int on = h.enforcingValue();
      LinearForm row =
          new LinearForm(new IntVar[] {h.x, h.z}, new long[] {1, -1}, -h.c, LinearForm.LE);
      if (h.b.singleton()) {
        return h.b.value() != on || addRow(row, null, rows, varList);
      }
      return addRow(row, new int[] {addVar(h.b, varList), on}, rows, varList);
    }
    if (c instanceof ImpliesNot r) {
      LinearForm inner = LinearForms.of(r.c);
      if (inner == null) {
        return false;
      }
      if (r.b.singleton()) {
        return r.b.value() == 1 || addRow(inner, null, rows, varList);
      }
      return addRow(inner, new int[] {addVar(r.b, varList), 0}, rows, varList);
    }
    if (c instanceof AbstractReifiedConstraint r
        && (c.getClass() == Reified.class || c.getClass() == Implies.class)) {
      LinearForm inner = LinearForms.of(r.c);
      if (inner == null) {
        return false;
      }
      if (r.b.singleton()) {
        if (r.b.value() == 1) {
          return addRow(inner, null, rows, varList);
        }
        return c.getClass() != Reified.class || addRow(inner.negated(), null, rows, varList);
      }
      int b = addVar(r.b, varList);
      int first = rows.size();
      boolean ok = addRow(inner, new int[] {b, 1}, rows, varList);
      if (ok && c.getClass() == Reified.class) {
        ok = addRow(inner.negated(), new int[] {b, 0}, rows, varList);
        if (ok) {
          reifiedRows.add(new int[] {first, b});
        }
      }
      return ok;
    }
    return false;
  }

  boolean addRow(LinearForm f, int[] enf, List<Object[]> rows, List<IntVar> varList) {
    // a variable may occur more than once in a form
    Map<IntVar, Long> merged = new IdentityHashMap<>();
    List<IntVar> distinct = new ArrayList<>();
    long constant = 0;
    try {
      for (int k = 0; k < f.vars().length; k++) {
        IntVar x = f.vars()[k];
        long w = f.weights()[k];
        if (x.singleton()) {
          constant = Math.addExact(constant, Math.multiplyExact(w, x.value()));
        } else if (merged.putIfAbsent(x, w) == null) {
          distinct.add(x);
        } else {
          merged.merge(x, w, Long::sum);
        }
      }
    } catch (ArithmeticException _) {
      return false;
    }
    int[] s = new int[distinct.size()];
    long[] w = new long[distinct.size()];
    int k = 0;
    for (IntVar x : distinct) {
      long a = merged.get(x);
      if (a != 0) {
        s[k] = addVar(x, varList);
        w[k] = a;
        k++;
      }
    }
    rows.add(
        new Object[] {
          Arrays.copyOf(s, k), Arrays.copyOf(w, k), f.c() - constant, f.relation(), enf
        });
    return true;
  }

  private boolean supportedCopy(Constraint c, List<IntVar> varList) {
    if (!Copyable.canCopy(c)) {
      return false;
    }
    for (Var v : c.arguments()) {
      if (!(v instanceof IntVar x)
          || (x.getClass() != IntVar.class && !(x instanceof BooleanVar))) {
        return false;
      }
    }
    for (Var v : c.arguments()) {
      addVar((IntVar) v, varList);
    }
    return true;
  }

  // imposes a copy of the constraint over fresh variables in the scratch store
  private boolean copy(Constraint c, int row) {
    Map<Var, Var> map = new IdentityHashMap<>();
    List<Integer> s = new ArrayList<>();
    List<IntVar> ys = new ArrayList<>();
    for (Var v : c.arguments()) {
      IntVar x = (IntVar) v;
      if (map.containsKey(x)) {
        continue;
      }
      IntVar y =
          x instanceof BooleanVar
              ? new BooleanVar(scratch, x.min(), x.max())
              : new IntVar(scratch, x.dom().cloneLight());
      map.put(x, y);
      s.add(indexOf(x));
      ys.add(y);
    }
    VarMap varMap =
        new VarMap() {
          @Override
          public Store target() {
            return scratch;
          }

          @Override
          @SuppressWarnings("unchecked")
          public <V extends Var> V get(V v) {
            Var y = map.get(v);
            if (y == null) {
              throw new IllegalArgumentException(v + " is not a variable of the constraint");
            }
            return (V) y;
          }
        };
    Store target = scratch;
    if (target == null) {
      return false;
    }
    try {
      target.impose(((Copyable<?>) c).copy(varMap));
    } catch (RuntimeException _) {
      return false;
    }
    scope[row] = s.stream().mapToInt(Integer::intValue).toArray();
    copies[row] = ys.toArray(new IntVar[0]);
    return true;
  }

  private void buildOccurrences() {
    int n = vars.length;
    selCond = new boolean[m][];
    for (int c = 0; c < m; c++) {
      if (selIndex[c] >= 0) {
        selCond[c] = new boolean[selList[c].length];
        for (int p = 0; p < selList[c].length; p++) {
          selCond[c][p] = selectedAt(c, selList[c][p]) == p;
        }
      }
    }
    int[] count = new int[n];
    int[] condCount = new int[n];
    for (int c = 0; c < m; c++) {
      for (int i : scope[c]) {
        if (selectedAt(c, i) >= 0) {
          condCount[i]++;
        } else {
          count[i]++;
        }
      }
      if (enforcer[c] >= 0 && !contains(scope[c], enforcer[c])) {
        count[enforcer[c]]++;
      }
    }
    occ = new int[n][];
    occCoef = new long[n][];
    selOcc = new int[n][];
    selBy = new int[n][];
    selByCount = new int[n];
    for (int i = 0; i < n; i++) {
      occ[i] = new int[count[i]];
      occCoef[i] = new long[count[i]];
      selOcc[i] = new int[condCount[i]];
      selBy[i] = new int[Math.min(condCount[i], 4)];
    }
    Arrays.fill(count, 0);
    Arrays.fill(condCount, 0);
    for (int c = 0; c < m; c++) {
      for (int k = 0; k < scope[c].length; k++) {
        int i = scope[c][k];
        if (selectedAt(c, i) >= 0) {
          selOcc[i][condCount[i]++] = c;
          continue;
        }
        occ[i][count[i]] = c;
        occCoef[i][count[i]] = coef[c] == null ? 0 : coef[c][k];
        count[i]++;
      }
      int e = enforcer[c];
      if (e >= 0 && !contains(scope[c], e)) {
        occ[e][count[e]] = c;
        occCoef[e][count[e]] = 0;
        count[e]++;
      }
    }
    selCur = new int[m];
    Arrays.fill(selCur, -1);
    occKind = new byte[n][];
    occCounted = new int[n][];
    for (int i = 0; i < n; i++) {
      occKind[i] = new byte[occ[i].length];
      int counted = 0;
      for (int k = 0; k < occ[i].length; k++) {
        occKind[i][k] = occurrenceKind(occ[i][k], i, occCoef[i][k]);
        if (occKind[i][k] == OCC_COUNTED || occKind[i][k] == OCC_WINDOW) {
          counted++;
        }
      }
      occCounted[i] = new int[counted];
      counted = 0;
      for (int k = 0; k < occ[i].length; k++) {
        if (occKind[i][k] == OCC_COUNTED || occKind[i][k] == OCC_WINDOW) {
          occCounted[i][counted++] = k;
        }
      }
    }
  }

  private byte occurrenceKind(int c, int i, long a) {
    if (coef[c] != null && a != 0) {
      return OCC_LINEAR;
    }
    if (counters[c] != null) {
      return OCC_COUNTED;
    }
    if (windows[c] != null) {
      return OCC_WINDOW;
    }
    return selIndex[c] == i ? OCC_SELECTOR : OCC_OTHER;
  }

  // finds again, for every element constraint, the variable its index selects
  private void reselectAll() {
    Arrays.fill(selByCount, 0);
    Arrays.fill(selCur, -1);
    for (int c = 0; c < m; c++) {
      if (selIndex[c] >= 0) {
        reselect(c);
      }
    }
  }

  // element constraint c reads the variable its index selects now
  private void reselect(int c) {
    int now = -1;
    long p = (long) val[selIndex[c]] - selFirst[c];
    if (p >= 0 && p < selList[c].length && selCond[c][(int) p]) {
      now = selList[c][(int) p];
    }
    int old = selCur[c];
    if (old == now) {
      return;
    }
    if (old >= 0) {
      int[] by = selBy[old];
      int last = --selByCount[old];
      for (int t = 0; t <= last; t++) {
        if (by[t] == c) {
          by[t] = by[last];
          break;
        }
      }
    }
    if (now >= 0) {
      if (selByCount[now] == selBy[now].length) {
        selBy[now] = Arrays.copyOf(selBy[now], Math.max(4, 2 * selBy[now].length));
      }
      selBy[now][selByCount[now]++] = c;
    }
    selCur[c] = now;
  }

  /**
   * Finds the followers: variables of the lists of element constraints that only element
   * constraints of the form list[index] = y read, and only while their index selects them (and the
   * domain row of the variable). Each of them is not moved by the search but, after every move,
   * takes the value of y most of the element constraints selecting it ask for, by weight. A model
   * whose element constraints look up a matrix this way, such as the social golfers' pair matrix,
   * then needs one move where it needed two, Comet's functional invariants in local search (Van
   * Hentenryck and Michel, Constraint-Based Local Search, MIT Press 2005, chapter 5).
   */
  private void buildFollowers() {
    int n = vars.length;
    boolean[] f = new boolean[n];
    boolean any = false;
    for (int i = 0; i < n; i++) {
      if (selOcc[i].length == 0
          || defOf[i] >= 0
          || dependents[i].length > 0
          || i == costIndex
          || grouped(i)
          || domains[i].singleton()) {
        continue;
      }
      boolean ok = true;
      for (int c : occ[i]) {
        ok &= domainVar[c] == i;
      }
      for (int c : selOcc[i]) {
        ok &= selEq[c] >= 0 && selEq[c] != i;
      }
      f[i] = ok;
      any |= ok;
    }
    if (!any) {
      return;
    }
    follower = f;
    followQueue = new int[n];
    followQueued = new boolean[n];
    leads = new boolean[n];
    int count = 0;
    for (int c = 0; c < m; c++) {
      if (selIndex[c] < 0) {
        continue;
      }
      boolean hasFollower = false;
      for (int x : selList[c]) {
        hasFollower |= f[x];
      }
      if (hasFollower) {
        // a move of the index or of y chooses the value of a follower again
        leads[selIndex[c]] = true;
        for (int x : selAlways[c]) {
          leads[x] = true;
        }
      }
    }
    for (boolean b : f) {
      count += b ? 1 : 0;
    }
    classes.merge("followers", count, Integer::sum);
  }

  // the variables whose move may choose the value of a follower again
  private boolean[] leads;

  private void queueFollower(int f) {
    if (f >= 0 && follower[f] && !followQueued[f]) {
      followQueued[f] = true;
      followQueue[followCount++] = f;
    }
  }

  /**
   * The value of follower f: the value of y that the element constraints selecting f ask for with
   * the most weight, among the values of its domain; its current value on a tie or when none
   * selects it.
   */
  private int followed(int f) {
    int count = selByCount[f];
    if (count == 0) {
      return val[f];
    }
    int[] by = selBy[f];
    int bestVal = val[f];
    double best = 0;
    for (int k = 0; k < count; k++) {
      int v = val[selEq[by[k]]];
      if (k > 0 && alreadyCounted(by, k, v)) {
        continue;
      }
      double w = 0;
      for (int t = k; t < count; t++) {
        if (val[selEq[by[t]]] == v) {
          w += weight[by[t]];
        }
      }
      if (domains[f].contains(v) && (w > best || w == best && v == val[f])) {
        best = w;
        bestVal = v;
      }
    }
    return bestVal;
  }

  private boolean alreadyCounted(int[] by, int k, int v) {
    for (int t = 0; t < k; t++) {
      if (val[selEq[by[t]]] == v) {
        return true;
      }
    }
    return false;
  }

  // a variable a move does not change: fixed, or a follower
  private boolean fixedForMoves(int i) {
    return domains[i].singleton() || follower != null && follower[i];
  }

  /**
   * The position of variable i in the list of element constraint c when c reads i only while its
   * index selects that position, otherwise -1 (i is the index, is read always, or is in the list
   * more than once).
   */
  private int selectedAt(int c, int i) {
    if (selIndex == null || selIndex[c] < 0 || selIndex[c] == i || contains(selAlways[c], i)) {
      return -1;
    }
    int at = -1;
    int[] list = selList[c];
    for (int p = 0; p < list.length; p++) {
      if (list[p] == i) {
        if (at >= 0) {
          return -1;
        }
        at = p;
      }
    }
    return at;
  }

  private static boolean contains(int[] a, int x) {
    for (int y : a) {
      if (y == x) {
        return true;
      }
    }
    return false;
  }

  // ---------------------------------------------------------------- assignment

  /**
   * Gives every variable a value by one dive of propagation in the store: each variable not fixed
   * yet takes its hint, or the value nearest to zero, and a value whose propagation fails is kept
   * without being propagated.
   */
  private void initialAssignment() {
    Map<IntVar, Integer> hints = new IdentityHashMap<>();
    if (hintVars != null) {
      for (int k = 0; k < hintVars.length; k++) {
        hints.put(hintVars[k], hintValues[k]);
      }
    }
    int base = store.level;
    try {
      for (int i = 0; i < vars.length; i++) {
        IntVar x = vars[i];
        if (x.singleton()) {
          val[i] = x.value();
          continue;
        }
        Integer h = hints.get(x);
        int v = h != null && x.domain.contains(h) ? h : nearestToZero(x.dom());
        val[i] = v;
        if (expired()) {
          // the rest keeps the value nearest to zero without propagation
          for (int j = i + 1; j < vars.length; j++) {
            val[j] = vars[j].singleton() ? vars[j].value() : nearestToZero(vars[j].dom());
          }
          break;
        }
        store.setLevel(store.level + 1);
        boolean ok;
        try {
          x.domain.in(store.level, x, v, v);
          ok = store.consistency();
        } catch (FailException _) {
          ok = false;
        }
        if (!ok) {
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
        }
      }
    } finally {
      while (store.level > base) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
    for (int i = 0; i < vars.length; i++) {
      if (!domains[i].contains(val[i])) {
        val[i] = nearestToZero(domains[i]);
      }
    }
    repairGroups();
    evaluateAll();
    defineAll();
    bestAssignment = val.clone();
  }

  private static int nearestToZero(IntDomain d) {
    if (d.min() >= 0) {
      return d.min();
    }
    if (d.max() <= 0) {
      return d.max();
    }
    return d.contains(0) ? 0 : d.nextValue(0);
  }

  private void evaluateAll() {
    invalidateJumps();
    violatedCount = 0;
    Arrays.fill(violatedPos, -1);
    Arrays.fill(viol, 0);
    total = 0;
    recount();
    reselectAll();
    for (int c = 0; c < m; c++) {
      if (coef[c] != null) {
        long s = 0;
        for (int k = 0; k < scope[c].length; k++) {
          s = sat(s + coef[c][k] * val[scope[c][k]]);
        }
        lhs[c] = s;
      }
      setViolation(c, currentViolation(c));
    }
    if (follower != null) {
      followCount = 0;
      Arrays.fill(followQueued, false);
      for (int f = 0; f < follower.length; f++) {
        if (follower[f]) {
          int w = followed(f);
          if (w != val[f]) {
            setValue(f, w);
          }
        }
      }
    }
  }

  private static long sat(long x) {
    return Math.max(-Long.MAX_VALUE / 4, Math.min(Long.MAX_VALUE / 4, x));
  }

  private long currentViolation(int c) {
    if (windows[c] != null) {
      return windows[c].violation;
    }
    if (counters[c] != null) {
      return counters[c].duplicates;
    }
    if (domainVar[c] >= 0) {
      return distance(domains[domainVar[c]], val[domainVar[c]]);
    }
    if (measures[c] != null) {
      return measured(c, -1, 0);
    }
    if (copies[c] != null) {
      return check(c, -1, 0);
    }
    if (enforcer[c] >= 0 && val[enforcer[c]] != enforcedValue[c]) {
      return 0;
    }
    return amount(rel[c], lhs[c], rhs[c]);
  }

  private static long amount(int relation, long l, long r) {
    return switch (relation) {
      case LE -> Math.max(0, l - r);
      case GE -> Math.max(0, r - l);
      case EQ -> Math.abs(l - r);
      default -> l == r ? 1 : 0;
    };
  }

  private void setViolation(int c, long v) {
    if (v != viol[c]) {
      total += weight[c] * (scaled(v) - scaled(viol[c]));
    }
    viol[c] = v;
    if (trial) {
      // a tried move is undone before the list of violated constraints is read again
      return;
    }
    int p = violatedPos[c];
    if (v > 0 && p < 0) {
      violatedPos[c] = violatedCount;
      violated[violatedCount++] = c;
    } else if (v == 0 && p >= 0) {
      int last = violated[--violatedCount];
      violated[p] = last;
      violatedPos[last] = p;
      violatedPos[c] = -1;
    }
  }

  /**
   * Checks a copied constraint by propagating it over the current values, with variable i at value
   * v instead (i = -1 for none).
   */
  private long check(int c, int i, int v) {
    if (scratch == null) {
      return 0;
    }
    evaluations++;
    int[] s = scope[c];
    IntVar[] ys = copies[c];
    int level = scratch.level + 1;
    scratch.setLevel(level);
    boolean ok = true;
    try {
      for (int k = 0; k < s.length && ok; k++) {
        int x = s[k] == i ? v : val[s[k]];
        IntVar y = ys[k];
        if (!y.domain.contains(x)) {
          ok = false;
        } else if (!y.singleton()) {
          y.domain.in(level, y, x, x);
        }
      }
      ok = ok && scratch.consistency();
    } catch (FailException _) {
      ok = false;
    } finally {
      scratch.removeLevel(level);
      scratch.setLevel(level - 1);
    }
    return ok ? 0 : 1;
  }

  private long measured(int c, int i, int v) {
    evaluations++;
    values.moved = i;
    values.movedValue = v;
    try {
      return measures[c].violation(values);
    } finally {
      values.moved = -1;
    }
  }

  // ---------------------------------------------------------------- moves

  private long violationAfter(int c, int i, int v, long a) {
    if (windows[c] != null) {
      return windows[c].after(i, val[i], v);
    }
    if (counters[c] != null) {
      return counters[c].after(val[i], v);
    }
    if (domainVar[c] >= 0) {
      int x = domainVar[c];
      return distance(domains[x], x == i ? v : val[x]);
    }
    if (measures[c] != null) {
      return measured(c, i, v);
    }
    if (copies[c] != null) {
      return check(c, i, v);
    }
    int e = enforcer[c];
    if (e >= 0 && (e == i ? v : val[e]) != enforcedValue[c]) {
      return 0;
    }
    long l = a == 0 ? lhs[c] : sat(lhs[c] + a * ((long) v - val[i]));
    return amount(rel[c], l, rhs[c]);
  }

  /** The change of the weighted violation if variable i takes value v. */
  private double delta(int i, int v) {
    double d = 0;
    int[] cs = occ[i];
    long[] as = occCoef[i];
    for (int k = 0; k < cs.length; k++) {
      int c = cs[k];
      long after = violationAfter(c, i, v, as[k]);
      if (after != viol[c]) {
        d += weight[c] * (scaled(after) - scaled(viol[c]));
      }
    }
    // the element constraints whose index selects i
    int[] by = selBy[i];
    for (int k = selByCount[i] - 1; k >= 0; k--) {
      int c = by[k];
      long after = violationAfter(c, i, v, 0);
      if (after != viol[c]) {
        d += weight[c] * (scaled(after) - scaled(viol[c]));
      }
    }
    return d;
  }

  // large amounts would drown the 0/1 violations of the copied constraints
  private static double scaled(long amount) {
    if (amount <= 1) {
      return amount;
    }
    return amount < SCALED.length ? SCALED[(int) amount] : 1 + Math.log(amount);
  }

  private static final double[] SCALED = new double[1024];

  static {
    for (int a = 2; a < SCALED.length; a++) {
      SCALED[a] = 1 + Math.log(a);
    }
  }

  private void move(int i, int v) {
    moves++;
    moveDefined(i, v);
  }

  // changes the value of one variable and the violations of its constraints
  private void setValue(int i, int v) {
    int old = val[i];
    if (recording) {
      if (undoSize == undoVar.length) {
        undoVar = Arrays.copyOf(undoVar, 2 * undoSize);
        undoValue = Arrays.copyOf(undoValue, 2 * undoSize);
      }
      undoVar[undoSize] = i;
      undoValue[undoSize++] = old;
    }
    val[i] = v;
    int[] cs = occ[i];
    long[] as = occCoef[i];
    byte[] kinds = occKind[i];
    boolean stamp = changed != null && !trial;
    long step = (long) v - old;
    for (int k = 0; k < cs.length; k++) {
      int c = cs[k];
      if (stamp) {
        changed[c] = clock;
      }
      if (deferred) {
        // before the sum changes: undoing the trial restores it
        touch(c);
      }
      switch (kinds[k]) {
        case OCC_LINEAR -> lhs[c] = sat(lhs[c] + as[k] * step);
        case OCC_COUNTED -> {
          if (v != old) {
            counters[c].remove(old);
            counters[c].add(v);
          }
        }
        case OCC_WINDOW -> {
          if (v != old) {
            windows[c].move(i, old, v);
          }
        }
        case OCC_SELECTOR -> {
          if (follower != null) {
            queueFollower(selCur[c]);
          }
          reselect(c);
        }
        default -> {
          // measured again below
        }
      }
      if (follower != null && selIndex[c] >= 0) {
        queueFollower(selCur[c]);
      }
      if (!deferred) {
        setViolation(c, currentViolation(c));
      }
    }
    if (selOcc[i].length > 0) {
      if (stamp) {
        for (int c : selOcc[i]) {
          changed[c] = clock;
        }
      }
      int[] by = selBy[i];
      for (int k = selByCount[i] - 1; k >= 0; k--) {
        evaluate(by[k]);
      }
    }
  }

  // measures constraint c again, or lists it to be measured at the end of a trial move
  private void evaluate(int c) {
    if (deferred) {
      touch(c);
    } else {
      setViolation(c, currentViolation(c));
    }
  }

  /**
   * Checks that the sums, selections, defined values and violations kept incrementally equal those
   * computed from the values afresh (with -Djacop.ls.verify=true).
   */
  private void verify() {
    for (int c = 0; c < m; c++) {
      if (coef[c] != null) {
        long sum = 0;
        for (int k = 0; k < scope[c].length; k++) {
          sum = sat(sum + coef[c][k] * val[scope[c][k]]);
        }
        if (sum != lhs[c]) {
          throw new IllegalStateException("row " + c + ": sum " + lhs[c] + ", afresh " + sum);
        }
      }
      if (selIndex[c] >= 0) {
        int sel = selCur[c];
        long p = (long) val[selIndex[c]] - selFirst[c];
        int expect =
            p >= 0 && p < selList[c].length && selCond[c][(int) p] ? selList[c][(int) p] : -1;
        if (expect != sel
            || (expect >= 0 && !contains(Arrays.copyOf(selBy[expect], selByCount[expect]), c))) {
          throw new IllegalStateException(
              "element " + c + ": selects " + sel + ", afresh " + expect);
        }
      }
      long v = currentViolation(c);
      if (v != viol[c]) {
        throw new IllegalStateException(
            "constraint " + c + ": violation " + viol[c] + ", afresh " + v);
      }
    }
    for (int d : topological) {
      if (defined(d) != val[defOut[d]]) {
        throw new IllegalStateException("definition " + d + ": value " + val[defOut[d]]);
      }
    }
  }

  // ---------------------------------------------------------------- trial moves

  /**
   * Starts a trial move that may change many variables (a variable with what it defines, or a
   * swap). Until {@link #endTrial} the moves keep the sums, counters and windows of the constraints
   * up to date but only list the constraints they touch; each of these is measured once at the end,
   * instead of after every variable that changes in it, and again when the move is undone.
   */
  private void beginTrial() {
    trial = true;
    deferred = true;
    recording = true;
    undoSize = 0;
    touchedCount = 0;
    if (++trialStamp == Long.MAX_VALUE) {
      Arrays.fill(touchStamp, 0);
      trialStamp = 1;
    }
  }

  /** Ends a trial move: the change of the weighted violation it makes, and undoes it. */
  private double endTrial() {
    recording = false;
    double change = 0;
    for (int t = 0; t < touchedCount; t++) {
      int c = touched[t];
      long after = currentViolation(c);
      if (after != viol[c]) {
        change += weight[c] * (scaled(after) - scaled(viol[c]));
      }
    }
    undoTrial();
    touchedCount = 0;
    deferred = false;
    trial = false;
    return change;
  }

  private void touch(int c) {
    if (touchStamp[c] != trialStamp) {
      touchStamp[c] = trialStamp;
      touchedLhs[touchedCount] = lhs[c];
      touched[touchedCount++] = c;
    }
  }

  /**
   * Undoes a trial move: the values back in reverse order, with the counters and windows they
   * changed, then the sums of the touched rows and the selections of the touched element
   * constraints at once. The violations were not changed.
   */
  private void undoTrial() {
    for (int t = 0; t < touchedCount; t++) {
      lhs[touched[t]] = touchedLhs[t];
    }
    for (int u = undoSize - 1; u >= 0; u--) {
      int i = undoVar[u];
      int old = val[i];
      int v = undoValue[u];
      if (old == v) {
        continue;
      }
      val[i] = v;
      int[] cs = occ[i];
      for (int k : occCounted[i]) {
        int c = cs[k];
        if (counters[c] != null) {
          counters[c].remove(old);
          counters[c].add(v);
        } else {
          windows[c].move(i, old, v);
        }
      }
    }
    undoSize = 0;
    for (int t = 0; t < touchedCount; t++) {
      int c = touched[t];
      if (selIndex[c] >= 0) {
        reselect(c);
      }
    }
  }

  // ---------------------------------------------------------------- search

  private void search() {
    if (schedule != null && scheduleSearch()) {
      return;
    }
    if (flowShop != null && flowShopSearch()) {
      return;
    }
    if (scheduleOnly) {
      // the schedules gave way: the general moves are not asked for
      return;
    }
    double bestScore = Double.MAX_VALUE;
    long lastImprovement = 0;
    int[] candidates = new int[64];
    // the fewest violated constraints since the last solution, and when that last improved
    int fewest = Integer.MAX_VALUE;
    boolean progressed = true;
    long lastProgress = now();
    long checkedAt = evaluations;
    while (!stopRequested) {
      // the clock every 256 steps, or sooner when steps evaluate costly constraints (Regular)
      if ((steps & 255) == 0 || evaluations - checkedAt > 4096) {
        checkedAt = evaluations;
        if (timeUp()) {
          return;
        }
        long now = now();
        if (progressed) {
          lastProgress = now;
          progressed = false;
        } else if (patienceMillis > 0 && now - lastProgress > patienceMillis) {
          return;
        }
      }
      if (violatedCount == 0) {
        if (feasible()) {
          if (firstSolution) {
            return;
          }
          bestScore = Double.MAX_VALUE;
          lastImprovement = steps;
          fewest = Integer.MAX_VALUE;
          progressed = true;
          continue;
        }
        perturb();
        continue;
      }
      if (violatedCount < fewest) {
        fewest = violatedCount;
        progressed = true;
      }
      steps++;
      if (VERIFY) {
        verify();
      }
      double score = totalViolation();
      if (score < bestScore) {
        bestScore = score;
        lastImprovement = steps;
        System.arraycopy(val, 0, bestAssignment, 0, val.length);
      } else if (steps - lastImprovement > stallSteps) {
        restart();
        bestScore = Double.MAX_VALUE;
        lastImprovement = steps;
        continue;
      }
      if (jump) {
        jumpStep();
      } else {
        step(violated[random.nextInt(violatedCount)], candidates);
      }
    }
  }

  // the number of violated constraints, the unweighted measure of progress
  private double totalViolation() {
    return violatedCount;
  }

  private void step(int c, int[] candidates) {
    if (swaps[c] && random.nextBoolean() && swapStep(c)) {
      return;
    }
    int[] s = scope[c];
    if (windows[c] != null) {
      int[] w = windows[c].violatedWindow();
      if (w != null) {
        s = w;
      }
    }
    int bestVar = -1;
    int bestVal = 0;
    double best = Double.MAX_VALUE;
    int ties = 0;
    int size = s.length + (enforcer[c] >= 0 && s == scope[c] ? 1 : 0);
    // all of a counted constraint; on one step in four only the variables sharing a value
    // (their violation, in Comet's terms): always would stall on quasigroups, where a conflict is
    // often repaired by moving a variable that has none in this constraint
    int scan = counters[c] != null ? size : Math.min(size, SCAN_LIMIT);
    int offset = size > SCAN_LIMIT || counters[c] != null ? random.nextInt(size) : 0;
    int bestPartner = -1;
    int swapped = 0;
    boolean onlyConflicts = counters[c] != null && random.nextInt(4) == 0;
    for (int t = 0; t < scan; t++) {
      if (t > 0 && expired()) {
        // a step on costly constraints can take long: the moves seen so far will do
        break;
      }
      int p = (offset + t) % size;
      int i = p < s.length ? s[p] : enforcer[c];
      if (onlyConflicts && !counters[c].conflict(val[i])) {
        // moving a variable whose value no other one takes does not lower the duplicates
        continue;
      }
      long a = p < s.length ? coef(c, p) : 0;
      if (defOf[i] >= 0) {
        // a defined variable follows the variables it is defined by: move one of them
        i = upstream(i);
        a = 0;
        if (i < 0) {
          continue;
        }
      }
      if (fixedForMoves(i)) {
        continue;
      }
      if (grouped(i)) {
        if (swapped++ >= SWAP_VARS) {
          continue;
        }
        double d = bestSwap(i);
        if (swapPartner >= 0 && d < best) {
          best = d;
          bestVar = i;
          bestPartner = swapPartner;
          ties = 1;
        }
        continue;
      }
      boolean isTabu = tabu[i] > steps;
      int nc = candidates(i, c, a, candidates);
      for (int k = 0; k < nc; k++) {
        int v = candidates[k];
        double d = tryMove(i, v);
        if (isTabu && d >= 0) {
          continue;
        }
        if (d < best) {
          best = d;
          bestVar = i;
          bestVal = v;
          bestPartner = -1;
          ties = 1;
        } else if (Double.compare(d, best) == 0 && random.nextInt(++ties) == 0) {
          bestVar = i;
          bestVal = v;
          bestPartner = -1;
        }
      }
    }
    if (bestVar >= 0 && best < 0) {
      makeMove(bestVar, bestVal, bestPartner);
      return;
    }
    // a local minimum for this constraint: weigh it more, and sometimes move anyway
    weight[c] += 1;
    total += scaled(viol[c]);
    if (weight[c] > WEIGHT_LIMIT) {
      total = 0;
      for (int k = 0; k < m; k++) {
        weight[k] = Math.max(1, weight[k] * 1e-6);
        total += weight[k] * scaled(viol[k]);
      }
      invalidateJumps();
    }
    if (changed != null) {
      changed[c] = clock;
    }
    if (bestVar >= 0 && random.nextInt(10) == 0) {
      makeMove(bestVar, bestVal, bestPartner);
    }
  }

  // moves variable i to value v, or swaps it with partner j when j >= 0
  private void makeMove(int i, int v, int j) {
    if (j >= 0) {
      swap(i, j);
    } else {
      move(i, v);
      tabu[i] = steps + 3 + random.nextInt(8);
    }
  }

  // ------------------------------------------------------------ feasibility jump

  // how many variables a jump step samples
  private static final int JUMP_SAMPLE = 16;
  // at most this many constraints of a variable give the values its jump tries
  private static final int JUMP_ROWS = 32;

  // when each constraint last changed its violation, value sum or weight (feasibility jump only)
  private long[] changed;
  private long clock;
  // whether moves are only tried (and undone), which leaves the cached jumps valid
  private boolean trial;
  private int[] jumpValue;
  private double[] jumpScore;
  // when the jump of a variable was computed, or -1
  private long[] jumpAt;
  // the variables whose last computed jump lowered the weighted violation
  private int[] good;
  private int[] goodPos;
  private int goodCount;
  private int[] jumpValues = new int[64];

  private void invalidateJumps() {
    if (jumpAt != null) {
      Arrays.fill(jumpAt, -1);
    }
  }

  private void initJumps() {
    int n = vars.length;
    changed = new long[m];
    jumpValue = new int[n];
    jumpScore = new double[n];
    jumpAt = new long[n];
    Arrays.fill(jumpAt, -1);
    good = new int[n];
    goodPos = new int[n];
    Arrays.fill(goodPos, -1);
    clock = 1;
  }

  // whether the jump computed for variable i still holds: none of its constraints changed since
  private boolean jumpValid(int i) {
    long at = jumpAt[i];
    if (at < 0 || dependents[i].length > 0) {
      // a variable that defines others changes their constraints too
      return false;
    }
    for (int c : occ[i]) {
      if (changed[c] >= at) {
        return false;
      }
    }
    for (int c : selOcc[i]) {
      if (changed[c] >= at) {
        return false;
      }
    }
    return true;
  }

  private void setGood(int i, boolean isGood) {
    int p = goodPos[i];
    if (isGood && p < 0) {
      goodPos[i] = goodCount;
      good[goodCount++] = i;
    } else if (!isGood && p >= 0) {
      int last = good[--goodCount];
      good[p] = last;
      goodPos[last] = p;
      goodPos[i] = -1;
    }
  }

  // the jump of variable i: its value that most lowers the weighted violation, and by how much
  private double jumpOf(int i) {
    if (jumpValid(i)) {
      return jumpScore[i];
    }
    int n = jumpCandidates(i);
    double best = Double.MAX_VALUE;
    int bestVal = val[i];
    int ties = 0;
    for (int k = 0; k < n; k++) {
      int v = jumpValues[k];
      double d = tryMove(i, v);
      if (d < best) {
        best = d;
        bestVal = v;
        ties = 1;
      } else if (Double.compare(d, best) == 0 && random.nextInt(++ties) == 0) {
        bestVal = v;
      }
    }
    if (n == 0) {
      best = 0;
    }
    jumpValue[i] = bestVal;
    jumpScore[i] = best;
    jumpAt[i] = clock;
    setGood(i, best < 0 && (follower == null || !follower[i]));
    return best;
  }

  /**
   * The values a jump of variable i tries: all of a small domain, otherwise the bounds, the
   * neighbours of its value, and for each linear constraint the values where it starts or stops
   * being violated. The weighted violation of linear constraints only changes slope there, so with
   * the bounds these hold the best value over the linear constraints.
   */
  private int jumpCandidates(int i) {
    IntDomain d = domains[i];
    int old = val[i];
    if (d.singleton() || grouped(i)) {
      return 0;
    }
    int[] cs = occ[i];
    int need = Math.max(d.getSize() <= SMALL_DOMAIN ? d.getSize() : 0, 4 * JUMP_ROWS + 8);
    if (jumpValues.length < need) {
      jumpValues = new int[need];
    }
    int[] out = jumpValues;
    int n = 0;
    if (d.getSize() <= SMALL_DOMAIN) {
      for (int k = 0; k < d.getSize(); k++) {
        int v = d.getElementAt(k);
        if (v != old) {
          out[n++] = v;
        }
      }
      return n;
    }
    n = addSnapped(d, d.min(), old, out, n);
    n = addSnapped(d, d.max(), old, out, n);
    n = addSnapped(d, old + 1L, old, out, n);
    n = addSnapped(d, old - 1L, old, out, n);
    boolean other = false;
    int rows = Math.min(cs.length, JUMP_ROWS);
    int offset = cs.length > JUMP_ROWS ? random.nextInt(cs.length) : 0;
    long[] as = occCoef[i];
    for (int t = 0; t < rows; t++) {
      int p = (offset + t) % cs.length;
      int c = cs[p];
      long a = as[p];
      if (coef[c] == null) {
        other = true;
        continue;
      }
      if (a == 0 || enforcer[c] == i) {
        continue;
      }
      long excess = lhs[c] - rhs[c];
      n = addSnapped(d, (long) old - Math.floorDiv(excess, a), old, out, n);
      n = addSnapped(d, (long) old - Math.ceilDiv(excess, a), old, out, n);
    }
    if (other || selByCount[i] > 0) {
      // constraints other than linear ones say nothing about where to go: a random value
      int r = d.getElementAt(random.nextInt(d.getSize()));
      if (r != old && !has(out, n, r)) {
        out[n++] = r;
      }
    }
    return n;
  }

  // a variable of a random violated constraint that a move can change, or -1
  private int violatedVariable() {
    int c = violated[random.nextInt(violatedCount)];
    int[] s = scope[c];
    int size = s.length + (enforcer[c] >= 0 && !contains(s, enforcer[c]) ? 1 : 0);
    if (size == 0) {
      return -1;
    }
    int p = random.nextInt(size);
    int i = p < s.length ? s[p] : enforcer[c];
    if (defOf[i] >= 0) {
      i = upstream(i);
    }
    return i < 0 || fixedForMoves(i) ? -1 : i;
  }

  /**
   * A feasibility jump step: the best jump of a sample of the variables known to have a good jump,
   * or of variables of violated constraints when none is known. When no jump lowers the weighted
   * violation, every violated constraint weighs one more.
   */
  private void jumpStep() {
    if (changed == null) {
      initJumps();
    }
    clock++;
    int bestVar = -1;
    double best = 0;
    int bestSwapPartner = -1;
    int anySwapPartner = -1;
    int swapped = 0;
    // the best jump of the variables of violated constraints, even one that does not help
    int anyVar = -1;
    double any = Double.MAX_VALUE;
    for (int t = 0; t < JUMP_SAMPLE && goodCount > 0; t++) {
      if (t > 0 && expired()) {
        break;
      }
      int i = good[random.nextInt(goodCount)];
      double s = jumpOf(i);
      if (s < best) {
        best = s;
        bestVar = i;
      }
    }
    if (bestVar < 0) {
      for (int t = 0; t < JUMP_SAMPLE; t++) {
        if (t > 0 && expired()) {
          break;
        }
        int i = violatedVariable();
        if (i < 0) {
          continue;
        }
        if (grouped(i)) {
          if (swapped++ >= SWAP_VARS) {
            continue;
          }
          double s = bestSwap(i);
          if (swapPartner >= 0 && s < best) {
            best = s;
            bestVar = i;
            bestSwapPartner = swapPartner;
          }
          if (swapPartner >= 0 && s < any) {
            any = s;
            anyVar = i;
            anySwapPartner = swapPartner;
          }
          continue;
        }
        double s = jumpOf(i);
        if (s < best) {
          best = s;
          bestVar = i;
          bestSwapPartner = -1;
        }
        if (s < any && jumpValue[i] != val[i]) {
          any = s;
          anyVar = i;
          anySwapPartner = -1;
        }
      }
    }
    if (bestVar >= 0) {
      clock++;
      if (bestSwapPartner >= 0) {
        swap(bestVar, bestSwapPartner);
        return;
      }
      int v = jumpValue[bestVar];
      move(bestVar, v);
      jumpAt[bestVar] = -1;
      return;
    }
    // a local minimum: every violated constraint weighs more
    clock++;
    boolean rescale = false;
    for (int k = 0; k < violatedCount; k++) {
      int c = violated[k];
      weight[c] += 1;
      total += scaled(viol[c]);
      changed[c] = clock;
      rescale |= weight[c] > WEIGHT_LIMIT;
    }
    if (rescale) {
      total = 0;
      for (int k = 0; k < m; k++) {
        weight[k] = Math.max(1, weight[k] * 1e-6);
        total += weight[k] * scaled(viol[k]);
      }
      invalidateJumps();
    }
    // weights cannot lead out of a minimum of a few large constraints (all different): sometimes
    // make the least bad jump anyway
    if (anyVar >= 0 && random.nextInt(10) == 0) {
      if (anySwapPartner >= 0) {
        swap(anyVar, anySwapPartner);
      } else {
        move(anyVar, jumpValue[anyVar]);
        jumpAt[anyVar] = -1;
      }
    }
  }

  /**
   * Tries swaps of the values of two variables of a constraint whose violation is about how often
   * values are taken, and makes the best one if it lowers the weighted violation.
   *
   * @return false when no swap helps
   */
  private boolean swapStep(int c) {
    int[] s = scope[c];
    if (s.length < 2) {
      return false;
    }
    // a sequence swaps a variable of a violated window with any other one
    int[] from = windows[c] != null ? windows[c].violatedWindow() : null;
    if (from == null) {
      from = s;
    }
    double best = 0;
    int bi = -1;
    int bj = -1;
    for (int t = 0; t < SCAN_LIMIT; t++) {
      int i = from[random.nextInt(from.length)];
      int j = s[random.nextInt(s.length)];
      int vi = val[i];
      int vj = val[j];
      if (vi == vj
          || defOf[i] >= 0
          || defOf[j] >= 0
          || follower != null && (follower[i] || follower[j])
          || !domains[i].contains(vj)
          || !domains[j].contains(vi)) {
        continue;
      }
      if ((tabu[i] > steps || tabu[j] > steps) && random.nextInt(4) > 0) {
        continue;
      }
      beginTrial();
      moveDefined(i, vj);
      moveDefined(j, vi);
      double d = endTrial();
      if (d < best) {
        best = d;
        bi = i;
        bj = j;
      }
    }
    if (bi < 0) {
      return false;
    }
    int vi = val[bi];
    move(bi, val[bj]);
    move(bj, vi);
    tabu[bi] = steps + 3 + random.nextInt(8);
    tabu[bj] = tabu[bi];
    return true;
  }

  // a variable that is not defined and that the defined variable i depends on, or -1
  private int upstream(int i) {
    for (int depth = 0; depth < 32 && defOf[i] >= 0; depth++) {
      int[] in = defInputs[defOf[i]];
      if (in.length == 0) {
        return -1;
      }
      i = in[random.nextInt(in.length)];
    }
    return defOf[i] >= 0 ? -1 : i;
  }

  private long coef(int c, int p) {
    return coef[c] == null ? 0 : coef[c][p];
  }

  /** The values tried for variable i in the step on constraint c, where its coefficient is a. */
  private int candidates(int i, int c, long a, int[] out) {
    IntDomain d = domains[i];
    int old = val[i];
    int n = 0;
    if (d.getSize() <= SMALL_DOMAIN) {
      for (int k = 0; k < d.getSize(); k++) {
        int v = d.getElementAt(k);
        if (v != old) {
          out[n++] = v;
        }
      }
      return n;
    }
    if (a != 0 && coef[c] != null && enforcer[c] != i) {
      // the values that satisfy the row, or come nearest to it
      long excess = lhs[c] - rhs[c];
      long target = (long) old - Math.floorDiv(excess, a);
      long target2 = (long) old - Math.ceilDiv(excess, a);
      n = addSnapped(d, target, old, out, n);
      n = addSnapped(d, target2, old, out, n);
    }
    n = addSnapped(d, old + 1L, old, out, n);
    n = addSnapped(d, old - 1L, old, out, n);
    int r = d.getElementAt(random.nextInt(d.getSize()));
    if (r != old) {
      out[n++] = r;
    }
    if (coef[c] == null) {
      n = addSnapped(d, d.min(), old, out, n);
      n = addSnapped(d, d.max(), old, out, n);
      r = d.getElementAt(random.nextInt(d.getSize()));
      if (r != old) {
        out[n++] = r;
      }
    }
    if (windows[c] != null) {
      // a value on the other side of the set changes the counts of the windows
      AmongSeq seq = windows[c].seq;
      boolean in = seq.inSet(old);
      for (int t = 0; t < 8; t++) {
        r = d.getElementAt(random.nextInt(d.getSize()));
        if (seq.inSet(r) != in) {
          if (!has(out, n, r)) {
            out[n++] = r;
          }
          break;
        }
      }
    }
    return n;
  }

  // the domain values next to the target on either side
  private static int addSnapped(IntDomain d, long target, int old, int[] out, int n) {
    int t = (int) Math.max(d.min(), Math.min(d.max(), target));
    int below = d.contains(t) ? t : d.previousValue(t);
    int above = d.contains(t) ? t : d.nextValue(t);
    if (below != old && d.contains(below) && !has(out, n, below)) {
      out[n++] = below;
    }
    if (above != below && above != old && d.contains(above) && !has(out, n, above)) {
      out[n++] = above;
    }
    return n;
  }

  private static boolean has(int[] a, int n, int v) {
    for (int k = 0; k < n; k++) {
      if (a[k] == v) {
        return true;
      }
    }
    return false;
  }

  // starts again from the best assignment of this round, with some variables changed at random
  private void restart() {
    restarts++;
    int[] from = solution != null && random.nextBoolean() ? solution : bestAssignment;
    System.arraycopy(from, 0, val, 0, val.length);
    for (int k = 0; k < m; k++) {
      weight[k] = 1 + (weight[k] - 1) * 0.5;
    }
    evaluateAll();
    perturb();
  }

  // changes a few variables of violated constraints, or any, to random values
  private void perturb() {
    int changes = 1 + random.nextInt(Math.min(8, vars.length));
    for (int k = 0; k < changes; k++) {
      int i;
      if (violatedCount > 0) {
        int[] s = scope[violated[random.nextInt(violatedCount)]];
        if (s.length == 0) {
          continue;
        }
        i = s[random.nextInt(s.length)];
      } else {
        i = random.nextInt(vars.length);
      }
      if (defOf[i] >= 0 && (i = upstream(i)) < 0 || follower != null && follower[i]) {
        continue;
      }
      IntDomain d = domains[i];
      if (grouped(i)) {
        int[] g = groups[groupOf[i]];
        int j = g[random.nextInt(g.length)];
        if (j != i && d.contains(val[j]) && domains[j].contains(val[i])) {
          int vi = val[i];
          move(i, val[j]);
          move(j, vi);
        }
      } else if (!d.singleton()) {
        move(i, d.getElementAt(random.nextInt(d.getSize())));
      }
    }
  }

  /**
   * Checks the assignment, which violates no constraint of the local search, in the store and
   * reports it. For optimisation, the bound on the cost then excludes it.
   *
   * @return false when the store rejected it.
   */
  private boolean feasible() {
    if (canonicalizer != null && !canonicalize()) {
      rejected++;
      return false;
    }
    return feasible(null);
  }

  /**
   * Checks the assignment in the store and reports it, as {@link #feasible()}; when first is given,
   * fixes only those variables, then gives the others their smallest values with propagation.
   */
  private boolean feasible(int[] first) {
    int base = store.level;
    boolean ok;
    try {
      ok = (first == null ? fixInStore() : fixFirst(first)) && extraHold();
      if (ok) {
        solutions++;
        solution = val.clone();
        storeSolution = new IdentityHashMap<>();
        for (Var v : storeVariables()) {
          if (v instanceof IntVar x) {
            storeSolution.put(x, x.value());
          }
        }
        if (cost != null) {
          solutionCost = cost.value();
        }
        if (solutionHandler != null) {
          solutionHandler.accept(this);
        }
      }
    } finally {
      while (store.level > base) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
    if (!ok) {
      rejected++;
      return false;
    }
    if (cost != null) {
      tightenBound();
      stopAtLowerBound();
    }
    return true;
  }

  // a solution whose cost is the least value of the cost variable at the root, where a relaxation
  // may have bounded it already, cannot be improved: the search after local search proves it
  // (rcpsp J30 under -f ran the scheduling search alone for 5 s with the optimum found at once)
  private void stopAtLowerBound() {
    if (solutionCost <= cost.min()) {
      stopRequested = true;
    }
  }

  /**
   * Moves the assignment, which satisfies every evaluated constraint, to the symmetric one the
   * canonicalizer gives. An assignment the canonicalizer gives up on, or one that breaks an
   * evaluated constraint, is kept as it was.
   */
  private boolean canonicalize() {
    int[] before = val.clone();
    if (!canonicalizer.canonicalize(vars, val)) {
      System.arraycopy(before, 0, val, 0, val.length);
      return false;
    }
    if (Arrays.equals(before, val)) {
      return true;
    }
    canonicalized++;
    evaluateAll();
    if (violatedCount == 0) {
      return true;
    }
    // variables the canonicalizer does not know, such as the partial sums of a long sum split
    // under LCG, take the values propagation gives them from the decision variables
    if (orderCount > 0 && valuesFromStore()) {
      evaluateAll();
      if (violatedCount == 0) {
        return true;
      }
    }
    System.arraycopy(before, 0, val, 0, val.length);
    evaluateAll();
    return false;
  }

  private long canonicalized;

  /**
   * Fixes the variables of the order to their values in the store, propagates, and takes the values
   * of the other variables that propagation fixes.
   *
   * @return false when propagation fails
   */
  private boolean valuesFromStore() {
    int base = store.level;
    store.setLevel(store.level + 1);
    try {
      for (int i = 0; i < orderCount; i++) {
        IntVar x = vars[i];
        if (!x.domain.contains(val[i])) {
          return false;
        }
        if (!x.singleton()) {
          x.domain.in(store.level, x, val[i], val[i]);
        }
      }
      if (!store.consistency()) {
        return false;
      }
      for (int i = orderCount; i < vars.length; i++) {
        if (vars[i].singleton()) {
          val[i] = vars[i].value();
        }
      }
      return true;
    } catch (FailException _) {
      return false;
    } finally {
      while (store.level > base) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
  }

  /**
   * Fixes the variables of the given order to their values and propagates; then the other
   * variables, each to its value if propagation accepts it; then gives the variables still not
   * fixed their smallest value. The levels are left for the caller to remove.
   *
   * @return false when the store rejects the assignment.
   */
  private boolean fixInStore() {
    store.setLevel(store.level + 1);
    try {
      for (int i = 0; i < orderCount; i++) {
        IntVar x = vars[i];
        if (!x.domain.contains(val[i])) {
          return false;
        }
        if (!x.singleton()) {
          x.domain.in(store.level, x, val[i], val[i]);
        }
      }
      if (!store.consistency()) {
        if (DEBUG_REJECT) {
          System.out.println("% rejected by " + store.recentlyFailedConstraint);
        }
        return false;
      }
    } catch (FailException _) {
      if (DEBUG_REJECT) {
        System.out.println("% rejected (fail) by " + store.recentlyFailedConstraint);
      }
      return false;
    }
    for (int i = orderCount; i < vars.length; i++) {
      IntVar x = vars[i];
      if (x.singleton() || !x.domain.contains(val[i])) {
        continue;
      }
      store.setLevel(store.level + 1);
      boolean ok;
      try {
        x.domain.in(store.level, x, val[i], val[i]);
        ok = store.consistency();
      } catch (FailException _) {
        ok = false;
      }
      if (!ok) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
    }
    return completeOthers();
  }

  // fixes the given variables to their values, propagates, then completes the others
  private boolean fixFirst(int[] first) {
    store.setLevel(store.level + 1);
    try {
      for (int i : first) {
        IntVar x = vars[i];
        if (!x.domain.contains(val[i])) {
          return false;
        }
        if (!x.singleton()) {
          x.domain.in(store.level, x, val[i], val[i]);
        }
      }
      if (!store.consistency()) {
        return false;
      }
    } catch (FailException _) {
      return false;
    }
    return completeOthers();
  }

  /**
   * Checks the constraints given with {@link Builder#extraConstraints}, which the store does not
   * have, against the values the store holds.
   */
  private boolean extraHold() {
    if (extra == null) {
      return true;
    }
    ToIntFunction<IntVar> fixed = IntVar::value;
    for (Constraint c : extra) {
      LinearForm f = LinearForms.of(c);
      if (f != null) {
        long sum = 0;
        for (int k = 0; k < f.vars().length; k++) {
          sum += f.weights()[k] * f.vars()[k].value();
        }
        if (amount(f.relation(), sum, f.c()) != 0) {
          return false;
        }
      } else if (!(c instanceof Violation v) || v.violation(fixed) != 0) {
        return false;
      }
    }
    return true;
  }

  // gives the variables still not fixed their smallest value, with propagation
  private boolean completeOthers() {
    try {
      for (Var v : storeVariables()) {
        if (v instanceof IntVar x && !x.singleton()) {
          store.setLevel(store.level + 1);
          x.domain.in(store.level, x, x.min(), x.min());
          if (!store.consistency()) {
            return false;
          }
        }
      }
    } catch (FailException _) {
      return false;
    }
    return true;
  }

  private void tightenBound() {
    long bound = solutionCost;
    if (sharedBound != null) {
      bound = Math.min(bound, sharedBound.getAsInt());
    }
    rhs[boundRow] = bound - 1;
    setViolation(boundRow, currentViolation(boundRow));
    if (changed != null) {
      changed[boundRow] = clock;
    }
  }

  // whether the scheduling search has gone without a better schedule for its patience: the fixed
  // patience, or with a factor that much times the time to the last better schedule, at least the
  // minimum (a project schedule whose best schedule came at once need not wait 5 s for another)
  private boolean scheduleStalled(long lastProgress) {
    if (patienceMillis <= 0) {
      return false;
    }
    long wait = patienceMillis;
    if (patienceFactor > 0) {
      long found = lastProgress - solveStarted;
      wait = Math.min(wait, Math.max(patienceMinimumMillis, (long) (patienceFactor * found)));
    }
    return now() - lastProgress > wait;
  }

  // the time of the clock in milliseconds: the wall clock, or under a virtual clock the work done
  // (evaluations, steps, the stop queries of the scheduling searches and the readings of the
  // clock), so that the search stops at the same step whatever the load of the machine
  private long now() {
    if (workPerMs <= 0) {
      return System.currentTimeMillis();
    }
    // each reading counts too, so that the clock moves on in a phase without other work
    clockReads++;
    return (evaluations + steps + scheduleCalls + clockReads) / workPerMs;
  }

  private boolean expired() {
    return stopRequested || now() >= deadline;
  }

  private boolean timeUp() {
    if (stopRequested) {
      return true;
    }
    if (now() >= deadline) {
      return true;
    }
    if (sharedBound != null && boundRow >= 0) {
      int b = sharedBound.getAsInt();
      if (b != Integer.MAX_VALUE && b - 1L < rhs[boundRow]) {
        rhs[boundRow] = b - 1L;
        setViolation(boundRow, currentViolation(boundRow));
        if (changed != null) {
          changed[boundRow] = clock;
        }
      }
    }
    return false;
  }

  @Override
  public String toString() {
    return "LocalSearch(vars="
        + (vars == null ? 0 : vars.length)
        + ", linear="
        + linearCount
        + ", checked="
        + checkedCount
        + ", unsupported="
        + unsupportedCount
        + ", "
        + classes
        + ")";
  }

  /** Builds a {@link LocalSearch}. */
  public static final class Builder {

    private final Store store;
    private IntVar cost;
    private long timeLimitMillis;
    private Consumer<LocalSearch> solutionHandler;
    private IntSupplier sharedBound;
    private boolean firstSolution;
    private long seed = 1;
    private IntVar[] order;
    private IntVar[] hintVars;
    private int[] hintValues;
    private long stallSteps = 20_000;
    private long patienceMillis;

    private double patienceFactor;

    private long patienceMinimumMillis;
    private long workPerMs;
    private Collection<? extends Var> defined;
    private Collection<? extends IntVar> substituted = List.of();
    private Collection<? extends Constraint> extra;
    private boolean jump;
    private boolean permutations = true;
    private int scheduling = SCHEDULE_NS | SCHEDULE_N4;
    private boolean scheduleOnly;
    private boolean skipImplied = true;
    private boolean tableKeys = true;
    private boolean follow = true;
    private Collection<? extends Constraint> symmetry = List.of();
    private Canonicalizer canonicalizer;

    private Builder(Store store) {
      this.store = store;
    }

    /**
     * Minimises a cost variable. Each solution found adds the bound that the next one is better.
     *
     * @param cost the cost variable.
     * @return this builder.
     */
    public Builder minimize(IntVar cost) {
      this.cost = cost;
      return this;
    }

    /**
     * Sets the variables given values first in the initial assignment, in this order; the others
     * follow in the order of the constraints.
     *
     * @param vars the variables.
     * @return this builder.
     */
    public Builder order(IntVar... vars) {
      this.order = vars.clone();
      return this;
    }

    /**
     * Gives values that the initial assignment takes where they are in the domains.
     *
     * @param vars the variables.
     * @param values their values.
     * @return this builder.
     */
    public Builder hint(IntVar[] vars, int[] values) {
      if (vars.length != values.length) {
        throw new IllegalArgumentException("a hint needs one value per variable");
      }
      this.hintVars = vars.clone();
      this.hintValues = values.clone();
      return this;
    }

    /**
     * Sets the time limit.
     *
     * @param limit the limit.
     * @return this builder.
     */
    public Builder timeLimit(Duration limit) {
      this.timeLimitMillis = limit.toMillis();
      return this;
    }

    /**
     * Counts the time limit and the patience on a virtual clock of work instead of the wall clock:
     * evaluations of constraints, steps, the stop queries of the scheduling searches and the
     * readings of the clock, so that the search repeats whatever the load of the machine.
     *
     * @param workPerMs the work that counts as one millisecond, or 0 for the wall clock
     * @return this builder.
     */
    public Builder virtualClock(long workPerMs) {
      this.workPerMs = workPerMs;
      return this;
    }

    /**
     * Sets the seed of the random choices.
     *
     * @param seed the seed.
     * @return this builder.
     */
    public Builder seed(long seed) {
      this.seed = seed;
      return this;
    }

    /**
     * Makes optimisation stop at its first solution too.
     *
     * @param first true to stop at the first solution.
     * @return this builder.
     */
    public Builder stopAtFirstSolution(boolean first) {
      this.firstSolution = first;
      return this;
    }

    /**
     * Sets after how many steps without fewer violated constraints the search starts again from the
     * best assignment.
     *
     * @param steps the steps.
     * @return this builder.
     */
    public Builder stallSteps(long steps) {
      this.stallSteps = steps;
      return this;
    }

    /**
     * Chooses the moves as feasibility jump does: each variable of a violated constraint has a jump
     * value, the value that most lowers the weighted violation of all its constraints, and the best
     * jump of a sample of variables is made; when none lowers it, every violated constraint weighs
     * more. Otherwise (the default) a step picks one violated constraint and moves one of its
     * variables.
     *
     * @param jump true for feasibility jump moves.
     * @return this builder.
     */
    public Builder jump(boolean jump) {
      this.jump = jump;
      return this;
    }

    /**
     * Searches the machine sequences of a disjunctive scheduling model with critical-path moves
     * when the model has one (cumulative resources on which no two tasks fit together, precedences
     * between their starts) and the cost is the makespan. Default {@link #SCHEDULE_NS} | {@link
     * #SCHEDULE_N4}.
     *
     * @param kinds the neighbourhoods, of {@link #SCHEDULE_NS}, {@link #SCHEDULE_N1} and {@link
     *     #SCHEDULE_N4}; 0 turns the scheduling search off.
     * @return this builder.
     */
    public Builder scheduling(int kinds) {
      this.scheduling = kinds;
      return this;
    }

    /**
     * Runs only the scheduling search of {@link #scheduling(int)}: the search is not applicable
     * when the model has no unary resource (a {@code CumulativeBasic}), no disjunctive schedule
     * whose makespan is the cost or no precedences between the tasks (an open shop), and it ends
     * when the schedules give way instead of going on with the general moves.
     *
     * @param scheduleOnly true for the scheduling search only.
     * @return this builder.
     */
    public Builder scheduleOnly(boolean scheduleOnly) {
      this.scheduleOnly = scheduleOnly;
      return this;
    }

    /**
     * Keeps the variables of an all different constraint over one domain of as many values as
     * variables a permutation, moved only by swaps (default true).
     *
     * @param on whether to.
     * @return this builder.
     */
    public Builder permutations(boolean on) {
      permutations = on;
      return this;
    }

    /**
     * Whether the other columns of a table with a key column follow the key as definitions (default
     * true), see {@link HybridTable#keyColumn()}; a table whose columns all follow is not
     * evaluated.
     *
     * @param on true to define the columns by the key.
     * @return this builder.
     */
    public Builder tableKeys(boolean on) {
      tableKeys = on;
      return this;
    }

    /**
     * Whether a variable of the lists of element constraints that nothing else reads follows them
     * (default true): it is not moved itself, but takes the value most of the element constraints
     * selecting it ask for, see {@link SelectingViolation#selectedEquals()}.
     *
     * @param on whether to.
     * @return this builder.
     */
    public Builder follow(boolean on) {
      follow = on;
      return this;
    }

    /**
     * Whether the constraints the store marks as implied by the others ({@link
     * Store#isImplied(Constraint)}) are left out of the evaluation (default true). The store still
     * checks every solution against them.
     *
     * @param skip true to leave them out.
     * @return this builder.
     */
    public Builder skipImplied(boolean skip) {
      skipImplied = skip;
      return this;
    }

    /**
     * Leaves symmetry breaking constraints out of the evaluation: an assignment that satisfies the
     * others is mapped by the canonicalizer onto a symmetric one before the store checks it.
     *
     * @param constraints the symmetry breaking constraints.
     * @param canonicalizer the mapping onto solutions that satisfy them.
     * @return this builder.
     */
    public Builder symmetry(
        Collection<? extends Constraint> constraints, Canonicalizer canonicalizer) {
      this.symmetry = constraints;
      this.canonicalizer = canonicalizer;
      return this;
    }

    /**
     * Adds constraints of the model that are not imposed in the store, such as clauses kept for a
     * SAT solver. The store does not check them, so they must be ones the local search evaluates
     * (linear ones, or ones that measure their violation).
     *
     * @param constraints the constraints, not imposed.
     * @return this builder.
     */
    public Builder extraConstraints(Collection<? extends Constraint> constraints) {
      this.extra = constraints;
      return this;
    }

    /**
     * Gives the variables the model defines as functions of others (FlatZinc's defined variables).
     * A constraint that gives such a variable as a function of its other variables then keeps it at
     * that value: the local search moves the other variables, and the defined ones follow.
     *
     * @param vars the defined variables.
     * @return this builder.
     */
    public Builder defined(Collection<? extends Var> vars) {
      this.defined = vars;
      return this;
    }

    /**
     * Gives variables that are each defined by one linear equality, such as the block sums of a
     * long sum split for lazy clause generation, and occur in linear constraints only. Local search
     * replaces them in those constraints by their definitions and leaves them out, so a move
     * changes a long sum at once.
     *
     * @param vars the variables
     * @return this builder
     */
    public Builder substituted(Collection<? extends IntVar> vars) {
      this.substituted = vars;
      return this;
    }

    /**
     * Stops the search when it has neither found a solution nor reached fewer violated constraints
     * than before for this long.
     *
     * @param patience the time, or zero for no such limit.
     * @return this builder.
     */
    public Builder patience(Duration patience) {
      this.patienceMillis = patience.toMillis();
      return this;
    }

    /**
     * Stops the scheduling search sooner than the patience once it has gone without a better
     * schedule for factor times as long as it took to find the last one, but not before minimum.
     *
     * @param factor the multiple of the time to the last better schedule, or zero for the patience
     *     alone.
     * @param minimum the least time the scheduling search waits for a better schedule.
     * @return this builder.
     */
    public Builder relativePatience(double factor, Duration minimum) {
      this.patienceFactor = factor;
      this.patienceMinimumMillis = minimum.toMillis();
      return this;
    }

    /**
     * Sets what is done with each solution, called with the store in the state of the solution (all
     * variables fixed) at a level above the root that is removed afterwards.
     *
     * @param handler the handler.
     * @return this builder.
     */
    public Builder onSolution(Consumer<LocalSearch> handler) {
      this.solutionHandler = handler;
      return this;
    }

    /**
     * Sets a bound on the cost shared with other searches: a solution must be better than it.
     *
     * @param bound the bound, {@link Integer#MAX_VALUE} while there is none.
     * @return this builder.
     */
    public Builder sharedBound(IntSupplier bound) {
      this.sharedBound = bound;
      return this;
    }

    /**
     * Builds the local search.
     *
     * @return the local search.
     */
    public LocalSearch build() {
      return new LocalSearch(this);
    }
  }

  /**
   * The extra constraints in their order, with a set for {@code contains}: they are the clauses of
   * the SAT solver, and the substitution of defined variables asks for each constraint of the store
   * whether it is one of them, a pass over a list each time (MiniZinc Challenge 2026 atp-stage2
   * instance9-stage2, 64,000 clauses: 12 s before local search started).
   */
  private static final class IndexedConstraints extends AbstractCollection<Constraint> {
    private final List<Constraint> list;
    private final Set<Constraint> set = Collections.newSetFromMap(new IdentityHashMap<>());

    // the constraints indexed, or null for none
    static IndexedConstraints of(Collection<? extends Constraint> constraints) {
      return constraints == null ? null : new IndexedConstraints(constraints);
    }

    private IndexedConstraints(Collection<? extends Constraint> constraints) {
      list = new ArrayList<>(constraints);
      set.addAll(list);
    }

    @Override
    public Iterator<Constraint> iterator() {
      return Collections.unmodifiableList(list).iterator();
    }

    @Override
    public int size() {
      return list.size();
    }

    @Override
    public boolean contains(Object o) {
      return set.contains(o);
    }
  }
}
