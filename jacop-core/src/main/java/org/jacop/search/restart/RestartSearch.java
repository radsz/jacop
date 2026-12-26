/*
 * RestartSearch.java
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

package org.jacop.search.restart;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Optional;
import java.util.Set;
import lombok.extern.slf4j.Slf4j;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.XltC;
import org.jacop.core.FailException;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.search.CostVariableHandler;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.PrioritySearch;
import org.jacop.search.Search;
import org.jacop.search.SearchHandlerRegistry;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.SimpleSolutionListener;
import org.jacop.search.SolutionListener;
import org.jacop.search.free.FreeSearch;

/**
 * Implements restart search. Only cost as IntVar is possible.
 *
 * @param <T> type of variables used in this search.
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class RestartSearch<T extends Var> {

  final Store store;
  final DepthFirstSearch<T> search;
  final SelectChoicePoint<T> select;
  final Calculator calculator;
  final Var cost;
  // relax and reconstruct
  SolutionListener<T> lastSolutionListener;
  CustomReport reportSolution;
  Search<T> lastNotNullSearch;
  int intCostValue = Integer.MAX_VALUE;
  double floatCostValue = Double.MAX_VALUE;
  // the cost bound imposed last, so that it is imposed only when it improves
  int boundedIntCost = Integer.MAX_VALUE;
  double boundedFloatCost = Double.MAX_VALUE;
  int numberRestarts;
  boolean atLeastOneSolution;
  boolean timeOutCheck;
  long timeOut;
  IntVar[] rarVars;
  int probability;
  int[] values;
  // the number of variables relax and reconstruct fixed in the current run
  int fixedInRun;
  int restartsLimit; // no limit
  boolean restartsLimitReached;
  // whether the search stopped because there is nothing more to search
  boolean complete;
  // code run at the root of every run (MiniZinc on_restart)
  RestartHook hook;
  // outcome of the last run, given to the hook
  int status = RestartHook.START;
  // solutions found in the current run
  int solutionsInRun;

  /**
   * Constructs a restart search with the given parameters.
   *
   * @param store the constraint store.
   * @param s the depth first search to use.
   * @param sel the choice point selection heuristic.
   * @param calculator the calculator for computing restart limits.
   * @param cost the cost variable for optimization, or null for satisfaction search.
   */
  public RestartSearch(
      Store store, DepthFirstSearch<T> s, SelectChoicePoint<T> sel, Calculator calculator, T cost) {
    this.search = s;
    this.calculator = calculator;
    this.cost = cost;
    this.select = sel;
    this.store = store;

    for (DepthFirstSearch<T> ns : searches()) {
      if (ns instanceof PrioritySearch<T> prioritySearch) {
        prioritySearch.addRestartCalculator(prioritySearch, calculator);
      }

      // add calculator & do not assign solutions
      ns.setConsistencyListener(calculator.on(ns.getConsistencyListener()));
      ns.setAssignSolution(false);
      ns.setPrintInfo(false);
    }

    // the last search of the chain of first child searches
    DepthFirstSearch<T> ns = search;
    lastNotNullSearch = ns;
    while (ns != null) {
      lastNotNullSearch = ns;
      ns = firstChild(ns);
    }

    if (cost != null) {
      lastSolutionListener = lastNotNullSearch.getSolutionListener();
      // a solution is found by a search without child searches, which can be an alternative child
      // search of a search (setChildSearch with several searches) and not only the last search of
      // the chain of first children
      for (DepthFirstSearch<T> s1 : searches()) {
        if (s1.childSearches == null) {
          addCostListener(s1.getSolutionListener());
        }
      }
    }
  }

  /**
   * Adds a cost listener to the child listeners of a solution listener. The child listeners a
   * caller set are kept; a cost listener of an earlier restart search over the same search is
   * replaced.
   *
   * @param listener the solution listener of a search that finds solutions.
   */
  @SuppressWarnings("unchecked")
  private void addCostListener(SolutionListener<T> listener) {
    if (!(listener instanceof SimpleSolutionListener<T> simple)
        || simple.childrenSolutionListeners == null) {
      listener.setChildrenListeners(new CostListener<>());
      return;
    }
    List<SolutionListener<T>> children = new ArrayList<>();
    for (SolutionListener<T> child : simple.childrenSolutionListeners) {
      if (!(child instanceof RestartSearch<?>.CostListener<?>)) {
        children.add(child);
      }
    }
    children.add(new CostListener<>());
    listener.setChildrenListeners(children.toArray(new SolutionListener[0]));
  }

  /**
   * The searches of the tree of child searches below the master search, each once, in preorder.
   *
   * @return the searches.
   */
  @SuppressWarnings("unchecked")
  private List<DepthFirstSearch<T>> searches() {
    List<DepthFirstSearch<T>> result = new ArrayList<>();
    Set<DepthFirstSearch<T>> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    Deque<DepthFirstSearch<T>> stack = new ArrayDeque<>();
    stack.push(search);
    while (!stack.isEmpty()) {
      DepthFirstSearch<T> ns = stack.pop();
      if (!seen.add(ns)) {
        continue;
      }
      result.add(ns);
      if (ns.childSearches != null) {
        for (int i = ns.childSearches.length - 1; i >= 0; i--) {
          if (ns.childSearches[i] instanceof DepthFirstSearch<?> child) {
            stack.push((DepthFirstSearch<T>) child);
          }
        }
      }
    }
    return result;
  }

  @SuppressWarnings("unchecked")
  private DepthFirstSearch<T> firstChild(DepthFirstSearch<T> ns) {
    return ns.childSearches != null && ns.childSearches[0] instanceof DepthFirstSearch<?> child
        ? (DepthFirstSearch<T>) child
        : null;
  }

  /**
   * Constructs a restart search without a cost variable (satisfaction search).
   *
   * @param store the constraint store.
   * @param s the depth first search to use.
   * @param sel the choice point selection heuristic.
   * @param calculator the calculator for computing restart limits.
   */
  public RestartSearch(
      Store store, DepthFirstSearch<T> s, SelectChoicePoint<T> sel, Calculator calculator) {
    this(store, s, sel, calculator, null);
  }

  /**
   * Performs the restart search, iteratively restarting until a solution is found or limits are
   * reached.
   *
   * @return true if the search ended without being stopped and found a solution; false if it found
   *     none, and also when its solution limit or its time-out stopped it, whether or not it found
   *     solutions before: {@link #atLeastOneSolution()} tells whether it found one.
   */
  public boolean labeling() {

    store.setLevel(store.level + 1);
    boolean restart = true;
    while (restart) {

      if (hook != null && hook.completeMarked()) {
        complete = true;
        break;
      }

      boolean result = runOneRestartIteration();

      cleanupAfterIterationIfRar();

      atLeastOneSolution |= result;

      Optional<Boolean> exit = checkRestartExitConditions();
      if (exit.isPresent()) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
        return exit.get();
      }

      restart = computeNextResult(result);
      complete = !restart && !stoppedIncomplete;
      if (restart && restartsLimit > 0 && numberRestarts >= restartsLimit) {
        // the search is incomplete only when it would restart once more
        restartsLimitReached = true;
        break;
      }
      boolean repeated = repeatsLastRun(result || solutionsInRun > 0);
      calculator.newLimit();
      if (repeated) {
        // the same run again would follow the same path to the same cut, and the search never
        // ends: the limit grows until the tree of the run fits in it
        calculator.setFailLimit(Math.min(2 * calculator.getFailLimit() + 1, Long.MAX_VALUE / 4));
      }

      if (restart) {
        numberRestarts++;
      }
    }

    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    return atLeastOneSolution;
  }

  private void cleanupAfterIterationIfRar() {
    if (rarVars != null || hook != null) {
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
    }
  }

  /**
   * Whether the run that just ended repeated an earlier one: a limit that does not grow (see {@link
   * Calculator#grows()}) cut both without a solution after as many nodes and wrong decisions, with
   * no solution and no growth of the limit between them. A search that takes the same decisions in
   * each run, as one without weights or random values does, then never gets past the cut. A search
   * with a state of its own that carries over from run to run, such as shaving, may take a few runs
   * in turn and repeat them in a cycle, so every cut since the last solution or growth counts, not
   * only the last one. A constant limit allows only finitely many such cuts, so the limit grows in
   * the end also when the runs differ by random values or weights.
   *
   * @param solution whether the run found a solution.
   * @return true if the limit of the next run must grow.
   */
  private boolean repeatsLastRun(boolean solution) {
    long[] work = work();
    long nodes = work[0] - workBefore[0];
    long wrong = work[1] - workBefore[1];
    if (solution
        || hook != null
        || rarVars != null
        || calculator.grows()
        || !calculator.pointsExhausted()) {
      cuts.clear();
      return false;
    }
    boolean same = !cuts.add(List.of(nodes, wrong));
    if (same) {
      cuts.clear();
    }
    return same;
  }

  // the nodes and wrong decisions of the runs that a constant limit cut since the last solution or
  // growth of the limit
  private final Set<List<Long>> cuts = new HashSet<>();
  // the nodes and wrong decisions of the searches before the current run
  private long[] workBefore = new long[2];

  private long[] work() {
    long nodes = 0;
    long wrong = 0;
    for (DepthFirstSearch<T> ns : searches()) {
      nodes += ns.getNodes();
      wrong += ns.getWrongDecisions();
    }
    return new long[] {nodes, wrong};
  }

  private boolean runOneRestartIteration() {
    workBefore = work();
    fixedInRun = 0;
    solutionsInRun = 0;
    if (rarVars != null || hook != null) {
      store.setLevel(store.level + 1);
      if (rarVars != null && values != null) {
        fixedInRun = assignRelaxedVariables();
      }
      if (hook != null && !runHook()) {
        status = nextStatus(false);
        return false;
      }
    }

    boolean result;
    if (cost == null) {
      result = search.labeling(store, select);
    } else {
      result = search.labeling(store, select, cost);
    }
    if (hook != null) {
      status = nextStatus(solutionsInRun > 0 || cost == null && result);
    }
    return result;
  }

  /**
   * The status of the run that just ended, as the hook sees it in the next run. Until the first
   * solution it stays START, as in Chuffed, so the neighbourhoods of a model, which use the last
   * solution, apply only once there is one.
   *
   * @param solutionFound whether the run found a solution.
   * @return the status for the next run.
   */
  private int nextStatus(boolean solutionFound) {
    if (solutionFound) {
      return RestartHook.SAT;
    }
    if (!atLeastOneSolution) {
      return RestartHook.START;
    }
    return calculator.pointsExhausted() ? RestartHook.UNKNOWN : RestartHook.UNSAT;
  }

  /**
   * Runs the hook at the root of the run.
   *
   * @return false if the values of the hook fail.
   */
  private boolean runHook() {
    try {
      hook.restart(store, status);
      return true;
    } catch (FailException _) {
      store.clearChanged();
      return false;
    }
  }

  /**
   * Whether the solutions found reach the solution limit. The limit is the master search's, which
   * counts the solutions, when it has one: a later search of the chain can have a limit of its own
   * that is not one of the whole search, such as the FlatZinc search that only checks that the
   * variables a search on output variables leaves out can be completed, which stops at its first
   * solution also when all solutions are requested. Its limit of 1 ended the restart search after
   * its first run as if the search were complete, and Fz2jacop -a claimed a solution of the probe
   * run (org.jacop.fz.lpProbe) optimal. The limit of the last search is taken only when the master
   * search has none.
   */
  private boolean solutionLimitReached() {
    int sl = limitOf(search.getSolutionListener());
    if (sl <= 0) {
      sl = limitOf(lastNotNullSearch.getSolutionListener());
    }
    return sl > 0 && search.getSolutionListener().solutionsNo() >= sl;
  }

  private static int limitOf(SolutionListener<?> listener) {
    return listener instanceof SimpleSolutionListener<?> s ? s.solutionLimit : -1;
  }

  /** Returns Optional.of(true) for success, Optional.of(false) for failure, empty to continue. */
  private Optional<Boolean> checkRestartExitConditions() {
    if (solutionLimitReached()) {
      return Optional.of(Boolean.FALSE);
    }
    if (store.isInterrupted()) {
      // every run now fails at its root: neither the hook nor relax and reconstruct would end the
      // restarts, and a run that fails at once proves nothing
      return Optional.of(Boolean.FALSE);
    }
    if (timeOutCheck && clock() > timeOut) {
      search.timeOutOccured = true;
      log.info("%% =====TIME-OUT=====");
      return Optional.of(Boolean.FALSE);
    }
    return Optional.empty();
  }

  // whether the restarts end after a run that was cut by something else than the calculator
  private boolean stoppedIncomplete;

  /** Whether no search of the chain stopped at a time-out or skipped a branch in the last run. */
  private boolean runExploredCompletely() {
    for (DepthFirstSearch<T> ns : searches()) {
      if (!ns.exploredCompletely()) {
        return false;
      }
    }
    return true;
  }

  private boolean computeNextResult(boolean result) {
    // the run explored the whole search space: it was not cut by its fail limit and relax and
    // reconstruct fixed no variable
    // the hook fixes variables in every run, so only the hook can end the search
    boolean exhausted = !calculator.pointsExhausted() && fixedInRun == 0 && hook == null;
    // a run that LDS, credit search or a time-out of a search cut ends the restarts as one that
    // explored everything, but the search is not complete
    stoppedIncomplete = exhausted && (cost != null || !result) && !runExploredCompletely();
    if (result) {
      if (cost == null || exhausted) {
        return false;
      }
      return boundCost();
    }
    // no result from search
    if (exhausted) {
      return false;
    }
    if (cost != null) {
      return boundCost();
    }
    return !atLeastOneSolution;
  }

  /**
   * Imposes that the next solution is better than the last one found, unless that bound is already
   * imposed.
   *
   * @return false if no better solution exists.
   */
  boolean boundCost() {

    Constraint bound = null;
    CostVariableHandler costHandler = null;
    // a restart that found no better solution must not impose the same bound again
    if (cost instanceof IntVar v) {
      if (intCostValue < boundedIntCost) {
        bound = new XltC(v, intCostValue);
        boundedIntCost = intCostValue;
      }
    } else if (floatCostValue < boundedFloatCost) {
      costHandler = SearchHandlerRegistry.getInstance().findCostHandler(cost);
      if (costHandler != null) {
        bound = costHandler.createCostConstraint(cost, floatCostValue);
        boundedFloatCost = floatCostValue;
      }
    }
    if (bound == null) {
      return true;
    }
    store.impose(bound);
    if (costHandler != null) {
      // a float domain skips a narrowing too small for propagation (minReduction, the stall rule),
      // so the bound is also applied to the domain outside propagation, where nothing is skipped
      try {
        costHandler.updateCostDomain(store, cost, floatCostValue);
      } catch (FailException e) {
        return false;
      }
    }
    // The bound prunes once, when it is imposed (it is not woken by later changes of the cost), so
    // it must prune at this level, below the runs. Relax and reconstruct starts its runs one level
    // higher, and the pruning would be undone with the level of the first run after the bound.
    return store.consistency();
  }

  public int getIntCost() {
    return intCostValue;
  }

  public double getFloatCost() {
    return floatCostValue;
  }

  /**
   * Adds a custom reporter to be called when a solution is found.
   *
   * @param r the custom report to add.
   */
  public void addReporter(CustomReport r) {
    reportSolution = r;
  }

  /**
   * Returns the number of restarts performed so far.
   *
   * @return the number of restarts.
   */
  public int restarts() {
    return numberRestarts;
  }

  /**
   * Sets the timeout in seconds after which the search will exit.
   *
   * @param timeout the number of seconds before the search exits.
   */
  public void setTimeOut(long timeout) {
    setTimeOutMilliseconds(timeout * 1000);
  }

  /**
   * Sets the timeout in milliseconds after which the search will exit. Under the virtual clock
   * ({@link FreeSearch#VIRTUAL_CLOCK}) the milliseconds count calls of consistency of the store,
   * {@link FreeSearch#VIRTUAL_PROPAGATIONS_PER_MS} to a millisecond, as for the depth-first search.
   *
   * @param timeout the number of milliseconds before the search exits.
   */
  public void setTimeOutMilliseconds(long timeout) {
    timeOutCheck = true;
    timeOut = clock() + (FreeSearch.VIRTUAL_CLOCK ? virtualCalls(timeout) : timeout);
  }

  // the clock of the time-out: the wall clock, or under the virtual clock the calls of consistency
  private long clock() {
    return FreeSearch.VIRTUAL_CLOCK ? store.numberConsistencyCalls : System.currentTimeMillis();
  }

  // the calls of consistency that count as the milliseconds under the virtual clock, without
  // passing the largest time point
  private long virtualCalls(long millis) {
    long rate = FreeSearch.VIRTUAL_PROPAGATIONS_PER_MS;
    long calls = millis < Long.MAX_VALUE / rate ? millis * rate : Long.MAX_VALUE;
    return Math.min(calls, Long.MAX_VALUE - store.numberConsistencyCalls);
  }

  /**
   * Configures relax-and-reconstruct with the given variables and probability.
   *
   * @param vs the variables to relax.
   * @param p the probability (0-100) of fixing each variable to its previous solution value.
   */
  public void setRelaxAndReconstruct(IntVar[] vs, int p) {

    rarVars = new IntVar[vs.length];
    System.arraycopy(vs, 0, rarVars, 0, vs.length);
    probability = p;
  }

  /**
   * Assigns relaxed variables to their previous solution values based on the configured
   * probability.
   *
   * @return the number of variables fixed to their previous solution values.
   */
  public int assignRelaxedVariables() {

    int fixed = 0;
    for (int i = 0; i < rarVars.length; i++) {
      IntVar v = rarVars[i];
      // fixed with a probability of probability percent; a value of the last solution may have
      // been pruned by the bound on the cost
      if (Store.getRandom().nextInt(100) < probability
          && !v.singleton()
          && v.domain.contains(values[i])) {
        v.domain.inValue(store.level, v, values[i]);
        fixed++;
      }
    }
    return fixed;
  }

  public int[] getLastSolution() {
    return values;
  }

  public IntVar[] getRelaxedVariables() {
    return rarVars;
  }

  public int getProbability() {
    return probability;
  }

  /**
   * Sets the code run at the root of every run, for MiniZinc's on_restart. With a hook the search
   * does not end when a run explores its whole tree, since the hook may restrict every run; it ends
   * when the hook marks it complete, when no better solution exists, or at a limit.
   *
   * @param hook the code to run at the root of every run.
   */
  public void setRestartHook(RestartHook hook) {
    this.hook = hook;
  }

  public void setRestartsLimit(int l) {
    restartsLimit = l;
  }

  /**
   * Returns whether the search stopped because it reached the limit on the number of restarts, in
   * which case it is not complete.
   *
   * @return true if the restart limit stopped the search.
   */
  public boolean restartsLimitReached() {
    return restartsLimitReached;
  }

  /**
   * Returns whether the search stopped because there was nothing more to search: a solution of a
   * satisfaction problem was found, or the whole search space was explored, so the last solution is
   * optimal or there is none. With relax and reconstruct this needs a run that fixed no variable
   * and explored its whole tree, or a bound on the cost that fails without any variable fixed.
   *
   * @return true if the search is complete.
   */
  public boolean complete() {
    return complete;
  }

  /**
   * Returns whether at least one solution has been found during the search.
   *
   * @return true if at least one solution was found, false otherwise.
   */
  public boolean atLeastOneSolution() {
    return atLeastOneSolution;
  }

  /** Listener that tracks cost for optimization search. */
  public class CostListener<T extends Var> extends SimpleSolutionListener<T> {

    /** {@inheritDoc} */
    @Override
    public boolean executeAfterSolution(Search<T> search, SelectChoicePoint<T> select) {

      boolean returnCode = super.executeAfterSolution(search, select);

      solutionsInRun++;
      if (hook != null) {
        hook.solution();
      }

      if (reportSolution != null) {
        reportSolution.report();
      }

      if (cost instanceof IntVar v) {
        intCostValue = v.value();
      } else {
        CostVariableHandler costHandler = SearchHandlerRegistry.getInstance().findCostHandler(cost);
        if (costHandler != null) {
          floatCostValue = costHandler.getCostValue(cost);
        }
      }

      if (rarVars != null) {
        values = new int[rarVars.length];
        for (int i = 0; i < rarVars.length; i++) {
          values[i] = rarVars[i].value();
        }
      }

      return returnCode;
    }
  }
}
