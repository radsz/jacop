/*
 * PrioritySearch.java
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

package org.jacop.search;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.DoubleUnaryOperator;
import lombok.extern.slf4j.Slf4j;
import org.jacop.constraints.XltC;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.search.restart.Calculator;

/**
 * PrioritySearch selects first a row in the matrix based on metric of the variable at the pririty
 * vector. As soon as a row is choosen, variables are selected for indomain method. The row
 * selection is done with the help of pririty variable comparatos. Two comparators can be employed
 * main and tiebreaking one. If two are not sufficient to differentiate two rows than the
 * lexigraphical ordering is used.
 *
 * <p>Based on paper "Priority Search with MiniZinc" by Thibaut Feydy, Adrian Goldwaser, Andreas
 * Schutt, Peter J. Stuckey,and Kenneth D. Young, in ModRef'2017: The Sixtenth International
 * Workshop on Constraint Modelling and Reformulation at CP 2017.
 *
 * <p>A priority search runs its sub-searches and takes their time-outs, solutions and statistics.
 * It does not use the limits and listeners of a depth first search that it inherits other than its
 * initialize, exit and solution listeners and its solution limit: node, decision, wrong decision
 * and backtrack limits, its own time-out, and the consistency, decision, time-out, exit child and
 * last subtree listeners are ignored, and so is the select given to {@link #labeling(Store,
 * SelectChoicePoint)}. Set limits and listeners on the sub-searches instead.
 *
 * @param <T> type of variable being used in the Search.
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
@Slf4j
@SuppressWarnings("serial")
public class PrioritySearch<T extends Var> extends DepthFirstSearch<T> {

  static final boolean DEBUG_ALL = false;

  int n; // length of priority variables and sub-vectors
  T[] priority;
  ComparatorVariable<T> comparator;
  ComparatorVariable<T> tieBreak;

  List<DepthFirstSearch<T>> search;

  BitSet visited;

  List<T> allVars;

  int noSolutions;

  int solutionsLimit = -1; // Integer.MAX_VALUE;

  private static final String SOLUTION_COST_IS = "Solution cost is {}";

  /**
   * It constructs a PrioritySearch.
   *
   * @param priority prority variables used to select a sub-vector of vars (row)
   * @param dfs vector of depth first searches to be selected from; they must have SelectChoicePoint
   *     set.
   * @param comparator the variable comparator to choose the proper sub.search. // * @param indomain
   *     variable ordering value to be used to determine value for a given variable.
   */
  public PrioritySearch(T[] priority, ComparatorVariable<T> comparator, DepthFirstSearch<T>[] dfs) {
    int pLength = priority.length;
    int vLength = dfs.length;
    if (pLength != vLength) {
      throw new RuntimeException(
          "length of priority variables and depth first searches must be the same");
    }

    n = priority.length;
    this.priority = priority;
    this.comparator = comparator;
    this.visited = new BitSet(n);

    search = new ArrayList<>(2 * dfs.length);
    for (int i = 0; i < 2 * dfs.length; i++) {
      search.add(null);
    }
    for (int i = 0; i < n; i++) {

      dfs[i].setMasterSearch(this);
      search.set(2 * i, dfs[i]);
      if (!(dfs[i] instanceof PrioritySearch) && dfs[i].heuristic == null) {
        throw new RuntimeException("heuristic in depth first search must be set");
      }

      LinkingSearch<T> linkingSearch = new LinkingSearch<>(this);
      search.set(2 * i + 1, linkingSearch);
      DepthFirstSearch<T> last = lastSearch(dfs[i]);
      last.addChildSearch(linkingSearch);
      linkingSearch.setMasterSearch(last);
    }
    if (n == 0) {
      // nothing to choose from: the linking search alone reports the solution of the store
      search.add(new LinkingSearch<>(this));
    }
    this.allVars = getVariables(this);
  }

  /**
   * It constructs a PrioritySearch.
   *
   * @param priority prority variables used to select a sub-vector of vars (row)
   * @param dfs vector of depth first searches to be selected from; they must have SelectChoicePoint
   *     set.
   * @param comparator the variable comparator to choose the proper sub.search.
   * @param tieBreak the variable tie breaking comparator to choose the proper sub.search.
   */
  public PrioritySearch(
      T[] priority,
      ComparatorVariable<T> comparator,
      ComparatorVariable<T> tieBreak,
      DepthFirstSearch<T>[] dfs) {
    this(priority, comparator, dfs);

    this.tieBreak = tieBreak;
  }

  @SuppressWarnings("unchecked")
  private DepthFirstSearch<T> asDfs(Search<? extends Var> s) {
    return (DepthFirstSearch<T>) s;
  }

  DepthFirstSearch<T> lastSearch(DepthFirstSearch<T> dfs) {
    DepthFirstSearch<T> ns = dfs;
    DepthFirstSearch<T> lastNotNullSearch;

    do {
      lastNotNullSearch = ns;
      // find next search
      if (ns.childSearches == null) {
        ns = null;
      } else {
        ns = asDfs(ns.childSearches[0]);
      }
    } while (ns != null);

    return lastNotNullSearch;
  }

  /**
   * The sub-searches of the priority search besides its child searches, whose time-outs start with
   * its labeling.
   *
   * @return the depth-first searches run below this one
   */
  @Override
  List<DepthFirstSearch<?>> subSearches() {
    List<DepthFirstSearch<?>> sub = super.subSearches();
    if (search != null) {
      sub.addAll(search);
    }
    return sub;
  }

  /**
   * Initializes the search before labeling: sets store, solution listener variables, and handles
   * level raising.
   *
   * @param store the constraint store
   * @return true if level was raised, false otherwise
   */
  private boolean initializeSearch(Store store) {
    this.store = store;
    branchesCut = false;
    if (solutionListener.getVariables() == null) {
      // set once: setting them again drops the solutions recorded by an earlier labeling, as of
      // the runs of a restart search, and the next record overflows
      ((SimpleSolutionListener<T>) solutionListener).setVariables(allVars);
    }

    for (DepthFirstSearch<T> dfs : search) {
      dfs.setStore(store);
    }
    startPendingTimeOuts(store);

    boolean raisedLevel = false;
    if (store.raiseLevelBeforeConsistency) {
      store.raiseLevelBeforeConsistency = false;
      store.setLevel(store.level + 1);
      raisedLevel = true;
    }

    depth = store.level;
    return raisedLevel;
  }

  /**
   * Executes consistency check and sub-search selection, handling solution limit exceptions.
   *
   * @param collectStatistics whether to collect statistics after solution limit exception
   * @return true if consistency check passed, false otherwise
   */
  private boolean executeSubSearch(boolean collectStatistics) {
    if (initializeListener != null) {
      initializeListener.executedAtInitialize(store);
    }

    final boolean result = store.consistency();
    store.setLevel(store.level + 1);
    depth = store.level;
    final int searchLevel = store.level;

    visited.clear();
    int subSearch = getSubSearch();
    visited.set(subSearch);

    if (result) {
      try {
        search.get(2 * subSearch).labeling();
        branchesCut |= search.get(2 * subSearch).branchesCut;
      } catch (SolutionsLimitReached e) {
        if (e.owner != this) {
          exitOnException();
          throw e;
        }
        removeLevelsAbove(searchLevel);
        if (collectStatistics) {
          getStatistics();
        }
        if (printInfo) {
          log.info("Solution limit {} reached", solutionsLimit);
        }
      } catch (RuntimeException e) {
        exitOnException();
        throw e;
      }

      visited.set(subSearch, false);
    }

    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    depth--;

    return result;
  }

  /**
   * Executes consistency check and sub-search selection, returning the sub-search result.
   *
   * @param collectStatistics whether to collect statistics after solution limit exception
   * @return the result from sub-search labeling, or false if consistency check failed
   */
  private boolean executeSubSearchWithResult(boolean collectStatistics) {
    if (initializeListener != null) {
      initializeListener.executedAtInitialize(store);
    }

    boolean result = store.consistency();
    store.setLevel(store.level + 1);
    depth = store.level;
    final int searchLevel = store.level;

    visited.clear();
    int subSearch = getSubSearch();
    visited.set(subSearch);

    if (result) {
      try {
        result = search.get(2 * subSearch).labeling();
        branchesCut |= search.get(2 * subSearch).branchesCut;
      } catch (SolutionsLimitReached e) {
        if (e.owner != this) {
          exitOnException();
          throw e;
        }
        removeLevelsAbove(searchLevel);
        if (collectStatistics) {
          getStatistics();
        }
        if (printInfo) {
          log.info("Solution limit {} reached", solutionsLimit);
        }
      } catch (RuntimeException e) {
        exitOnException();
        throw e;
      }

      visited.set(subSearch, false);
    }

    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    depth--;

    return result;
  }

  /**
   * Runs the exit listener when an exception that this search does not handle, such as the solution
   * limit of an enclosing priority search, stops it, as a depth first search does: it gives back
   * what the initialize listener set. The catcher removes the levels.
   */
  private void exitOnException() {
    depth--;
    notifyExitListener(noSolutions);
  }

  /**
   * Removes the levels that the searches below left when the solution limit stopped them where they
   * found the last solution.
   *
   * @param level the level of this search, which stays
   */
  private void removeLevelsAbove(int level) {
    while (store.level > level) {
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
    }
  }

  /**
   * Finalizes search execution: collects statistics, checks timeout, and prints results.
   *
   * @param raisedLevel whether level was raised during initialization
   * @param exitSolutionCount the solution count to pass to exit listener
   * @param solutionsBefore the solutions found before this labeling, by earlier ones (restarts)
   * @return true if this labeling found solutions, false otherwise
   */
  private boolean finalizeSearch(boolean raisedLevel, int exitSolutionCount, int solutionsBefore) {
    getStatistics();
    notifyExitListener(exitSolutionCount);
    aggregateTimeoutFromSubSearches();
    logTimeoutIfOccurred();
    if (noSolutions > solutionsBefore) {
      return finalizeWithSolutionsFound(raisedLevel);
    }
    return finalizeWithNoSolutions(raisedLevel);
  }

  private void notifyExitListener(int exitSolutionCount) {
    if (exitListener != null) {
      exitListener.executedAtExit(store, exitSolutionCount);
    }
  }

  private void aggregateTimeoutFromSubSearches() {
    for (int i = 0; i < n; i++) {
      timeOutOccured |= search.get(2 * i).timeOutOccured;
    }
  }

  private void logTimeoutIfOccurred() {
    if (timeOutOccured && printInfo) {
      log.info("Time-out {}s", tOut);
    }
  }

  private boolean finalizeWithSolutionsFound(boolean raisedLevel) {
    if (assignSolution) {
      assignSolution();
    }
    logSolutionCostIfNeeded();
    if (printInfo) {
      log.info("{}", statistics());
    }
    // as in DepthFirstSearch, the solution stays assigned in the level raised for the search
    if (!assignSolution) {
      restoreStoreLevelIfRaised(raisedLevel);
    }
    return true;
  }

  private void logSolutionCostIfNeeded() {
    if (printInfo && costVariable != null) {
      CostVariableHandler costHandler =
          SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
      if (costHandler != null) {
        double costValue = costHandler.getCostValue(costVariable);
        log.info(SOLUTION_COST_IS, costValue);
      } else if (costVariable instanceof IntVar) {
        log.info(SOLUTION_COST_IS, search.getFirst().costValue);
      }
    }
  }

  private void restoreStoreLevelIfRaised(boolean raisedLevel) {
    if (raisedLevel) {
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
    }
  }

  private boolean finalizeWithNoSolutions(boolean raisedLevel) {
    if (printInfo) {
      log.info("No solution found.");
      log.info("{}", statistics());
    }
    restoreStoreLevelIfRaised(raisedLevel);
    return false;
  }

  /**
   * Starts the labeling process using this search's sub-searches; the select is kept but not used.
   *
   * @param store the constraint store.
   * @param select not used: the sub-searches have their own.
   * @return {@code true} if at least one solution was found, {@code false} otherwise.
   */
  public boolean labeling(Store store, SelectChoicePoint<T> select) {

    heuristic = select;
    return labeling(store);
  }

  /**
   * Starts the labeling process using this search's configured sub-searches.
   *
   * @param store the constraint store.
   * @return {@code true} if at least one solution was found, {@code false} otherwise.
   */
  public boolean labeling(Store store) {

    final boolean raisedLevel = initializeSearch(store);

    if (costVariable == null) {
      optimize = false;
    }

    int solutionsBefore = noSolutions;
    executeSubSearch(false);

    return finalizeSearch(raisedLevel, noSolutions, solutionsBefore);
  }

  /**
   * Starts the labeling process with optimization of the given cost variable.
   *
   * @param store the constraint store.
   * @param select the choice point selector (ignored, sub-searches have their own selectors).
   * @param costVar the cost variable to optimize.
   * @return true if at least one solution was found, false otherwise.
   */
  public boolean labeling(Store store, SelectChoicePoint<T> select, Var costVar) {

    return labeling(store, costVar);
  }

  /**
   * Starts the labeling process with optimization of the given cost variable.
   *
   * @param store the constraint store.
   * @param costVar the cost variable to optimize.
   * @return true if at least one solution was found, false otherwise.
   */
  public boolean labeling(Store store, Var costVar) {

    final boolean raisedLevel = initializeSearch(store);

    if (solutionsLimit == -1) {
      solutionsLimit = Integer.MAX_VALUE;
    }

    for (DepthFirstSearch<T> dfs : search) {
      DepthFirstSearch<T> ns = dfs;
      do {
        ns.setCostVar(costVar);
        ns.respectSolutionListenerAdvice = true;
        // find next search
        ns = ns.childSearches == null ? null : asDfs(ns.childSearches[0]);
      } while (ns != null);
    }

    depth = store.level;
    costVariable = costVar;
    for (int i = 0; i < n; i++) {
      search.get(2 * i).costVariable = costVar;
    }
    optimize = true;
    cost = null;

    int solutionsBefore = noSolutions;
    executeSubSearch(true);

    return finalizeSearch(raisedLevel, noSolutions, solutionsBefore);
  }

  /** {@inheritDoc} */
  public boolean labeling() {

    // a master search sets the store of a child search with no variables
    final boolean raisedLevel =
        initializeSearch(allVars.isEmpty() ? store : allVars.getFirst().getStore());
    configureCostVariableForLabeling();
    depth = store.level;
    cost = null;

    int solutionsBefore = noSolutions;
    boolean result = executeSubSearchWithResult(true);
    return labelingPostExecution(raisedLevel, result, solutionsBefore);
  }

  private void configureCostVariableForLabeling() {
    if (costVariable != null) {
      for (DepthFirstSearch<T> dfs : search) {
        dfs.setCostVar(costVariable);
        dfs.respectSolutionListenerAdvice = true;
        dfs.costVariable = costVariable;
      }
      optimize = true;
      cost = null;
      if (solutionsLimit == -1) {
        solutionsLimit = Integer.MAX_VALUE;
      }
    }
    if (costVariable == null) {
      optimize = false;
    }
  }

  private boolean labelingPostExecution(boolean raisedLevel, boolean result, int solutionsBefore) {
    getStatistics();
    notifyExitListener(solutionListener.solutionsNo());
    aggregateTimeoutFromSubSearches();
    logTimeoutIfOccurred();
    // only the solutions of this labeling: as a child search, the earlier ones belong to other
    // nodes of the master search, and assigning the last of them can fail
    if (noSolutions > solutionsBefore) {
      return labelingWithSolutionsFound(raisedLevel, result);
    }
    if (noSolutions > 0) {
      ((SimpleSolutionListener<?>) solutionListener).setSolutionsNo(noSolutions);
    }
    return labelingWithNoSolutions(raisedLevel);
  }

  private boolean labelingWithSolutionsFound(boolean raisedLevel, boolean result) {
    ((SimpleSolutionListener<?>) solutionListener).setSolutionsNo(noSolutions);
    if (assignSolution) {
      assignSolution();
    }
    if (printInfo && costVariable != null && costVariable instanceof IntVar) {
      log.info(SOLUTION_COST_IS, costValue);
    }
    if (printInfo) {
      log.info("{}", statistics());
    }
    if (!assignSolution) {
      restoreStoreLevelIfRaised(raisedLevel);
    }
    return masterSearch == null || result;
  }

  private boolean labelingWithNoSolutions(boolean raisedLevel) {
    if (printInfo) {
      log.info("No solution found.");
      log.info("{}", statistics());
    }
    restoreStoreLevelIfRaised(raisedLevel);
    return false;
  }

  @Override
  public boolean label(int n) {
    throw new RuntimeException("Method label is not defined for PrioritySearch.");
  }

  private int getStatistic(java.util.function.ToIntFunction<Search<?>> getter) {
    // every search of each sub-search, as a chain of searches (seq_search) of any length, once;
    // the linking searches count nothing and the child searches of this search count on their own
    int result = 0;
    for (int i = 0; i < n; i++) {
      result += subSearchStatistic(search.get(2 * i), getter);
    }
    return result;
  }

  private static int subSearchStatistic(
      Search<?> s, java.util.function.ToIntFunction<Search<?>> getter) {
    if (s instanceof PrioritySearch<?>.LinkingSearch<?>) {
      return 0;
    }
    int result = getter.applyAsInt(s);
    if (s instanceof DepthFirstSearch<?> dfs && dfs.childSearches != null) {
      for (Search<?> child : dfs.childSearches) {
        result += subSearchStatistic(child, getter);
      }
    }
    return result;
  }

  @Override
  public int getNodes() {
    return nodes = getStatistic(Search::getNodes);
  }

  @Override
  public int getDecisions() {
    return decisions = getStatistic(Search::getDecisions);
  }

  @Override
  public int getWrongDecisions() {
    return wrongDecisions = getStatistic(Search::getWrongDecisions);
  }

  @Override
  public int getBacktracks() {
    return numberBacktracks = getStatistic(Search::getBacktracks);
  }

  @Override
  public int getMaximumDepth() {
    return maxDepthExcludePaths = getStatistic(Search::getMaximumDepth);
  }

  /** Collects and aggregates search statistics from all sub-searches. */
  public void getStatistics() {

    nodes = getNodes();
    decisions = getDecisions();
    wrongDecisions = getWrongDecisions();
    numberBacktracks = getBacktracks();
    maxDepthExcludePaths = getMaximumDepth();
  }

  String statistics() {

    return "No solutions : "
        + noSolutions
        + "\n"
        + "Nodes : "
        + nodes
        + "\n"
        + "Decisions : "
        + decisions
        + "\n"
        + "Wrong Decisions : "
        + wrongDecisions
        + "\n"
        + "Backtracks : "
        + numberBacktracks
        + "\n"
        + "Max Depth : "
        + maxDepthExcludePaths
        + "\n";
  }

  /**
   * Sets the bound a float cost must meet after each solution on the searches that find the
   * solutions: the sub-searches, which hand it to the searches of their chains, and the child
   * searches. The priority search itself never bounds the cost, so a bound kept here only was
   * ignored, and a float objective under a priority search moved by one float per solution.
   *
   * @param bound the bound from the best cost, or null for the next float below it
   */
  @Override
  public void setFloatCostBound(DoubleUnaryOperator bound) {
    super.setFloatCostBound(bound);
    if (search == null) {
      return;
    }
    for (int i = 0; i < n; i++) {
      search.get(2 * i).setFloatCostBound(bound);
    }
    if (childSearches != null) {
      for (Search<? extends Var> child : childSearches) {
        if (child instanceof DepthFirstSearch<?> childSearch) {
          childSearch.setFloatCostBound(bound);
        }
      }
    }
  }

  /**
   * Sets the cost variable for optimization.
   *
   * @param cost the cost variable.
   */
  public void setCostVariable(Var cost) {
    costVariable = cost;
  }

  int getSubSearch() {

    int current = 0;
    while (current < n && visited.get(current)) {
      current++;
    }
    if (current == n) {
      return n;
    }

    if (comparator != null) {
      double currentMeasure = comparator.metric(priority[current]);
      double currentTie = tieBreak == null ? 0 : tieBreak.metric(priority[current]);
      for (int i = current + 1; i < n; i++) {
        if (!visited.get(i)) {
          int c = comparator.compare(currentMeasure, priority[i]);
          if (c < 0
              || (c == 0 && tieBreak != null && tieBreak.compare(currentTie, priority[i]) < 0)) {
            current = i;
            currentMeasure = comparator.metric(priority[current]);
            currentTie = tieBreak == null ? 0 : tieBreak.metric(priority[current]);
          }
        }
      }
    }

    return current;
  }

  /**
   * Collects all variables from all sub-searches of the given PrioritySearch.
   *
   * @param ps the PrioritySearch to collect variables from.
   * @return list of all variables across all sub-searches.
   */
  public List<T> getVariables(PrioritySearch<T> ps) {

    List<T> vars = new ArrayList<>();

    for (int i = 0; i < ps.search.size() / 2; i++) {
      // a sub-search is a chain of searches (seq_search) ending in the linking search
      for (DepthFirstSearch<T> s = ps.search.get(2 * i);
          s != null && !(s instanceof LinkingSearch);
          s = s.childSearches == null ? null : asDfs(s.childSearches[0])) {
        if (s instanceof PrioritySearch<T> nested) {
          vars.addAll(getVariables(nested));
        } else if (s.heuristic != null) {
          Map<T, Integer> position = s.heuristic.getVariablesMapping();
          vars.addAll(position.keySet());
        }
      }
    }

    return vars;
  }

  /**
   * Adds a restart calculator as a consistency listener to all sub-searches.
   *
   * @param s the search to add the restart calculator to.
   * @param calc the restart calculator to add.
   */
  public void addRestartCalculator(DepthFirstSearch<T> s, Calculator calc) {
    addRestartCalculator(s, calc, Collections.newSetFromMap(new IdentityHashMap<>()));
  }

  @SuppressWarnings("unchecked")
  private void addRestartCalculator(
      DepthFirstSearch<T> s, Calculator calc, Set<DepthFirstSearch<?>> seen) {

    List<DepthFirstSearch<T>> searchList;
    if (s instanceof PrioritySearch<T> prioritySearch) {
      searchList = prioritySearch.getSearchSeq();
    } else {
      searchList = List.of(s);
    }

    for (DepthFirstSearch<T> dfs : searchList) {
      if (!seen.add(dfs)) {
        continue;
      }
      if (dfs instanceof PrioritySearch<T> prioritySearch) {
        for (int i = 0; i < prioritySearch.search.size() / 2; i++) {
          addRestartCalculator(prioritySearch.search.get(2 * i), calc, seen);
        }
      } else {
        dfs.setConsistencyListener(calc.on(dfs.getConsistencyListener()));
        // the later searches of a chain (seq_search) fail as well, and the linking search at its
        // end is reached here once
        if (dfs.childSearches != null) {
          for (Search<? extends Var> child : dfs.childSearches) {
            if (child instanceof DepthFirstSearch<?> childSearch) {
              addRestartCalculator((DepthFirstSearch<T>) childSearch, calc, seen);
            }
          }
        }
      }
    }
  }

  /**
   * Sets the maximum number of solutions to find.
   *
   * @param no the solution limit.
   */
  public void setSolutionLimit(int no) {
    solutionsLimit = no;
  }

  /**
   * Returns the list of sub-searches used by this priority search.
   *
   * @return the list of depth first searches.
   */
  public List<DepthFirstSearch<T>> getSearchSeq() {
    return search;
  }

  /** {@inheritDoc} */
  @Override
  public String toString() {
    StringBuilder b = new StringBuilder();

    b.append("PrioritySearch(").append(Arrays.asList(priority));

    // input order has no comparator
    if (comparator == null) {
      b.append(", null");
    } else {
      b.append(", ").append(comparator.getClass().getName());
    }

    if (tieBreak == null) {
      b.append(", null");
    } else {
      b.append(", ").append(tieBreak.getClass().getName());
    }

    b.append(", [");
    for (int i = 0; i < search.size() / 2; i++) {
      b.append(search.get(2 * i)).append(", ");
    }
    b.append("])");

    return b.toString();
  }

  /**
   * Returns the number of solutions found during the search.
   *
   * @return the number of solutions found.
   */
  public int noSolutions() {
    return noSolutions;
  }

  static final class SolutionsLimitReached extends RuntimeException {

    // the priority search whose solution limit was reached; a priority search nested in it passes
    // the exception on, so that the search stops where the limit belongs
    final transient PrioritySearch<?> owner;

    SolutionsLimitReached(PrioritySearch<?> owner) {
      this.owner = owner;
    }
  }

  class LinkingSearch<T extends Var> extends DepthFirstSearch<T> {

    final DepthFirstSearch<T> master;

    /** Last child search run in the child loop (used when no early return). */
    DepthFirstSearch<T> lastChildSearchRun;

    /** Solutions the last child search run had found before this run. */
    int lastChildSolutionsBefore;

    LinkingSearch(DepthFirstSearch<T> m) {
      master = m;
    }

    @SuppressWarnings("unchecked")
    private void updateIntVarCost(int newCost, int costValueForSearch) {
      if (newCost < costValue) {
        costValue = newCost;
        master.costValue = newCost;

        for (int i = 0; i < n; i++) {
          DepthFirstSearch<T> ls = (DepthFirstSearch<T>) lastSearch(search.get(2 * i));
          ls.costValue = costValueForSearch;
          ls.cost = new XltC((IntVar) search.get(2 * i).costVariable, newCost);
        }
      }
    }

    @SuppressWarnings("unchecked")
    private void updateIntVarCost(int newCost) {
      updateIntVarCost(newCost, newCost);
    }

    @SuppressWarnings("unchecked")
    private void updateFloatCost(double newCost, CostVariableHandler costHandler) {
      if (costHandler.isBetterCost(costValueFloat, newCost, true)) {
        costValueFloat = newCost;
        master.costValueFloat = newCost;

        for (int i = 0; i < n; i++) {
          DepthFirstSearch<T> ls = (DepthFirstSearch<T>) lastSearch(search.get(2 * i));
          ls.costValueFloat = newCost;
          ls.cost = costHandler.createCostConstraint(search.get(2 * i).costVariable, newCost);
        }
      }
    }

    @SuppressWarnings("unchecked")
    void constraineCost() {
      if (costVariable instanceof IntVar v) {
        // the cost of the solution, as a depth first search takes it when the search variables
        // leave the cost open: the maximum let the next solutions be worse than this one can be
        updateIntVarCost(v.dom().min());
      } else {
        CostVariableHandler costHandler =
            SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
        if (costHandler != null) {
          double newCost = costHandler.getCostValue(costVariable);
          updateFloatCost(newCost, costHandler);
        }
      }
    }

    @SuppressWarnings("unchecked")
    void constraineCostFromChild(DepthFirstSearch<T> child) {
      if (costVariable instanceof IntVar) {
        int newCost = child.costValue;
        updateIntVarCost(newCost);
      } else {
        CostVariableHandler costHandler =
            SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
        if (costHandler != null) {
          double newCost = child.costValueFloat;
          updateFloatCost(newCost, costHandler);
        }
      }
    }

    @SuppressWarnings("unchecked")
    public boolean labeling() {
      branchesCut = false;
      timeOutOccured = false;
      int index = getSubSearch();
      if (index < n) {
        return runSubSearchLabeling(index);
      }
      return labelingAtPriorityLevel(index);
    }

    private boolean runSubSearchLabeling(int index) {
      visited.set(index);
      boolean result = search.get(2 * index).labeling();
      branchesCut |= search.get(2 * index).branchesCut;
      timeOutOccured |= search.get(2 * index).timeOutOccured;
      visited.set(index, false);
      return result;
    }

    @SuppressWarnings("unchecked")
    private boolean labelingAtPriorityLevel(int index) {
      if (costVariable != null) {
        return labelingWithCost(index);
      }
      if (master.childSearches != null) {
        return labelingNoCostWithChildSearches(index);
      }
      return labelingNoCostNoChildSearches(index);
    }

    @SuppressWarnings("unchecked")
    private boolean labelingWithCost(int index) {
      if (master.childSearches != null) {
        Optional<Boolean> earlyReturn = runChildSearchesWithCost(index);
        if (earlyReturn.isPresent()) {
          return earlyReturn.get();
        }
        int found =
            lastChildSearchRun.getSolutionListener().solutionsNo() - lastChildSolutionsBefore;
        if (found == 0) {
          // the child searches failed: no solution to report
          visited.set(index, false);
          return false;
        }
        noSolutions += found;
        constraineCostFromChild(lastChildSearchRun);
      } else {
        constraineCost();
        noSolutions++;
      }
      return finishLabelingAfterSolution(index);
    }

    @SuppressWarnings("unchecked")
    private Optional<Boolean> runChildSearchesWithCost(int index) {
      lastChildSearchRun = null;
      for (Search<? extends Var> childObj : master.childSearches) {
        DepthFirstSearch<T> child = (DepthFirstSearch<T>) asDfs(childObj);
        lastChildSearchRun = child;
        child.setStore(store);
        // a child that records its solutions matches them with those of the priority search
        child
            .getSolutionListener()
            .setParentSolutionListener(
                child.getSolutionListener().isRecordingSolutions()
                    ? master.solutionListener
                    : solutionListener);
        child.setCostVar(costVariable);
        int currentChildSolutionNo = child.getSolutionListener().solutionsNo();
        lastChildSolutionsBefore = currentChildSolutionNo;
        boolean result = child.labeling();
        branchesCut |= child.branchesCut;
        // a child cut short by its time-out stops the search that runs this one, as a child of a
        // depth first search does, so the priority search does not report a complete search
        timeOutOccured |= child.timeOutOccured;
        // a child that links to an enclosing priority search reports the solutions there, not
        // in its own listener, but its cost is still the bound for the searches of this one
        constraineCostFromChild(child);
        // the next child is an alternative for the subtree below this node, which a depth first
        // search does not try after a time-out either
        if (result || child.timeOutOccured) {
          break;
        }
        if (child.getSolutionListener().solutionsNo() > currentChildSolutionNo) {
          // the count of this child covers only its own solutions, not those of an alternative
          // child at other nodes
          noSolutions += child.getSolutionListener().solutionsNo() - currentChildSolutionNo;
          // the solution is recorded before the limit stops the search, which assigns it
          master.solutionListener.executeAfterSolution(this, null);
          if (noSolutions >= solutionsLimit) {
            throw new SolutionsLimitReached(PrioritySearch.this);
          }
          visited.set(index, false);
          return Optional.of(Boolean.FALSE);
        }
      }
      return Optional.empty();
    }

    @SuppressWarnings("unchecked")
    private Optional<Boolean> runChildSearchesNoCost(int index) {
      lastChildSearchRun = null;
      for (Search<? extends Var> childObj : master.childSearches) {
        DepthFirstSearch<T> child = (DepthFirstSearch<T>) asDfs(childObj);
        lastChildSearchRun = child;
        child.setStore(store);
        // a child that records its solutions matches them with those of the priority search
        child
            .getSolutionListener()
            .setParentSolutionListener(
                child.getSolutionListener().isRecordingSolutions()
                    ? master.solutionListener
                    : solutionListener);
        int currentChildSolutionNo = child.getSolutionListener().solutionsNo();
        lastChildSolutionsBefore = currentChildSolutionNo;
        boolean result = child.labeling();
        branchesCut |= child.branchesCut;
        // a child cut short by its time-out stops the search that runs this one, as a child of a
        // depth first search does, so the priority search does not report a complete search
        timeOutOccured |= child.timeOutOccured;
        // the next child is an alternative for the subtree below this node, which a depth first
        // search does not try after a time-out either
        if (result || child.timeOutOccured) {
          break;
        }
        if (child.getSolutionListener().solutionsNo() > currentChildSolutionNo) {
          // the count of this child covers only its own solutions, not those of an alternative
          // child at other nodes
          noSolutions += child.getSolutionListener().solutionsNo() - currentChildSolutionNo;
          // the solution is recorded before the limit stops the search, which assigns it
          master.solutionListener.executeAfterSolution(this, null);
          if (noSolutions >= solutionsLimit) {
            throw new SolutionsLimitReached(PrioritySearch.this);
          }
          visited.set(index, false);
          return Optional.of(Boolean.FALSE);
        }
      }
      return Optional.empty();
    }

    private boolean finishLabelingAfterSolution(int index) {
      // the solution is recorded before the limit stops the search, which assigns it
      master.solutionListener.executeAfterSolution(this, null);
      if (noSolutions >= solutionsLimit) {
        throw new SolutionsLimitReached(PrioritySearch.this);
      }
      visited.set(index, false);
      return false;
    }

    @SuppressWarnings("unchecked")
    private boolean labelingNoCostWithChildSearches(int index) {
      Optional<Boolean> earlyReturn = runChildSearchesNoCost(index);
      if (earlyReturn.isPresent()) {
        return earlyReturn.get();
      }
      int found = lastChildSearchRun.getSolutionListener().solutionsNo() - lastChildSolutionsBefore;
      if (found == 0) {
        // the child searches failed: no solution to report
        visited.set(index, false);
        return false;
      }
      noSolutions += found;
      // the solution is recorded before the limit stops the search, which assigns it
      master.solutionListener.executeAfterSolution(this, null);
      if (noSolutions >= solutionsLimit) {
        throw new SolutionsLimitReached(PrioritySearch.this);
      }
      visited.set(index, false);
      return false;
    }

    private boolean labelingNoCostNoChildSearches(int index) {
      noSolutions++;
      master.solutionListener.executeAfterSolution(this, null);
      if (noSolutions >= solutionsLimit) {
        throw new SolutionsLimitReached(PrioritySearch.this);
      }
      visited.set(index, false);
      return false;
    }
  }
}
