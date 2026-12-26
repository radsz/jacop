/*
 * DepthFirstSearch.java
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

import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.lang.reflect.Array;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.DoubleUnaryOperator;
import java.util.function.IntSupplier;
import lombok.Getter;
import lombok.Setter;
import lombok.extern.slf4j.Slf4j;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.Not;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.XltC;
import org.jacop.core.Domain;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.RucopTrace;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.search.free.FreeSearch;

/**
 * Implements Depth First Search with number of possible plugins (listeners) to be attached to
 * modify the search.
 *
 * @param <T> type of variables used in this search.
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
@Slf4j
public class DepthFirstSearch<T extends Var> implements Search<T> {

  static final boolean DEBUG_ALL = true;
  static final AtomicInteger no = new AtomicInteger(0);

  /** It specifies if for setVar based search the left branch should impose EinA constraint. */
  public final boolean einAinleftTree = true;

  /**
   * If it is set to true then the optimizing search will quit the search if this action is
   * indicated by the solution listener.
   */
  public boolean respectSolutionListenerAdvice;

  /** It represents the cost value of currently best solution for IntVar cost. */
  @Getter public int costValue = Integer.MAX_VALUE;

  /** It represents the cost value of currently best solution for FloatVar cost. */
  @Getter public double costValueFloat = Double.MAX_VALUE;

  /**
   * The bound on a float cost after a solution of the given cost: the next solution must cost at
   * most this much. Null (the default) asks only for the next float below, which on a float
   * objective lets each solution improve by a few ulps (see {@link #setFloatCostBound}).
   */
  private DoubleUnaryOperator floatCostBound;

  /** It represents the cost variable. */
  @Getter public Var costVariable;

  // the cost of the best solution found outside this search, read at each node
  private IntSupplier sharedBound;

  // run at each node, after propagation, whose subtree is all that is left of the search
  private Runnable lastSubtreeListener;

  // the nodes on the path to the current one whose right branch is still to come
  private int openRightBranches;

  private static final String SOLUTION_COST_IS = "Solution cost is {}";
  private static final String TIMEOUT_S = "Time-out {}s";
  private static final String NO_SOLUTION_FOUND = "No solution found.";
  private static final String DFS_STATS_FORMAT =
      "Depth First Search {}\n\nNodes : {}\nDecisions : {}\nWrong Decisions : {}\nBacktracks : {}\nMax Depth : {}";
  private static final String COST_LABEL = "Cost ";

  /** It is invoked when returning from left or right child. */
  @Getter @Setter public ExitChildListener<T> exitChildListener;

  /** It is invoked when consistency function has been executed. */
  @Getter @Setter public ConsistencyListener consistencyListener;

  /** It is told of each decision before it is taken, and can skip a right branch. */
  @Getter @Setter private DecisionListener<T> decisionListener;

  /** It is executed when a solution is found. */
  @Getter @Setter public SolutionListener<T> solutionListener = new SimpleSolutionListener<>();

  /** It is executed when search is started, before entering the search. */
  @Getter @Setter public InitializeListener initializeListener;

  /** It stores searches which will be executed when this one has assign all its variables. */
  public Search<? extends Var>[] childSearches;

  /**
   * If this search is a sub-search then this pointer will point out to the master search (i.e. the
   * search which have invoked this search).
   */
  @Setter public Search<? extends Var> masterSearch;

  /** It represents store within which a search is performed. */
  @Setter public Store store;

  /** It specifies that the last labeling stopped at the time-out or another exit limit. */
  public boolean timeOutOccured;

  /**
   * It specifies that a child search stopped at its time-out (or other exit limit), so this search
   * stops as well instead of exploring further and reporting an incomplete search as complete.
   */
  private boolean childSearchTimedOut;

  /**
   * The index of the child search that found the last solution of this search, or -1: of
   * alternative child searches, the one whose solution {@link #assignSolution(int)} assigns.
   */
  private int lastSolutionChild = -1;

  /**
   * It specifies that the last labeling left out a right branch that an exit child listener such as
   * {@link Lds} or {@link CreditCalculator} refused, here or in a child search.
   */
  boolean branchesCut;

  /** It specifies the id of the search. */
  public String searchId;

  /** It remembers what child search has been already examined. */
  public int currentChildSearch = -1;

  /**
   * It decides if the found solution is immediately assigned to the store.* If the solution is not
   * assigned immediately after the search is concluded but later then special care may be required.
   * As soon as search exits all propagations (including the first time consistency execution of the
   * constraints) may be forgotten. Even worse some values of the variables for which the constraint
   * was never aware of (not even at impose time) may appear back in the domain. The best remedy for
   * this problem is to call store.consistency() method once and only once after the model is
   * imposed and before the search is executed and never remove the level at which the store resides
   * after store.consistency() method is executed.
   */
  @Setter boolean assignSolution = true;

  /** It specifies after how many backtracks the search exits. */
  long backtracksOut = -1;

  /** It specifies if the backtrack out is on. */
  boolean backtracksOutCheck;

  /** It specifies if search can exit before the search has finished. */
  boolean check;

  /**
   * It represents the constraint which enforces that next solution is better than currently best
   * solution.
   */
  Constraint cost;

  @Setter boolean optimize;

  /** It stores number of nodes with decisions during search. */
  @Getter int decisions;

  /** It specifies after how many decisions the search exits. */
  long decisionsOut = -1;

  /** It specifies if the decisions out is on. */
  boolean decisionsOutCheck;

  /** It represents current depth of store used in search. */
  int depth;

  /** It stores current depth of the search excluding paths in a search tree. */
  int depthExcludePaths;

  /** It represents the choice point selection heuristic. */
  SelectChoicePoint<T> heuristic;

  // the variable of the left branch that the next call of label checks, for last-conflict reasoning
  private Var leftDecision;

  /** It stores the maximum depth reached during search. */
  int maxDepth;

  /** It stores the maximum depth of the search excluding paths. */
  int maxDepthExcludePaths;

  /** It stores number of nodes visited during search. */
  @Getter int nodes;

  /** It specifies after how many nodes the search exits. */
  long nodesOut = -1;

  /** It specifies if the nodes out is on. */
  boolean nodesOutCheck;

  /**
   * It stores number of backtracks during search. A backtrack is a search node for which all
   * children has failed.
   */
  int numberBacktracks;

  /** It decides if information about search is printed. */
  @Setter boolean printInfo = true;

  /** The object informed about the determination of the timeout. */
  @Getter @Setter TimeOutListener timeOutListener;

  /** It is executed upon search exit. It allows to add learnt constraints. */
  @Getter @Setter ExitListener exitListener;

  /**
   * It specifies the exact time point after which the timeout will occur (in miliseconds), or under
   * the virtual clock ({@link #VIRTUAL_CLOCK}) the calls of consistency of the store after which it
   * occurs.
   */
  long timeOut;

  /**
   * Whether the time-out counts the work of the search instead of the wall clock (system property
   * {@code jacop.virtualClock}, as for {@link FreeSearch#VIRTUAL_CLOCK}): {@link
   * FreeSearch#VIRTUAL_PROPAGATIONS_PER_MS} calls of consistency of the store count as one
   * millisecond, so that a search stops at the same node whatever the load of the machine.
   */
  static final boolean VIRTUAL_CLOCK = FreeSearch.VIRTUAL_CLOCK;

  // under the virtual clock: the time-out was set before the search knew its store, so it counts
  // from the first check
  private boolean timeOutPending;

  /** It specifies if the timeout is on. */
  boolean timeOutCheck;

  /** It specifies the number of seconds after which the search will timeout. */
  long tOut = -1;

  /**
   * It stores number of wrong decisions during search. A wrong decision is a leaf of a search which
   * has failed.
   */
  @Getter int wrongDecisions;

  /** It specifies after how many wrong decisions the search exits. */
  long wrongDecisionsOut = -1;

  /** It specifies if the wrong decisions out is on. */
  boolean wrongDecisionsOutCheck;

  /**
   * Gets the current cost value (IntVar or FloatVar).
   *
   * @return the current cost value
   */
  private double getCurrentCostValue() {
    return costVariable instanceof IntVar ? costValue : costValueFloat;
  }

  /**
   * Gets the cost value from a child search.
   *
   * @param childSearch the child search
   * @return the cost value
   */
  private double getChildCostValue(Search<? extends Var> childSearch) {
    return costVariable instanceof IntVar
        ? childSearch.getCostValue()
        : childSearch.getCostValueFloat();
  }

  /**
   * Updates the cost value and creates a cost constraint.
   *
   * @param newCost the new cost value
   */
  private void updateCostValue(double newCost) {
    if (costVariable instanceof IntVar) {
      costValue = (int) newCost;
    } else {
      costValueFloat = newCost;
    }
    CostVariableHandler costHandler =
        SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
    if (costHandler != null) {
      cost = costHandler.createCostConstraint(costVariable, newCost);
    } else if (costVariable instanceof IntVar v) {
      cost = new XltC(v, costValue);
    }
  }

  /**
   * Updates cost value from a child search result.
   *
   * @param childSearch the child search that found a solution
   */
  private void updateCostFromChildSearch(Search<? extends Var> childSearch) {
    CostVariableHandler costHandler =
        SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
    if (costHandler != null) {
      double childCostValue = getChildCostValue(childSearch);
      double currentBestCost = getCurrentCostValue();
      if (costHandler.isBetterCost(currentBestCost, childCostValue, true)) {
        updateCostValue(childCostValue);
      }
    } else if (costVariable instanceof IntVar v) {
      int childCostValue = childSearch.getCostValue();
      if (childCostValue < costValue) {
        costValue = childCostValue;
        cost = new XltC(v, costValue);
      }
    }
  }

  /**
   * Common setup for labeling methods: handles store level, initializes listeners, runs
   * consistency.
   *
   * @param store the constraint store
   * @param select the choice point selection heuristic
   * @return true if consistency check passed
   */
  private boolean setupLabeling(Store store, SelectChoicePoint<T> select) {
    this.store = store;
    // the flags tell about this labeling: a search reused with a new time-out or node limit after
    // one that stopped would otherwise report the old stop
    timeOutOccured = false;
    childSearchTimedOut = false;
    branchesCut = false;

    if (store.raiseLevelBeforeConsistency) {
      store.raiseLevelBeforeConsistency = false;
      store.setLevel(store.level + 1);
    }

    heuristic = select;
    depth = store.level;

    if (costVariable == null) {
      optimize = false;
    }

    if (initializeListener != null) {
      initializeListener.executedAtInitialize(store);
    }

    boolean result = store.consistency();
    store.setLevel(store.level + 1);
    depth = store.level;

    return result;
  }

  /**
   * Common teardown for labeling methods: removes level, updates depth, calls exit listener.
   *
   * @param store the constraint store
   * @param solutionNoBeforeSearch solution count before search started
   */
  private void teardownLabeling(Store store, int solutionNoBeforeSearch) {
    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    depth--;

    if (exitListener != null) {
      exitListener.executedAtExit(store, solutionListener.solutionsNo() - solutionNoBeforeSearch);
    }
  }

  /** It specifies current child search. */
  public DepthFirstSearch() {
    searchId = "DFS" + no.incrementAndGet();
  }

  /**
   * It sets the id of the store.
   *
   * @param name the id of the store object.
   */
  public void setId(String name) {
    searchId = name;
  }

  /** {@inheritDoc} */
  public String id() {
    return searchId;
  }

  /**
   * Sets the child searches to be executed after this search assigns all its variables.
   *
   * @param child array of child searches to set.
   */
  public void setChildSearch(Search<? extends Var>[] child) {

    if (childSearches != null) {
      for (Search<? extends Var> c : childSearches) {
        c.setMasterSearch(null);
      }
    }
    childSearches = child;

    if (childSearches != null) {
      for (Search<? extends Var> c : childSearches) {
        c.setMasterSearch(this);
      }
    }
  }

  /**
   * Adds a child search to be executed after this search assigns all its variables.
   *
   * @param child the child search to add.
   */
  @SuppressWarnings("unchecked")
  public void addChildSearch(Search<? extends Var> child) {

    if (childSearches == null) {
      // Always use Search.class (the interface) as the component type since all children implement
      // Search
      // This ensures compatibility when different Search implementations are added
      childSearches = (Search<? extends Var>[]) Array.newInstance(Search.class, 1);
      childSearches[0] = child;
    } else {

      Search<? extends Var>[] old = childSearches;
      // Always use Search.class (the interface) as the component type
      childSearches =
          (Search<? extends Var>[]) Array.newInstance(Search.class, childSearches.length + 1);
      System.arraycopy(old, 0, childSearches, 0, old.length);
      childSearches[old.length] = child;
    }

    child.setMasterSearch(this);
  }

  public void setSelectChoicePoint(SelectChoicePoint<T> select) {
    heuristic = select;
  }

  /** It returns number of backtracks performed by the search. */
  public int getBacktracks() {
    return numberBacktracks;
  }

  /** It returns the maximum depth reached by a search. */
  public int getMaximumDepth() {
    return maxDepthExcludePaths;
  }

  /**
   * Returns the most recent solution found by this search.
   *
   * @return array of domains representing the last solution found.
   */
  public Domain[] getSolution() {
    return solutionListener.getSolution(solutionListener.solutionsNo());
  }

  /**
   * Returns the solution with the given number.
   *
   * @param no the solution number.
   * @return array of domains representing the specified solution.
   */
  public Domain[] getSolution(int no) {
    return solutionListener.getSolution(no);
  }

  /**
   * Returns the variables used by this search.
   *
   * @return array of variables used in this search.
   */
  public T[] getVariables() {

    T[] vars = solutionListener.getVariables();

    if (vars != null) {
      return vars;
    }

    if (ASSERTS_ENABLED) {
      throw new IllegalStateException(String.valueOf("Fix it. Uncomment below."));
    }

    return null;
  }

  /**
   * Checks if timeout has occurred.
   *
   * @return true if timeout occurred
   */
  private boolean checkTimeOut() {
    return timeOutCheck && (timeOutOccured || timeOutPassed());
  }

  /**
   * Checks whether the time point of the time-out has passed: on the wall clock, or under the
   * virtual clock in calls of consistency of the store.
   *
   * @return true if the time-out has passed
   */
  private boolean timeOutPassed() {
    if (!VIRTUAL_CLOCK) {
      return System.currentTimeMillis() > timeOut;
    }
    if (timeOutPending) {
      timeOutPending = false;
      timeOut = virtualTimeOut(tOutMillis);
    }
    return store.numberConsistencyCalls > timeOut;
  }

  // the milliseconds of the last time-out set, for a time-out counted from the first check
  private long tOutMillis;

  /**
   * Sets the time point of the time-out the given milliseconds from now: on the wall clock, or
   * under the virtual clock in calls of consistency of the store, from the first check when the
   * search does not know its store yet.
   *
   * @param millis the milliseconds before the search exits
   */
  private void armTimeOut(long millis) {
    check = true;
    timeOutCheck = true;
    if (!VIRTUAL_CLOCK) {
      timeOut = System.currentTimeMillis() + millis;
      return;
    }
    tOutMillis = millis;
    timeOutPending = store == null;
    if (!timeOutPending) {
      timeOut = virtualTimeOut(millis);
    }
  }

  // the calls of consistency of the store at which a virtual time-out of millis from now passes
  private long virtualTimeOut(long millis) {
    return virtualTimeOut(store.numberConsistencyCalls, millis);
  }

  // the calls of consistency at which a virtual time-out of millis from now calls passes
  private static long virtualTimeOut(long now, long millis) {
    long rate = FreeSearch.VIRTUAL_PROPAGATIONS_PER_MS;
    long calls = millis < Long.MAX_VALUE / rate ? millis * rate : Long.MAX_VALUE;
    return calls > Long.MAX_VALUE - now ? Long.MAX_VALUE : now + calls;
  }

  /**
   * Under the virtual clock, starts the time-outs of this search and of the searches below it that
   * were set before they knew their store at the start of this labeling: a child search counted its
   * time-out from its first entry, so that one entered late ran for a whole time-out more, and a
   * chain of k searches k time-outs.
   *
   * @param store the store of the labeling
   */
  void startPendingTimeOuts(Store store) {
    if (!VIRTUAL_CLOCK) {
      return;
    }
    long now = store.numberConsistencyCalls;
    Set<DepthFirstSearch<?>> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    ArrayDeque<DepthFirstSearch<?>> open = new ArrayDeque<>();
    open.push(this);
    while (!open.isEmpty()) {
      DepthFirstSearch<?> s = open.pop();
      if (seen.add(s)) {
        s.startPendingTimeOut(now);
        s.subSearches().forEach(open::push);
      }
    }
  }

  // a time-out that waits for the store starts at now
  private void startPendingTimeOut(long now) {
    if (timeOutPending) {
      timeOutPending = false;
      timeOut = virtualTimeOut(now, tOutMillis);
    }
  }

  /**
   * The depth-first searches run below this one, whose time-outs start with its labeling.
   *
   * @return the child searches that are depth-first searches
   */
  List<DepthFirstSearch<?>> subSearches() {
    List<DepthFirstSearch<?>> sub = new ArrayList<>();
    if (childSearches != null) {
      for (Search<? extends Var> child : childSearches) {
        if (child instanceof DepthFirstSearch<?> d) {
          sub.add(d);
        }
      }
    }
    return sub;
  }

  /**
   * Makes the store stop propagation at the time-out of this search, so that one long propagation
   * cannot overrun it.
   *
   * @return the deadline of the store before this search, to be restored when it ends
   */
  private long enterConsistencyDeadline(Store store) {
    long previous = store.getConsistencyDeadline();
    // the deadline of the store is a time of the wall clock
    if (timeOutCheck && !VIRTUAL_CLOCK && (previous == 0 || timeOut < previous)) {
      store.setConsistencyDeadline(timeOut);
    }
    return previous;
  }

  private void exitConsistencyDeadline(Store store, long previous) {
    if (store.getConsistencyDeadline() == previous) {
      // the deadline belongs to an enclosing search
      return;
    }
    // a propagation cut by the deadline is not a failure, so the search was not complete
    if (store.isConsistencyDeadlinePassed() && !timeOutOccured) {
      markTimeOutOccurred();
    }
    store.setConsistencyDeadline(previous);
  }

  /** Sets up the labeling and runs it, with the store stopping propagation at the time-out. */
  private boolean labelWithinTimeOut(
      Store store, SelectChoicePoint<T> select, int solutionNoBeforeSearch) {
    if (RucopTrace.NODES_OUT > 0) {
      setNodesOut(RucopTrace.NODES_OUT);
    }
    traceAtoms(store);
    startPendingTimeOuts(store);
    long previousDeadline = enterConsistencyDeadline(store);
    try {
      boolean result = setupLabeling(store, select);
      if (result) {
        try {
          result = label(0);
        } catch (RuntimeException e) {
          // as in labeling(): the exit listener gives back what the initialize listener set; the
          // catcher removes the levels
          depth--;
          if (exitListener != null) {
            exitListener.executedAtExit(
                store, solutionListener.solutionsNo() - solutionNoBeforeSearch);
          }
          throw e;
        }
        if (printInfo) {
          log.info("Labeling has finished with return value of {}", result);
        }
      }
      return result;
    } finally {
      exitConsistencyDeadline(store, previousDeadline);
    }
  }

  /** Marks timeout as occurred and notifies listener. */
  private void markTimeOutOccurred() {
    timeOutOccured = true;
    if (timeOutListener != null) {
      timeOutListener.executedAtTimeOut(solutionListener.solutionsNo());
    }
  }

  /**
   * Checks if any exit condition is met (timeout, nodes, decisions, etc.) and handles it.
   *
   * @return true if search should continue, false if it should exit
   */
  private boolean checkExitConditions() {
    if (!check) {
      return true;
    }

    boolean shouldExit = false;

    if (timeOutCheck && timeOutPassed()) {
      shouldExit = true;
    } else if (nodesOutCheck && nodes > nodesOut) {
      shouldExit = true;
    } else if (decisionsOutCheck && decisions > decisionsOut) {
      shouldExit = true;
    } else if (wrongDecisionsOutCheck && wrongDecisions > wrongDecisionsOut) {
      shouldExit = true;
    } else if (backtracksOutCheck && numberBacktracks > backtracksOut) {
      shouldExit = true;
    }

    if (shouldExit) {
      markTimeOutOccurred();
      return false;
    }

    return true;
  }

  /**
   * Applies optimization cost restriction. Returns false if search should exit (no better solutions
   * possible or FailException).
   */
  private boolean applyOptimizationCostRestriction() {
    if (optimize && sharedBound != null && costVariable instanceof IntVar) {
      importSharedBound();
    }
    if (!optimize || cost == null) {
      return true;
    }
    try {
      CostVariableHandler costHandler =
          SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
      if (costHandler != null) {
        return applyOptimizationCostWithHandler(costHandler);
      }
      if (costVariable instanceof IntVar v) {
        return applyOptimizationCostIntVarFallback(v);
      }
    } catch (FailException _) {
      notifyConsistencyListener(false);
      return false;
    }
    return true;
  }

  private boolean applyOptimizationCostWithHandler(CostVariableHandler costHandler) {
    double minCost = costHandler.getMinCostValue(costVariable);
    double currentBestCost = costVariable instanceof IntVar ? costValue : costValueFloat;
    if (floatCostBound != null && !(costVariable instanceof IntVar)) {
      double bound = floatCostBound.applyAsDouble(currentBestCost);
      if (minCost <= bound) {
        costHandler.boundCostDomain(store, costVariable, bound);
        return true;
      }
      notifyConsistencyListener(false);
      return false;
    }
    double previousCost = costHandler.getPreviousCostValue(currentBestCost);
    boolean canImprove =
        costVariable instanceof IntVar ? minCost <= previousCost : minCost < previousCost;
    if (canImprove) {
      costHandler.updateCostDomain(store, costVariable, currentBestCost);
      return true;
    }
    notifyConsistencyListener(false);
    return false;
  }

  private boolean applyOptimizationCostIntVarFallback(IntVar v) {
    if (v.min() <= costValue - 1) {
      v.domain.in(store.level, v, v.min(), costValue - 1);
      return true;
    }
    notifyConsistencyListener(false);
    return false;
  }

  /** Takes the cost of a better solution found elsewhere as the bound on the cost. */
  private void importSharedBound() {
    int shared = Math.min(sharedBound.getAsInt(), costValue);
    // a new labeling clears the cost constraint but keeps costValue: a split search that labels
    // one part of the tree after another takes the bound again
    if (shared < costValue || cost == null && shared != Integer.MAX_VALUE) {
      updateCostValue(shared);
    }
  }

  /**
   * Makes an optimising search look only for solutions better than the best one found outside it,
   * for example by another search of the same model in a parallel portfolio. The supplier is read
   * at each node and gives {@link Integer#MAX_VALUE} as long as there is no such solution. When the
   * search then ends without a better solution, the best solution found outside is optimal. Only an
   * integer cost variable takes the bound.
   *
   * @param bound the cost of the best solution found elsewhere, as a value of the cost variable
   */
  public void setSharedBound(IntSupplier bound) {
    sharedBound = bound;
  }

  /**
   * Sets an action run at each node, after its propagation, whose subtree is all that is left of
   * the search: every node on its path is in its right branch, the last one, so the search has
   * explored everything outside this subtree. Under optimisation each solution not found yet is in
   * the subtree, so the minimum of the cost variable at the node is a bound that no solution better
   * than the best one goes below, and the bounds rise from one such node to the next. The action is
   * not run while an exit child listener may skip right branches, nor once this search or one of
   * its child searches has skipped one.
   *
   * @param action the action, or null for none
   */
  public void setLastSubtreeListener(Runnable action) {
    lastSubtreeListener = action;
  }

  private void notifyConsistencyListener(boolean consistent) {
    if (consistencyListener != null) {
      consistencyListener.executeAfterConsistency(consistent);
    }
  }

  /** Applies the chosen value to the choice variable (left branch). */
  private void applyChoiceVariableValue(T fdv, int val) {
    if (ASSERTS_ENABLED && store.currentConstraint != null) {
      throw new IllegalStateException("Assertion failed");
    }
    DomainOperationHandler domainHandler =
        SearchHandlerRegistry.getInstance().findDomainHandler(fdv);
    if (domainHandler != null) {
      domainHandler.inValue(store, fdv, val, einAinleftTree);
    } else if (fdv instanceof IntVar v) {
      ((IntDomain) fdv.dom()).inValue(store.level, v, val);
    }
    decisions++;
    updateDepthExcludePaths();
  }

  private void updateDepthExcludePaths() {
    depthExcludePaths++;
    if (depthExcludePaths > maxDepthExcludePaths) {
      maxDepthExcludePaths = depthExcludePaths;
    }
  }

  /** Applies the choice constraint (left branch) and updates decisions/depthExcludePaths. */
  private void applyChoiceConstraint(PrimitiveConstraint choice) {
    if (ASSERTS_ENABLED && store.currentConstraint != null) {
      throw new IllegalStateException("Assertion failed");
    }
    store.impose(choice);
    decisions++;
    updateDepthExcludePaths();
  }

  /**
   * Runs child searches when a solution is found (choice == null). Returns the value to return from
   * label (stopMasterSearch or false for optimize).
   */
  private boolean runChildSearchesWhenSolutionFound() {
    boolean childResult = false;
    boolean childFoundSolution = false;
    currentChildSearch = 0;
    for (; currentChildSearch < childSearches.length; currentChildSearch++) {
      setupChildSearch(currentChildSearch);
      int currentChildSolutionNo =
          childSearches[currentChildSearch].getSolutionListener().solutionsNo();
      childResult = childSearches[currentChildSearch].labeling();
      if (childSearches[currentChildSearch] instanceof DepthFirstSearch<?> child
          && child.branchesCut) {
        branchesCut = true;
      }
      // checked before the time-out: a child cut short after finding solutions still needs this
      // search to record its own part of them, or the last solution pairs the child's part with
      // the part of an earlier node
      if (childSearches[currentChildSearch].getSolutionListener().solutionsNo()
          > currentChildSolutionNo) {
        childFoundSolution = true;
        lastSolutionChild = currentChildSearch;
      }
      if (childSearches[currentChildSearch] instanceof DepthFirstSearch<?> child
          && child.timeOutOccured) {
        // the child search was cut short, so the subtree below this node is not exhausted
        childSearchTimedOut = true;
        if (!timeOutOccured) {
          markTimeOutOccurred();
        }
        break;
      }
      if (childResult) {
        break;
      }
      if (updateCostInChildLoopAndBreak()) {
        break;
      }
    }
    if (childResult && costVariable != null) {
      updateCostFromChildSearch(childSearches[currentChildSearch]);
    }
    boolean stopMasterSearch = false;
    if (childResult || childFoundSolution) {
      stopMasterSearch = solutionListener.executeAfterSolution(this, heuristic);
      // a child that searches all its solutions returns false; this search goes on unless its
      // own solution limit is reached
      if (!childResult && !solutionListener.solutionLimitReached()) {
        stopMasterSearch = false;
      }
    }
    store.removeLevel(depth);
    store.setLevel(--depth);
    if (!respectSolutionListenerAdvice && optimize) {
      return false;
    }
    return stopMasterSearch;
  }

  private void setupChildSearch(int index) {
    childSearches[index].getSolutionListener().setParentSolutionListener(solutionListener);
    childSearches[index].setStore(store);
    if (costVariable != null) {
      childSearches[index].setCostVar(costVariable);
    }
    if (floatCostBound != null && childSearches[index] instanceof DepthFirstSearch<?> child) {
      child.setFloatCostBound(floatCostBound);
    }
  }

  /**
   * Sets the bound a float cost must meet after each solution, from the cost of the best solution
   * so far, in place of the next float below it. A bound further below than the precision makes the
   * search look for a much better solution, or prove that none exists below the bound, and so lets
   * a caller search the objective by bisection ({@code Solve} in jacop-flatzinc): a search that
   * ends under such a bound only proves that no solution costs at most the bound.
   *
   * @param bound the bound from the best cost, or null for the next float below it
   */
  public void setFloatCostBound(DoubleUnaryOperator bound) {
    floatCostBound = bound;
  }

  /** Updates cost from child search in the loop. Returns true if the loop should break. */
  private boolean updateCostInChildLoopAndBreak() {
    if (costVariable == null) {
      return false;
    }
    CostVariableHandler costHandler =
        SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
    if (costHandler != null) {
      double childCostValue = getChildCostValue(childSearches[currentChildSearch]);
      double currentBestCost = getCurrentCostValue();
      if (costHandler.isBetterCost(currentBestCost, childCostValue, true)) {
        updateCostValue(childCostValue);
      }
      double minCost = costHandler.getMinCostValue(costVariable);
      if (floatCostBound != null && !(costVariable instanceof IntVar)) {
        double bound = floatCostBound.applyAsDouble(getCurrentCostValue());
        if (bound < minCost) {
          return true;
        }
        costHandler.boundCostDomain(store, costVariable, bound);
        return false;
      }
      // the next cost must be at most the previous value of the child's cost (cost - 1 for an
      // integer, cost - step for a float with a minimization step), which may be below the minimum
      // even though the child's cost is above it
      if (costHandler.getPreviousCostValue(childCostValue) < minCost) {
        return true;
      }
      costHandler.updateCostDomain(store, costVariable, childCostValue);
      return false;
    }
    if (costVariable instanceof IntVar v) {
      int childCostValue = childSearches[currentChildSearch].getCostValue();
      if (childCostValue < costValue) {
        costValue = childCostValue;
        cost = new XltC(v, costValue);
      }
      if (childCostValue <= v.min()) {
        return true;
      }
      v.domain.inMax(store.level, v, childCostValue - 1);
      return false;
    }
    return false;
  }

  /** Records cost from current solution when there are no child searches. */
  private void recordCostFromCurrentSolution() {
    if (costVariable == null) {
      return;
    }
    CostVariableHandler costHandler =
        SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
    if (costHandler != null) {
      double currentCost = costHandler.getCostValue(costVariable);
      if (costVariable instanceof IntVar) {
        costValue = (int) currentCost;
      } else {
        costValueFloat = currentCost;
      }
      cost = costHandler.createCostConstraint(costVariable, currentCost);
    } else if (costVariable instanceof IntVar v) {
      costValue = v.dom().min();
      cost = new XltC(v, costValue);
    }
  }

  /**
   * Handles solution found with no child searches: optionally records cost, runs listener, removes
   * level. Returns the value to return from label.
   */
  private boolean handleSolutionFoundNoChildSearches() {
    recordCostFromCurrentSolution();
    if (!respectSolutionListenerAdvice && optimize) {
      solutionListener.executeAfterSolution(this, heuristic);
      store.removeLevel(depth);
      store.setLevel(--depth);
      return false;
    }
    boolean returnCode = solutionListener.executeAfterSolution(this, heuristic);
    store.removeLevel(depth);
    store.setLevel(--depth);
    return returnCode;
  }

  /** Returns true if search should exit after left child (exitChildListener rejected). */
  private boolean shouldExitAfterLeftChild(
      T fdv, int val, PrimitiveConstraint choice, boolean consistent) {
    if (exitChildListener == null) {
      return false;
    }
    if (choice == null) {
      return !exitChildListener.leftChild(fdv, val, consistent);
    }
    return !exitChildListener.leftChild(choice, consistent);
  }

  /** Starts the right branch of a constraint choice: Not(choice) at the current level. */
  private void startRightBranchChoice(PrimitiveConstraint choice) {
    if (ASSERTS_ENABLED && store.currentConstraint != null) {
      throw new IllegalStateException("Assertion failed");
    }
    store.setLevel(store.level);
    store.impose(new Not(choice));
  }

  /** Starts the right branch of a variable choice: fdv != val at the current level. */
  private void startRightBranchVariable(T fdv, int val) {
    if (ASSERTS_ENABLED && store.currentConstraint != null) {
      throw new IllegalStateException("Assertion failed");
    }
    store.setLevel(store.level);
    DomainOperationHandler domainHandler =
        SearchHandlerRegistry.getInstance().findDomainHandler(fdv);
    if (domainHandler != null) {
      domainHandler.inComplement(store, fdv, val, einAinleftTree);
    } else if (fdv instanceof IntVar v) {
      ((IntDomain) fdv.dom()).inComplement(store.level, v, val);
    }
  }

  /** The right branch of a node, started and waiting for the answer of its subtree. */
  private record RightBranch<V>(PrimitiveConstraint choice, V fdv, int val) {}

  // the right branch the last node started, explored next by the loop of label
  private RightBranch<T> startedRightBranch;

  /**
   * This function is called recursively to assign variables one by one. The left branch of a node
   * is a recursive call; its right branch is the next node of a loop here, so that the values of a
   * variable tried one after the other (all solutions, or the improving solutions of an
   * optimization) do not take a stack frame each.
   */
  public boolean label(int firstVariable) {
    ArrayDeque<RightBranch<T>> open = null;
    boolean consistent;
    while (true) {
      try {
        consistent = labelNode(firstVariable);
      } catch (RuntimeException e) {
        throw closeAfterException(open, e);
      }
      RightBranch<T> started = startedRightBranch;
      if (started == null) {
        break;
      }
      startedRightBranch = null;
      if (open == null) {
        open = new ArrayDeque<>();
      }
      open.push(started);
    }
    while (open != null && !open.isEmpty()) {
      RightBranch<T> branch = open.pop();
      try {
        closeRightBranch(branch, consistent);
      } catch (RuntimeException e) {
        // as from the subtree of the right branches still open
        throw closeAfterException(open, e);
      }
      if (!consistent) {
        numberBacktracks++;
      }
      store.removeLevel(depth);
      store.setLevel(--depth);
      depthExcludePaths--;
    }
    return consistent;
  }

  // closes the open right branches, innermost first, as a stop after a solution does; an exception
  // of a listener there takes the place of e, as it did when each right branch was a call
  private RuntimeException closeAfterException(
      ArrayDeque<RightBranch<T>> open, RuntimeException e) {
    RuntimeException thrown = e;
    if (open != null && exitChildListener != null) {
      for (RightBranch<T> branch : open) {
        try {
          closeRightBranch(branch, true);
        } catch (RuntimeException next) {
          thrown = next;
        }
      }
    }
    return thrown;
  }

  private void closeRightBranch(RightBranch<T> branch, boolean consistent) {
    if (exitChildListener == null) {
      return;
    }
    if (branch.choice() != null) {
      exitChildListener.rightChild(branch.choice(), consistent);
    } else {
      exitChildListener.rightChild(branch.fdv(), branch.val(), consistent);
    }
  }

  // one node of label: false with startedRightBranch set when its right branch is to be explored
  private boolean labelNode(int firstVariable) {

    Var decision = leftDecision;
    leftDecision = null;

    if (childSearchTimedOut || !checkExitConditions()) {
      return false;
    }
    if (!applyOptimizationCostRestriction()) {
      failedDecision(decision);
      return false;
    }

    nodes++;
    boolean consistent = store.consistency();
    if (consistencyListener != null) {
      consistent = consistencyListener.executeAfterConsistency(consistent);
    }
    if (!consistent) {
      wrongDecisions++;
      failedDecision(decision);
      return false;
    }
    // a child search that skipped branches (LDS, credit) may have left better solutions in the
    // subtrees explored before, which the bound of this subtree does not cover
    if (lastSubtreeListener != null
        && openRightBranches == 0
        && exitChildListener == null
        && !branchesCut) {
      lastSubtreeListener.run();
    }

    store.setLevel(++depth);
    maxDepth = Math.max(depth, maxDepth);

    T fdv = heuristic.getChoiceVariable(firstVariable);
    PrimitiveConstraint choice = null;
    int val = 0;

    if (fdv != null) {
      val = heuristic.getChoiceValue();
      if (decisionListener != null) {
        decisionListener.leftDecision(fdv, null, depth);
      }
      applyChoiceVariableValue(fdv, val);
    } else {
      choice = heuristic.getChoiceConstraint(firstVariable);
      if (choice == null) {
        nodes--;
        if (childSearches != null) {
          return runChildSearchesWhenSolutionFound();
        }
        return handleSolutionFoundNoChildSearches();
      }
      if (decisionListener != null) {
        decisionListener.leftDecision(null, choice, depth);
      }
      applyChoiceConstraint(choice);
    }

    if (heuristic instanceof LastConflictSelect) {
      leftDecision = fdv != null ? fdv : singleVariable(choice);
    }
    openRightBranches++;
    try {
      consistent = label(heuristic.getIndex());
    } catch (RuntimeException e) {
      // an exception that stops the search, such as the solution limit of a priority search,
      // closes the node for the exit child listeners as a stop after a solution does, so that
      // their counts (discrepancies, credits) hold for the next labeling
      shouldExitAfterLeftChild(fdv, val, choice, true);
      throw e;
    } finally {
      openRightBranches--;
    }

    if (shouldExitAfterLeftChild(fdv, val, choice, consistent)) {
      store.removeLevel(depth);
      // the right branch the listener refused is left unexplored
      branchesCut |= !consistent && (choice != null || !fdv.dom().singleton());
      store.setLevel(--depth);
      depthExcludePaths--;
      return false;
    }
    if (consistent) {
      store.removeLevel(depth);
      store.setLevel(--depth);
      depthExcludePaths--;
      return true;
    }

    store.removeLevel(depth);
    if (startRightBranch(choice, fdv, val)) {
      startedRightBranch = new RightBranch<>(choice, fdv, val);
      return false;
    }
    store.setLevel(--depth);
    depthExcludePaths--;
    return false;
  }

  /** Tells a last-conflict selection that the left branch of a decision on var failed. */
  private void failedDecision(Var aVar) {
    if (aVar != null && heuristic instanceof LastConflictSelect<?> lc) {
      lc.failedDecision(aVar);
    }
  }

  private static Var singleVariable(PrimitiveConstraint choice) {
    Set<Var> args = choice.arguments();
    return args.size() == 1 ? args.iterator().next() : null;
  }

  // true when the right branch is started, false when there is none or a listener refused it
  private boolean startRightBranch(PrimitiveConstraint choice, T fdv, int val) {
    if (choice != null) {
      if (decisionListener != null && !decisionListener.rightDecision(null, choice, depth)) {
        // the exit child listeners, which allowed the right branch, close the node as after a
        // right branch without a solution
        if (exitChildListener != null) {
          exitChildListener.rightChild(choice, false);
        }
        return false;
      }
      startRightBranchChoice(choice);
      return true;
    }
    if (!fdv.dom().singleton()) {
      if (decisionListener != null && !decisionListener.rightDecision(fdv, null, depth)) {
        if (exitChildListener != null) {
          exitChildListener.rightChild(fdv, val, false);
        }
        return false;
      }
      startRightBranchVariable(fdv, val);
      return true;
    }
    // a decision on a fixed variable has no right branch
    if (exitChildListener != null) {
      exitChildListener.rightChild(fdv, val, false);
    }
    return false;
  }

  /**
   * Returns whether the last labeling explored its whole search space, so that its answer (no
   * solution, or the last solution optimal) holds for the model: it did not stop at a time-out or
   * another exit limit, and no exit child listener, such as {@link Lds} or {@link
   * CreditCalculator}, refused a right branch, here or in a child search. The nodes a consistency
   * listener refuses, as {@link Shaving} does, are taken as pruned soundly; a restart calculator's
   * cut is reported by {@link org.jacop.search.restart.RestartSearch#complete()}. A search stopped
   * by its solution listener after the solutions it asked for is not complete either, but this
   * method does not tell.
   *
   * @return true if no time-out and no exit child listener cut the last labeling.
   */
  public boolean exploredCompletely() {
    return !timeOutOccured && !branchesCut;
  }

  /**
   * Sets the cost variable and enables optimization.
   *
   * @param cost the variable representing the cost to be minimized.
   */
  public void setCostVar(Var cost) {

    costVariable = cost;
    optimize = true;
  }

  // with rucop.atoms an atomic trail records, and so prints, the changes also without learning
  private static void traceAtoms(Store store) {
    if (RucopTrace.ATOMS && store.domainChangeRecorder == null) {
      new AtomicTrail(store);
    }
  }

  /**
   * It is a labeling function called if the search is a sub-search being called from the parent
   * search. It never assigns a solution as it will be immediately retracted by search calling this
   * one.
   */
  public boolean labeling() {

    if (RucopTrace.NODES_OUT > 0) {
      setNodesOut(RucopTrace.NODES_OUT);
    }
    traceAtoms(store);
    boolean raisedLevel = false;
    // a child search that timed out under an earlier labeling of its master, which got a new
    // time-out since, would otherwise return at once at every node
    timeOutOccured = false;
    childSearchTimedOut = false;
    branchesCut = false;

    if (store.raiseLevelBeforeConsistency) {
      store.raiseLevelBeforeConsistency = false;
      store.setLevel(store.level + 1);
      raisedLevel = true;
    }

    depth = store.level;
    cost = null;

    if (costVariable == null) {
      optimize = false;
    }

    if (initializeListener != null) {
      initializeListener.executedAtInitialize(store);
    }

    // Iterative Solution listener sets it to zero so it can find the next batch, so it has to be
    // executed
    // after initialize listener.
    final int solutionNoBeforeSearch = solutionListener.solutionsNo();

    // If constraints employ only one time execution of the part of
    // the consistency technique then the results of that part must be
    // stored in one level above the level search starts from as this
    // can be removed.
    boolean result = store.consistency();
    store.setLevel(store.level + 1);
    depth = store.level;

    if (checkTimeOut()) {
      markTimeOutOccurred();
      // leave the store at the level it had when this search started
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
      depth--;
      if (raisedLevel) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
      // the initialize listener has run (it set the precision of a float search)
      if (exitListener != null) {
        exitListener.executedAtExit(store, solutionListener.solutionsNo());
      }
      return false;
    }

    if (result) {
      try {
        result = label(0);
      } catch (RuntimeException e) {
        // an exception that stops the search, such as the solution limit of a priority search,
        // ends this labeling too: the exit listener gives back what the initialize listener set
        // (the precision of a float search); the catcher removes the levels
        depth--;
        if (exitListener != null) {
          exitListener.executedAtExit(store, solutionListener.solutionsNo());
        }
        throw e;
      }
    }

    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    depth--;

    if (exitListener != null) {
      exitListener.executedAtExit(store, solutionListener.solutionsNo());
    }

    if (solutionListener.solutionsNo() > solutionNoBeforeSearch) {
      return handleLabelingFoundSolution(raisedLevel, result);
    } else {
      return handleLabelingNoSolution(raisedLevel);
    }
  }

  /**
   * Performs labeling using the given store and choice point selection heuristic.
   *
   * @param store the constraint store.
   * @param select the choice point selection heuristic.
   * @return true if a solution was found, false otherwise.
   */
  public boolean labeling(Store store, SelectChoicePoint<T> select) {

    // Iterative Solution listener sets it to zero so it can find the next batch, so it has to be
    // executed
    // after initialize listener.
    final int solutionNoBeforeSearch = solutionListener.solutionsNo();

    labelWithinTimeOut(store, select, solutionNoBeforeSearch);
    teardownLabeling(store, solutionNoBeforeSearch);

    if (timeOutOccured && printInfo) {
      log.info(TIMEOUT_S, tOut);
    }

    if (solutionListener.solutionsNo() > solutionNoBeforeSearch) {

      if (assignSolution) {
        assignSolution();
      }

      if (printInfo) {
        log.info("{}", this);
      }

      return true;
    } else {

      if (printInfo) {

        log.info(NO_SOLUTION_FOUND);

        log.info(
            DFS_STATS_FORMAT,
            searchId,
            nodes,
            decisions,
            wrongDecisions,
            numberBacktracks,
            maxDepthExcludePaths);
      }
      return false;
    }
  }

  /**
   * Performs optimization labeling using the given store, choice point selection, and cost
   * variable.
   *
   * @param store the constraint store.
   * @param select the choice point selection heuristic.
   * @param costVar the variable representing the cost to be minimized.
   * @return true if an optimal solution was found, false otherwise.
   */
  public boolean labeling(Store store, SelectChoicePoint<T> select, Var costVar) {

    costVariable = costVar;
    optimize = true;
    cost = null;

    // Iterative Solution listener sets it to zero so it can find the next batch, so it has to be
    // executed
    // after initialize listener.
    final int solutionNoBeforeSearch = solutionListener.solutionsNo();

    labelWithinTimeOut(store, select, solutionNoBeforeSearch);
    teardownLabeling(store, solutionNoBeforeSearch);

    if (timeOutOccured && printInfo) {
      log.info(TIMEOUT_S, tOut);
    }

    if (solutionListener.solutionsNo() > solutionNoBeforeSearch) {
      if (assignSolution) {
        assignSolution();
      }
      logCostInfoIfPrintInfo();
      if (printInfo) {
        log.info("{}", this);
      }
      return true;
    } else {
      if (printInfo) {
        log.info(NO_SOLUTION_FOUND);
        log.info(
            DFS_STATS_FORMAT,
            searchId,
            nodes,
            decisions,
            wrongDecisions,
            numberBacktracks,
            maxDepthExcludePaths);
      }
      return false;
    }
  }

  private void logSolutionCostIfPrintInfo() {
    if (!printInfo) {
      return;
    }
    if (costVariable != null) {
      CostVariableHandler costHandler =
          SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
      if (costHandler != null) {
        double localCost = costVariable instanceof IntVar ? costValue : costValueFloat;
        log.info(SOLUTION_COST_IS, localCost);
      } else if (costVariable instanceof IntVar) {
        log.info(SOLUTION_COST_IS, costValue);
      }
    }
    log.info("{}", this);
  }

  private boolean handleLabelingFoundSolution(boolean raisedLevel, boolean result) {
    if (printInfo) {
      logSolutionCostIfPrintInfo();
    }

    if (raisedLevel) {
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
    }

    if (checkTimeOut()) {
      markTimeOutOccurred();
      if (printInfo) {
        log.info(TIMEOUT_S, tOut);
      }
      return false;
    }
    if (masterSearch == null) {
      return true;
    }
    return result;
  }

  private boolean handleLabelingNoSolution(boolean raisedLevel) {
    if (printInfo) {
      log.info(NO_SOLUTION_FOUND);
      log.info(
          DFS_STATS_FORMAT,
          searchId,
          nodes,
          decisions,
          wrongDecisions,
          numberBacktracks,
          maxDepthExcludePaths);
    }

    if (raisedLevel) {
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
    }

    if (checkTimeOut()) {
      markTimeOutOccurred();
      if (printInfo) {
        log.info(TIMEOUT_S, tOut);
      }
    }

    return false;
  }

  private void logCostInfoIfPrintInfo() {
    if (!printInfo || costVariable == null) {
      return;
    }
    CostVariableHandler costHandler =
        SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
    if (costHandler != null) {
      DomainOperationHandler domainHandler =
          SearchHandlerRegistry.getInstance().findDomainHandler(costVariable);
      if (domainHandler != null) {
        log.info(SOLUTION_COST_IS, domainHandler.getDomainString(costVariable));
      } else {
        double localCost = costVariable instanceof IntVar ? costValue : costValueFloat;
        log.info(SOLUTION_COST_IS, localCost);
      }
    } else if (costVariable instanceof IntVar) {
      log.info(SOLUTION_COST_IS, costValue);
    }
  }

  // KKU, 2015-12-17: might be used to set cost variable and
  // optimization = true for all sub-searches does not do it
  // automatically since it might not be the intention (we might
  // want to find only a single solution in the sub-search). This is
  // why it is not added to labeling with costVar.
  @SuppressWarnings("unchecked")
  void setOptimizationForChildSearches(DepthFirstSearch<T> s, Var costVar) {

    // set cost and optimization for child searches
    if (s != null) {
      DepthFirstSearch<T>[] childs = (DepthFirstSearch<T>[]) s.childSearches;
      if (childs != null) {
        for (DepthFirstSearch<T> child : childs) {
          child.setCostVar(costVar);
          child.setOptimize(true);
          setOptimizationForChildSearches(child, costVar);
        }
      }
    }
  }

  /**
   * It turns on the backtrack out.
   *
   * @param out defines how many backtracks are performed before the search exits.
   */
  public void setBacktracksOut(long out) {
    backtracksOut = out;
    check = true;
    backtracksOutCheck = true;
  }

  /**
   * It turns on the decisions out.
   *
   * @param out defines how many decisions are made before the search exits.
   */
  public void setDecisionsOut(long out) {
    decisionsOut = out;
    check = true;
    decisionsOutCheck = true;
  }

  /**
   * It turns on the nodes out.
   *
   * @param out defines how many nodes are visited before the search exits.
   */
  public void setNodesOut(long out) {
    nodesOut = out;
    check = true;
    nodesOutCheck = true;
  }

  /**
   * It turns on the timeout.
   *
   * @param out defines how many seconds before the search exits.
   */
  public void setTimeOut(long out) {
    tOut = out;
    armTimeOut(tOut * 1000);
  }

  /**
   * Sets the timeout in milliseconds after which the search will exit. Under the virtual clock
   * ({@link #VIRTUAL_CLOCK}) the milliseconds count calls of consistency of the store.
   *
   * @param out the number of milliseconds before the search exits.
   */
  public void setTimeOutMilliseconds(long out) {
    tOut = out;
    armTimeOut(tOut);
  }

  /**
   * It turns on the wrong decisions out.
   *
   * @param out defines how many wrong decisions are made before the search exits.
   */
  public void setWrongDecisionsOut(long out) {
    wrongDecisionsOut = out;
    check = true;
    wrongDecisionsOutCheck = true;
  }

  @Override
  public String toString() {

    return searchId + ": DFS(" + heuristic + ")";
  }

  /**
   * Returns a detailed string representation of this search including statistics.
   *
   * @return full string representation with nodes, decisions, backtracks, and depth info.
   */
  public String toStringFull() {

    StringBuilder buf = new StringBuilder();

    buf.append("Depth First Search ").append(searchId).append("\n");

    buf.append(heuristic);

    buf.append("\n").append(solutionListener.toString());

    if (costVariable != null) {
      CostVariableHandler costHandler =
          SearchHandlerRegistry.getInstance().findCostHandler(costVariable);
      if (costHandler != null) {
        DomainOperationHandler domainHandler =
            SearchHandlerRegistry.getInstance().findDomainHandler(costVariable);
        if (domainHandler != null) {
          buf.append(COST_LABEL).append(domainHandler.getDomainString(costVariable)).append("\n");
        } else {
          double localCost = costVariable instanceof IntVar ? costValue : costValueFloat;
          buf.append(COST_LABEL).append(localCost).append("\n");
        }
      } else if (costVariable instanceof IntVar) {
        buf.append(COST_LABEL).append(costValue).append("\n");
      }
    }

    buf.append("Nodes : ").append(nodes).append("\n");
    buf.append("Decisions : ").append(decisions).append("\n");
    buf.append("Wrong Decisions : ").append(wrongDecisions).append("\n");
    buf.append("Backtracks : ").append(numberBacktracks).append("\n");
    buf.append("Max Depth : ").append(maxDepthExcludePaths).append("\n");

    return buf.toString();
  }

  /**
   * Assigns the most recent solution to the store.
   *
   * @return true if the solution was successfully assigned, false otherwise.
   */
  public boolean assignSolution() {

    if (solutionListener.solutionsNo() == 0) {
      // no solution to assign: a listener that knows its variables before the first solution
      // holds no domains yet
      return false;
    }
    return assignSolution(solutionListener.solutionsNo() - 1);
  }

  /**
   * Assigns the specified solution to the store.
   *
   * @param no the solution number to assign.
   * @return true if the solution was successfully assigned, false otherwise.
   */
  public boolean assignSolution(int no) {

    boolean result;

    if (solutionListener.isRecordingSolutions()) {
      result = solutionListener.assignSolution(store, no);
    } else {
      result = solutionListener.assignSolution(store, 0);
    }

    if (!result) {
      return false;
    }

    if (childSearches != null) {
      int match = -1;
      // a child records the number of this search's solution, which a search that keeps only its
      // last solution is given as 0
      int parentNo =
          solutionListener.isRecordingSolutions() ? no : solutionListener.solutionsNo() - 1;

      currentChildSearch = 0;
      // the last solution comes from the child that found it, which a child that keeps only its
      // last solution cannot tell, and of which an earlier alternative child can have a worse one
      // under the same solution of this search
      if (lastSolutionChild >= 0
          && lastSolutionChild < childSearches.length
          && parentNo == solutionListener.solutionsNo() - 1) {
        match =
            childSearches[lastSolutionChild]
                .getSolutionListener()
                .findSolutionMatchingParent(parentNo);
        if (match != -1) {
          currentChildSearch = lastSolutionChild + 1;
        }
      }
      for (; currentChildSearch < childSearches.length && match == -1; currentChildSearch++) {
        match =
            childSearches[currentChildSearch]
                .getSolutionListener()
                .findSolutionMatchingParent(parentNo);
      }

      if (match == -1) {
        return false;
      }
      return childSearches[currentChildSearch - 1].assignSolution(match);
    }

    return true;
  }

  /** Prints all solutions found by this search. */
  public void printAllSolutions() {
    solutionListener.printAllSolutions();
  }
}
