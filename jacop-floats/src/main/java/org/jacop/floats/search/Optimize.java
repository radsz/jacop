/*
 * Optimize.java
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

package org.jacop.floats.search;

import java.util.Arrays;
import java.util.Map;
import lombok.extern.slf4j.Slf4j;
import org.jacop.constraints.Not;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.constraints.PlteqC;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatInterval;
import org.jacop.floats.core.FloatVar;
import org.jacop.search.Search;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.SimpleSolutionListener;
import org.jacop.search.SolutionListener;

/**
 * Implements optimization for floating point variables.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class Optimize<T extends Var> {

  final Store store;
  final Search<T> search;
  final FloatVar cost;
  final SplitSelectFloat<FloatVar> split;
  final SelectChoicePoint<T> select;
  final Var[] variables;
  final boolean printInfo = true;
  final FloatInterval[] lastVarValues;
  double costValue = Double.NaN;
  FloatInterval lastCost;

  /**
   * Constructs an optimization search for minimizing a float cost variable.
   *
   * @param store the constraint store
   * @param search the search object to use for labeling
   * @param select the choice point selector for variables
   * @param cost the float variable to minimize
   */
  @SuppressWarnings("unchecked")
  public Optimize(Store store, Search<T> search, SelectChoicePoint<T> select, FloatVar cost) {

    this.store = store;
    this.search = search;
    this.select = select;
    this.cost = cost;

    search.setAssignSolution(false);
    search.setPrintInfo(false);

    if (select instanceof SplitSelectFloat<?> floatSelect) {
      Var[] sVar = floatSelect.searchVariables;
      variables = new Var[sVar.length];
      System.arraycopy(sVar, 0, variables, 0, sVar.length);
    } else {
      // any other select, such as one over the integer variables of a float cost
      Map<T, Integer> position = select.getVariablesMapping();
      variables = new Var[position.size()];
      for (Map.Entry<T, Integer> entry : position.entrySet()) {
        variables[entry.getValue()] = entry.getKey();
      }
    }

    // the listener the caller set (its child listeners, its recording) is still told of each
    // solution; the result listener decides when the search of a cost interval stops
    SolutionListener<T> previous = search.getSolutionListener();
    if (previous instanceof Optimize<?>.ResultListener earlier) {
      previous = (SolutionListener<T>) earlier.previous;
    }
    ResultListener result = new ResultListener(variables);
    result.previous = previous;
    search.setSolutionListener(result);

    split = new SplitSelectFloat<>(store, new FloatVar[] {cost}, null);

    lastVarValues = new FloatInterval[variables.length];
  }

  /**
   * Performs minimization search using branch and bound approach. A search stopped by its time-out
   * (or another limit) leaves the costs it did not search out, so the best solution found need not
   * be optimal then; the time-out of the search tells.
   *
   * @return true if at least one solution was found, false otherwise
   */
  public boolean minimize() {

    // the solution of an earlier call need not be one of the store as it is now
    lastCost = null;
    costValue = Double.NaN;
    Arrays.fill(lastVarValues, null);

    // a search cut by its time-out fails in the cost intervals after it, also when it found a
    // solution in an earlier one
    return minimizeInterval() || lastCost != null;
  }

  private boolean minimizeInterval() {

    store.setLevel(store.level + 1);

    boolean result = store.consistency();

    if (result) {
      result = performLabelingIfNeeded();
    }

    PrimitiveConstraint choice = split.getChoiceConstraint(0);

    if (choice == null) {
      // the cost cannot be split further: this node has a solution only if the search found one
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
      return result;
    }

    double selValue = ((PlteqC) choice).c;
    if (!Double.isNaN(costValue) && costValue < selValue) {
      choice = new PlteqC(cost, costValue);
    }

    if (result) {
      return minimizeWithChoice(choice);
    }

    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    return false;
  }

  private boolean performLabelingIfNeeded() {
    if (lastCost != null && lastCost.min() >= cost.min() && lastCost.max() <= cost.max()) {
      printLastSolution();
      return true;
    }
    return search.labeling(store, select);
  }

  private boolean minimizeWithChoice(PrimitiveConstraint choice) {
    if (printInfo) {
      log.info("% Current cost bounds: " + cost + "\n----------");
      FloatInterval f = new FloatInterval(cost.min(), ((PlteqC) choice).c);
      log.info("% Checking interval " + f);
    }

    // the choice goes in a level of its own, so that the other branch can take it back: imposed
    // next to it, its negation failed at once and the costs above the choice were never searched
    int level = store.level;
    store.setLevel(level + 1);
    store.impose(choice);
    boolean result = minimizeInterval();

    // minimize leaves the store at the level it started from, here the level of the choice
    store.removeLevel(level + 1);
    store.setLevel(level);
    if (!result) {
      if (printInfo) {
        log.info("% No solution");
        FloatInterval f = new FloatInterval(FloatDomain.next(((PlteqC) choice).c), cost.max());
        log.info("% Checking interval " + f);
      }
      store.impose(new Not(choice));
      result = minimizeInterval();
    }
    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    return result;
  }

  /** Prints the last found solution including variable values and cost. */
  void printLastSolution() {

    IO.print("[");
    for (int i = 0; i < lastVarValues.length; i++) {
      IO.print(variables[i].id() + " = " + lastVarValues[i]);
      if (i < lastVarValues.length - 1) {
        IO.print(", ");
      }
    }
    log.info("]");
    log.info("% Solution with cost " + cost.id() + "::{" + lastCost + "}");
  }

  /**
   * Returns the final cost interval of the best solution found.
   *
   * @return the cost interval of the optimal solution
   */
  public FloatInterval getFinalCost() {
    return lastCost;
  }

  /**
   * Returns the final variable values of the best solution found.
   *
   * @return array of float intervals representing the optimal variable values
   */
  public FloatInterval[] getFinalVarValues() {
    return lastVarValues;
  }

  /** Listener that captures the result of optimization search. */
  public class ResultListener extends SimpleSolutionListener<T> {

    final Var[] variables;

    // the solution listener of the search before this one was set
    SolutionListener<T> previous;

    /**
     * Creates a result listener that tracks solutions for the given variables.
     *
     * @param v the variables to track in solutions.
     */
    public ResultListener(Var[] v) {
      variables = v;
    }

    /** {@inheritDoc} */
    public boolean executeAfterSolution(Search<T> search, SelectChoicePoint<T> select) {

      final boolean returnCode = super.executeAfterSolution(search, select);
      if (previous != null) {
        previous.executeAfterSolution(search, select);
      }

      costValue = cost.max();

      log.info(Arrays.asList(variables).toString());
      log.info("% Found solution with cost " + cost);

      lastCost = new FloatInterval(cost.min(), cost.max());
      for (int i = 0; i < variables.length; i++) {
        if (variables[i] instanceof FloatVar v) {
          lastVarValues[i] = new FloatInterval(v.min(), v.max());
        } else if (variables[i] instanceof IntVar v) {
          lastVarValues[i] = new FloatInterval(v.min(), v.max());
        }
      }

      return returnCode;
    }
  }
}
