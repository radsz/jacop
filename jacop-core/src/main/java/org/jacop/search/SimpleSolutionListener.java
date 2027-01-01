/*
 * SimpleSolutionListener.java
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
import java.util.List;
import java.util.Map;
import lombok.Getter;
import lombok.Setter;
import lombok.extern.slf4j.Slf4j;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.XeqC;
import org.jacop.core.Domain;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.LazyBitSetDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * It defines a simple solution listener which should be used if some basic functionality of search
 * when a solution is encountered are required.
 *
 * @param <T> type of variable being used in search.
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
@Slf4j
public class SimpleSolutionListener<T extends Var> implements SolutionListener<T> {

  /**
   * It is executed right after consistency of the current search node. The return code specifies if
   * the search should continue or exit.
   */
  public T[] vars;

  /** It specifies the number of solutions we want to find. */
  @Setter public int solutionLimit = -1;

  @Getter public Domain[][] solutions;

  /**
   * If this search is a slave search than each solution within this search must be connected to a
   * solution of the master search. The parentSolutionListener is a solution listener of the master
   * search.
   */
  @Setter public SolutionListener<? extends Var> parentSolutionListener;

  /**
   * If this search is a slave search than each solution within this search must be connected to a
   * solution of the master search. This array stores for each solution recorded by this solution
   * listener the solution number of the master slave.
   */
  public int[] parentSolutionNo;

  /** It contains children of the solution listener. */
  public SolutionListener<T>[] childrenSolutionListeners;

  protected int noSolutions;
  boolean recordSolutions;

  /**
   * It returns null if no solution was recorded, or the variables for which the solution(s) was
   * recorded.
   */
  public T[] getVariables() {
    return vars;
  }

  /**
   * Sets the variables for which solutions will be recorded.
   *
   * @param vs the array of variables to track.
   */
  public void setVariables(T[] vs) {
    vars = vs;
    solutions = new Domain[1][vars.length];
    parentSolutionNo = new int[1];
  }

  /**
   * Sets the variables for which solutions will be recorded.
   *
   * @param vs the list of variables to track.
   */
  @SuppressWarnings("unchecked")
  public void setVariables(List<T> vs) {
    vars = (T[]) vs.toArray(new Var[0]);
    solutions = new Domain[1][vars.length];
    parentSolutionNo = new int[1];
  }

  /**
   * Checks whether the solution limit has been reached.
   *
   * @return true if the number of solutions found reaches a solution limit that is set, false
   *     otherwise.
   */
  public boolean solutionLimitReached() {

    // a master search counts all the solutions of a child search below one of its nodes, so its
    // count can pass its limit
    return solutionLimit >= 0 && noSolutions >= solutionLimit;
  }

  /**
   * It returns the solution number no. The first solution has an index 1. A listener that does not
   * record its solutions keeps only the last one.
   *
   * @param no the number of the solution, from 1 to {@link #solutionsNo()}.
   * @return the solution, or null if there is no such solution or it was not kept.
   */
  public Domain[] getSolution(int no) {

    if (solutions == null || no < 1 || no > noSolutions) {
      return null;
    }
    if (!recordSolutions) {
      // the last solution overwrites the only one kept, after an optimization or a search for all
      return no == noSolutions ? solutions[0] : null;
    }
    return solutions[no - 1];
  }

  /** It returns number of solutions found while using this choice point selector. */
  public int solutionsNo() {
    return noSolutions;
  }

  public void setSolutionsNo(int no) {
    noSolutions = no;
  }

  /** It records all solutions so they can be later retrieved and used. */
  public void recordSolutions(boolean status) {

    recordSolutions = status;
  }

  /**
   * It searches for all solutions, but they do not have to be recorded as this is decided by
   * another parameter.
   */
  public void searchAll(boolean status) {

    if (status) {
      solutionLimit = Integer.MAX_VALUE;
    } else {
      solutionLimit = 1;
    }
  }

  /**
   * It records a solution. It uses the current value of the search variables (they must be all
   * grounded) as well as the current number of the solution in master search (if there is one).
   */
  public void recordSolution() {

    if (recordSolutions) {
      ensureSolutionCapacity();
      Domain[] currentSolution = new Domain[vars.length];
      copyVarsToSolution(currentSolution);
      solutions[noSolutions] = currentSolution;
      noSolutions++;
      updateParentAfterRecordSolution();
    } else {
      copyVarsToSolution(solutions[0]);
      noSolutions++;
      updateParentAfterOverwriteSolution();
    }
  }

  private void ensureSolutionCapacity() {
    if (noSolutions >= solutions.length) {
      Domain[][] oldSolutions = solutions;
      solutions = new Domain[noSolutions * 2][];
      System.arraycopy(oldSolutions, 0, solutions, 0, noSolutions);
      int[] oldParentSolutionNo = parentSolutionNo;
      parentSolutionNo = new int[noSolutions * 2];
      System.arraycopy(oldParentSolutionNo, 0, parentSolutionNo, 0, noSolutions);
    }
  }

  private void copyVarsToSolution(Domain[] dest) {
    for (int i = 0; i < vars.length; i++) {
      if (!vars[i].singleton()) {
        throw new RuntimeException("Variable is not grounded in the solution");
      }
      Domain d = vars[i].dom();
      // a LazyBitSetDomain object keeps changing during search, so keep its value instead
      dest[i] = d instanceof LazyBitSetDomain lazy ? lazy.cloneLight() : d;
    }
  }

  private void updateParentAfterRecordSolution() {
    if (parentSolutionListener != null) {
      // the master search records its solution after this one, under the number it has now
      parentSolutionNo[noSolutions - 1] = parentSolutionListener.solutionsNo();
    }
  }

  private void updateParentAfterOverwriteSolution() {
    if (parentSolutionListener != null) {
      parentSolutionNo[0] = parentSolutionListener.solutionsNo();
      // a parent that records its solutions keeps its own count, the size of its records; one
      // that does not counts the solutions of this search, the last one of which it counts itself
      // when this search returns to it
      if (!parentSolutionListener.isRecordingSolutions()) {
        ((SimpleSolutionListener<?>) parentSolutionListener).noSolutions = noSolutions - 1;
      }
    }
  }

  /**
   * Executed after a solution is found. Records the solution and determines whether the search
   * should continue.
   *
   * @param search the search that found the solution.
   * @param select the choice point selector used in the search.
   * @return true if the solution limit has been reached and search should stop, false otherwise.
   */
  @SuppressWarnings("unchecked")
  public boolean executeAfterSolution(Search<T> search, SelectChoicePoint<T> select) {

    if (vars == null) {
      initializeVarsFromSelect(select);
    }

    if (vars != null) {
      recordSolution();
    }

    if (childrenSolutionListeners != null) {
      return executeChildrenAndCheckLimit(search, select);
    }

    return solutionLimit <= noSolutions;
  }

  @SuppressWarnings("unchecked")
  private void initializeVarsFromSelect(SelectChoicePoint<T> select) {
    Map<T, Integer> position = select.getVariablesMapping();
    // a search over no variables still finds a solution, an empty one
    T[] array = (T[]) Array.newInstance(Var.class, position.size());
    vars = array;
    for (Map.Entry<T, Integer> entry : position.entrySet()) {
      vars[entry.getValue()] = entry.getKey();
    }
    solutions = new Domain[1][vars.length];
    parentSolutionNo = new int[1];
  }

  private boolean executeChildrenAndCheckLimit(Search<T> search, SelectChoicePoint<T> select) {
    boolean code = false;
    for (SolutionListener<T> childrenSolutionListener : childrenSolutionListeners) {
      // a priority search reports its solutions without a selector: a child listener records the
      // variables of this listener then
      if (select == null
          && vars != null
          && childrenSolutionListener instanceof SimpleSolutionListener<T> child
          && child.vars == null) {
        child.setVariables(vars);
      }
      code |= childrenSolutionListener.executeAfterSolution(search, select);
    }
    return code && (solutionLimit <= noSolutions);
  }

  /**
   * It assigns the last found solution to the store. If the function returns false that means that
   * for some reason the solution which was supposed to be a solution is not. It can be caused by a
   * number of issues, starting with wrongly implemented plugins, wrongly implemented consistency or
   * satisfied function of the constraint.
   *
   * @param store the store in the context of which the search took place.
   * @return true if the store is consistent after assigning a solution, false otherwise.
   */
  public boolean assignSolution(Store store) {
    if (recordSolutions) {
      return assignSolution(store, noSolutions - 1);
    } else {
      return assignSolution(store, 0);
    }
  }

  /**
   * Assigns the solution with the given number to the store.
   *
   * @param store the store in the context of which the search took place.
   * @param number the solution number to assign (0-based index).
   * @return true if the store is consistent after assigning the solution, false otherwise, also
   *     when there is no solution of that number or it was not kept.
   */
  public boolean assignSolution(Store store, int number) {

    if (number == noSolutions - 1 && !recordSolutions) {
      number = 0;
    }

    // without that solution (none found, or a number beyond them) there is nothing to assign: a
    // listener that knows its variables before its first solution holds no domains for them yet
    if (number < 0
        || number >= noSolutions
        || solutions == null
        || number >= solutions.length
        || solutions[number] == null) {
      return false;
    }

    if (ASSERTS_ENABLED && !recordSolutions && number != 0) {
      throw new IllegalStateException(String.valueOf("The solutions were not stored."));
    }
    if (ASSERTS_ENABLED && solutions.length <= number) {
      throw new IllegalStateException(
          String.valueOf("The solution of the given number was not stored."));
    }

    if (vars != null) {

      if (ASSERTS_ENABLED && store.currentConstraint != null) {
        throw new IllegalStateException("Assertion failed");
      }

      for (int i = 0; i < vars.length; i++) {
        vars[i].dom().in(store.level, vars[i], solutions[number][i]);
      }

      return store.consistency();
    } else {
      return false;
    }
  }

  @Override
  public String toString() {

    StringBuilder buf = new StringBuilder();

    if (noSolutions > 1) {
      buf.append("\nNo of solutions : ").append(noSolutions);
      buf.append("\nLast Solution : [");
    } else {
      buf.append("\nSolution : [");
    }

    int solutionIndex = 0;

    if (recordSolutions) {
      solutionIndex = noSolutions - 1;
    }

    // without a solution there are no values to show
    if (vars != null && noSolutions > 0) {
      for (int i = 0; i < vars.length; i++) {
        buf.append(vars[i].id()).append("=").append(solutions[solutionIndex][i]);
        if (i < vars.length - 1) {
          buf.append(", ");
        }
      }
    }

    buf.append("]\n");

    return buf.toString();
  }

  /**
   * Returns the most recent solution as an array of primitive constraints.
   *
   * @return array of primitive constraints enforcing the last solution, or null if no variables or
   *     no solution.
   */
  public PrimitiveConstraint[] returnSolution() {

    if (noSolutions == 0) {
      return null;
    }
    return returnSolution(noSolutions - 1);
  }

  /**
   * It returns the solution with the given number (value 0 denotes the first solution) as a set of
   * primitive constraints.
   *
   * @param number the solution number (0 denotes the first solution).
   * @return array of primitive constraint which if imposed will enforce given solution.
   */
  public PrimitiveConstraint[] returnSolution(int number) {

    if (vars == null) {
      return null;
    }

    // without recording, the last solution is the only one kept, at position 0
    if (number == noSolutions - 1 && !recordSolutions) {
      number = 0;
    }

    PrimitiveConstraint[] result = new PrimitiveConstraint[vars.length];
    for (int i = 0; i < vars.length; i++) {
      if (vars[i] instanceof IntVar v) {
        result[i] = new XeqC(v, ((IntDomain) solutions[number][i]).min());
      }
    }
    return result;
  }

  public boolean isRecordingSolutions() {
    return recordSolutions;
  }

  /**
   * Finds the index of a child solution that corresponds to the given parent solution number.
   *
   * @param parentNo the parent solution number to match.
   * @return the index of the matching solution, or -1 if no match is found.
   */
  public int findSolutionMatchingParent(int parentNo) {

    if (!isRecordingSolutions()) {

      // the one solution kept belongs to one solution of a parent that records its solutions
      if (noSolutions > 0
          && parentSolutionListener != null
          && parentSolutionListener.isRecordingSolutions()
          && parentSolutionNo[0] != parentNo) {
        return -1;
      }
      return 0;
    }

    // the last solution under the parent's: an optimizing child improves on the earlier ones
    int left = 0;
    int right = noSolutions - 1;
    int last = -1;
    while (left <= right) {
      int middle = (left + right) >>> 1;
      if (parentSolutionNo[middle] <= parentNo) {
        last = middle;
        left = middle + 1;
      } else {
        right = middle - 1;
      }
    }

    if (last >= 0 && parentSolutionNo[last] == parentNo) {
      return last;
    }
    return -1;
  }

  /**
   * Sets the children solution listeners.
   *
   * @param children the array of child solution listeners.
   */
  public void setChildrenListeners(SolutionListener<T>[] children) {

    childrenSolutionListeners = children;
  }

  /**
   * Sets a single child solution listener.
   *
   * @param child the child solution listener.
   */
  @SuppressWarnings("unchecked")
  public void setChildrenListeners(SolutionListener<T> child) {
    childrenSolutionListeners = new SolutionListener[1];
    childrenSolutionListeners[0] = child;
  }

  /** Prints all recorded solutions, or the last solution if solutions were not recorded. */
  public void printAllSolutions() {

    if (recordSolutions && noSolutions > 0) {
      printRecordedSolutionsContent();
    } else {
      printLastOrNoSolutionContent();
    }
  }

  private void printRecordedSolutionsContent() {
    log.info("\nAll solutions: \n");
    log.info("Number of Solutions: {}", noSolutions);
    log.info("{}", appendVarIds(new StringBuilder()));
    for (int s = 0; s < noSolutions; s++) {
      StringBuilder solutionLine = new StringBuilder();
      for (int i = 0; vars != null && i < vars.length; i++) {
        solutionLine.append(solutions[s][i]).append(" ");
      }
      log.info("{}", solutionLine);
    }
  }

  private void printLastOrNoSolutionContent() {
    if (noSolutions > 0) {
      log.info("\nLast recorded solution: \n");
      log.info("Number of Solutions: {}", noSolutions);
      log.info("{}", appendVarIds(new StringBuilder()));
      StringBuilder solutionLine = new StringBuilder();
      for (int i = 0; vars != null && i < vars.length; i++) {
        solutionLine.append(solutions[0][i]).append(" ");
      }
      log.info("{}", solutionLine);
    } else {
      log.info("\nNo solution found. \n");
    }
  }

  private StringBuilder appendVarIds(StringBuilder sb) {
    for (int i = 0; vars != null && i < vars.length; i++) {
      sb.append(vars[i].id()).append(" ");
    }
    return sb;
  }

  /**
   * Returns the parent solution number corresponding to the given child solution number.
   *
   * @param childSolutionNo the child solution number (1-based).
   * @return the parent solution number, or -1 if not available.
   */
  public int getParentSolution(int childSolutionNo) {

    if (parentSolutionNo == null
        || childSolutionNo < 1
        || parentSolutionNo.length < childSolutionNo) {
      return -1;
    }

    return parentSolutionNo[childSolutionNo - 1];
  }
}
