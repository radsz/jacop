/*
 * VarImpactSelect.java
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

import java.util.Map;
import java.util.Set;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.Var;

/**
 * Impact-Based Search (P. Refalo, "Impact-Based Search Strategies for Constraint Programming", CP
 * 2004) over variables that are not integer variables, such as float and set variables: wraps a
 * selection ordering the variables with {@link ImpactAverage}, and learns the {@link VarImpacts}
 * from its decisions, as {@link ImpactSelect} does for integer variables. Before its first decision
 * it initialises the impacts by probing; at each decision it records log P, and at the next call
 * the decision succeeded when it holds (its constraint is satisfied, or for a decision on a
 * variable and a value, the given test holds), with impact 1 - P<sub>now</sub> /
 * P<sub>before</sub>, and failed otherwise, with impact 1.
 *
 * @param <T> the type of the variables.
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class VarImpactSelect<T extends Var> implements SelectChoicePoint<T> {

  /** Whether a decision that a variable takes a value holds. */
  @FunctionalInterface
  public interface ValueDecision<T> {

    /**
     * Returns whether the decision holds in the current domain of the variable.
     *
     * @param x the variable.
     * @param value the value of the decision.
     * @return whether it holds.
     */
    boolean holds(T x, int value);
  }

  private final VarImpacts<T> impacts;
  private final SelectChoicePoint<T> select;
  private final ValueDecision<T> valueDecision;

  // the decision waiting for its outcome: the position of its variable, its value or its
  // constraint, and log P before it; position -1 for none
  private int pending = -1;
  private T pendingVar;
  private int pendingValue;
  private PrimitiveConstraint pendingConstraint;
  private boolean valuePending;
  private double pendingLog;

  private double nodeLog;
  private boolean stepped;

  /**
   * Creates the search over the impacts learned from the decisions of the given selection.
   *
   * @param impacts the impacts of the search variables.
   * @param select the selection, ordering the variables by these impacts.
   * @param valueDecision whether a decision on a variable and a value holds; null when the
   *     selection makes only constraint decisions.
   */
  public VarImpactSelect(
      VarImpacts<T> impacts, SelectChoicePoint<T> select, ValueDecision<T> valueDecision) {
    this.impacts = impacts;
    this.select = select;
    this.valueDecision = valueDecision;
  }

  /**
   * Returns the impacts learned.
   *
   * @return the impacts.
   */
  public VarImpacts<T> impacts() {
    return impacts;
  }

  private void step() {
    T any = impacts.vars.length == 0 ? null : impacts.vars[0];
    if (!impacts.initialised()) {
      pending = -1;
      if (any != null) {
        impacts.initialise(any.getStore());
      }
    }
    nodeLog = impacts.logSize();
    if (pending >= 0 && !valuePending) {
      boolean succeeded =
          pendingConstraint != null
              ? pendingConstraint.satisfied()
              : valueDecision != null && valueDecision.holds(pendingVar, pendingValue);
      impacts.observe(pending, succeeded ? ImpactsBase.impactOf(pendingLog, nodeLog) : 1.0d);
    }
    pending = -1;
    pendingVar = null;
    pendingConstraint = null;
    impacts.newNode();
  }

  @Override
  public T getChoiceVariable(int index) {
    step();
    T v = select.getChoiceVariable(index);
    stepped = v == null;
    if (v != null && valueDecision != null) {
      int i = impacts.position(v);
      if (i >= 0) {
        pending = i;
        pendingVar = v;
        valuePending = true;
        pendingLog = nodeLog;
      }
    }
    return v;
  }

  @Override
  public int getChoiceValue() {
    int value = select.getChoiceValue();
    if (pending >= 0 && valuePending) {
      pendingValue = value;
      valuePending = false;
    }
    return value;
  }

  @Override
  public PrimitiveConstraint getChoiceConstraint(int index) {
    if (!stepped) {
      step();
    }
    stepped = false;
    pending = -1;
    PrimitiveConstraint c = select.getChoiceConstraint(index);
    if (c != null) {
      Set<Var> args = c.arguments();
      if (args.size() == 1) {
        int i = impacts.position(args.iterator().next());
        if (i >= 0) {
          pending = i;
          pendingConstraint = c;
          valuePending = false;
          pendingLog = nodeLog;
        }
      }
    }
    return c;
  }

  @Override
  public Map<T, Integer> getVariablesMapping() {
    return select.getVariablesMapping();
  }

  @Override
  public int getIndex() {
    return select.getIndex();
  }

  @Override
  public String toString() {
    return "VarImpactSelect(" + select + ", " + impacts + ")";
  }
}
