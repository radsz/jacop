/*
 * ImpactSelect.java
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
import org.jacop.constraints.AbstractXcompC;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XgtC;
import org.jacop.constraints.XgteqC;
import org.jacop.constraints.XltC;
import org.jacop.constraints.XlteqC;
import org.jacop.core.IntVar;

/**
 * Impact-Based Search (P. Refalo, "Impact-Based Search Strategies for Constraint Programming", CP
 * 2004): wraps a selection, usually a {@link SimpleSelect} or {@link SplitSelect} ordering the
 * variables with {@link ImpactBased}, and learns the {@link Impacts} from its decisions. Before its
 * first decision it initialises the impacts by probing at the root (Section 4.3). At each decision
 * it records log P, the size of the search space; at the next call, the decision succeeded when its
 * variable lies in the decided values, and its impact is 1 - P<sub>now</sub> / P<sub>before</sub>;
 * otherwise it failed, impact 1 (Section 4.1). At each node it draws the random order of the
 * variables of equivalent impact and, when they are on, computes node impacts ({@link
 * Impacts#nodeImpacts}). A decision x = a comes from {@link #getChoiceVariable} and {@link
 * #getChoiceValue}; a decision on a range from a {@link XlteqC}, {@link XltC}, {@link XgtC}, {@link
 * XgteqC} or {@link XeqC} of {@link #getChoiceConstraint}.
 *
 * <p>It needs no listener of the search, so it works the same under {@link DepthFirstSearch} and
 * when lazy clause generation takes the decisions of a search annotation: the next decision always
 * follows the propagation of the previous one, or the backtrack or backjump after its failure. A
 * restart after a decision that succeeded counts that decision as failed; restarts come after
 * failures, so this is rare.
 *
 * @param <T> the type of the variables.
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class ImpactSelect<T extends IntVar> implements SelectChoicePoint<T> {

  private final Impacts impacts;
  private final SelectChoicePoint<T> select;

  // the decision waiting for its outcome: the position of its variable, its values, how many of
  // the domain's values they were, and log P before it; position -1 for none
  private int pending = -1;
  private int pendingLo;
  private int pendingHi;
  private int pendingCount;
  private double pendingLog;
  private boolean valuePending;

  // log P at the node of the last call, and whether getChoiceConstraint follows a getChoiceVariable
  // that returned null at the same node
  private double nodeLog;
  private boolean stepped;

  /**
   * Creates the search over the impacts learned from the decisions of the given selection.
   *
   * @param impacts the impacts of the search variables.
   * @param select the selection, ordering the variables by these impacts.
   */
  public ImpactSelect(Impacts impacts, SelectChoicePoint<T> select) {
    this.impacts = impacts;
    this.select = select;
  }

  /**
   * Creates the search with {@link ImpactBased} variable selection over the given variables, ties
   * broken at random ({@link ImpactRandomTie}), and the given value heuristic.
   *
   * @param vars the search variables.
   * @param indomain the value heuristic, for example {@link IndomainImpact} over {@link
   *     #impacts()}.
   * @param impacts the impacts of the variables.
   * @param <T> the type of the variables.
   * @return the search.
   */
  public static <T extends IntVar> ImpactSelect<T> of(
      T[] vars, Indomain<T> indomain, Impacts impacts) {
    return new ImpactSelect<>(
        impacts,
        new SimpleSelect<>(
            vars, new ImpactBased<T>(impacts), new ImpactRandomTie<T>(impacts), indomain));
  }

  /**
   * Returns the impacts learned.
   *
   * @return the impacts.
   */
  public Impacts impacts() {
    return impacts;
  }

  /** Initialises the impacts, takes the outcome of the pending decision and records log P. */
  private void step(IntVar any) {
    if (!impacts.initialised()) {
      pending = -1;
      if (any != null) {
        impacts.initialise(any.getStore());
      }
    }
    nodeLog = impacts.logSize();
    if (pending >= 0 && !valuePending) {
      IntVar x = impacts.vars[pending];
      boolean succeeded = x.min() >= pendingLo && x.max() <= pendingHi;
      double impact = succeeded ? Impacts.impactOf(pendingLog, nodeLog) : 1.0d;
      impacts.observe(pending, pendingLo, pendingHi, pendingCount, impact);
    }
    pending = -1;
    impacts.newNode();
    if (any != null) {
      impacts.nodeImpacts(any.getStore());
    }
  }

  private IntVar anyVariable() {
    return impacts.vars.length == 0 ? null : impacts.vars[0];
  }

  @Override
  public T getChoiceVariable(int index) {
    step(anyVariable());
    T v = select.getChoiceVariable(index);
    stepped = v == null;
    if (v != null) {
      int i = impacts.position(v);
      if (i >= 0) {
        pending = i;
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
      pendingLo = value;
      pendingHi = value;
      pendingCount = 1;
      valuePending = false;
    }
    return value;
  }

  @Override
  public PrimitiveConstraint getChoiceConstraint(int index) {
    if (!stepped) {
      step(anyVariable());
    }
    stepped = false;
    pending = -1;
    PrimitiveConstraint c = select.getChoiceConstraint(index);
    if (c instanceof AbstractXcompC cmp) {
      IntVar x = cmp.variable();
      int i = impacts.position(x);
      long k = cmp.constant();
      long lo = x.min();
      long hi = x.max();
      if (c instanceof XlteqC) {
        hi = Math.min(hi, k);
      } else if (c instanceof XltC) {
        hi = Math.min(hi, k - 1);
      } else if (c instanceof XgtC) {
        lo = Math.max(lo, k + 1);
      } else if (c instanceof XgteqC) {
        lo = Math.max(lo, k);
      } else if (c instanceof XeqC) {
        lo = k;
        hi = k;
      } else {
        i = -1;
      }
      if (i >= 0 && lo <= hi) {
        pending = i;
        valuePending = false;
        pendingLo = (int) lo;
        pendingHi = (int) hi;
        pendingCount = Impacts.count(x.domain, pendingLo, pendingHi);
        pendingLog = nodeLog;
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
    return "ImpactSelect(" + select + ", " + impacts + ")";
  }
}
