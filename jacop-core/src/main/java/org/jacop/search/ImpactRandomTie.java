/*
 * ImpactRandomTie.java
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

import org.jacop.core.Var;

/**
 * Breaks the ties between variables of equivalent impact at random, as Impact-Based Search does (P.
 * Refalo, "Impact-Based Search Strategies for Constraint Programming", CP 2004, Section 5.3): the
 * order is drawn anew at each node by the selection that learns the impacts ({@link ImpactSelect},
 * {@link VarImpactSelect}) from {@link org.jacop.core.Store#getRandom()}, so a run with a seed is
 * repeatable.
 *
 * @param <T> the type of the variables.
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class ImpactRandomTie<T extends Var> implements ComparatorVariable<T> {

  private final ImpactsBase impacts;
  private final ComparatorVariable<T> first;

  /**
   * Creates the comparator.
   *
   * @param impacts the impacts whose node draws the order.
   */
  public ImpactRandomTie(ImpactsBase impacts) {
    this(impacts, null);
  }

  /**
   * Creates the comparator that breaks ties with another comparator first, and the ties left at
   * random.
   *
   * @param impacts the impacts whose node draws the order.
   * @param first the comparator applied first, such as {@link MostConstrainedStatic}; null for
   *     none.
   */
  public ImpactRandomTie(ImpactsBase impacts, ComparatorVariable<T> first) {
    this.impacts = impacts;
    this.first = first;
  }

  @Override
  public int compare(double left, T v) {
    return Double.compare(left, metric(v));
  }

  @Override
  public int compare(T leftVar, T rightVar) {
    if (first != null) {
      int c = first.compare(leftVar, rightVar);
      if (c != 0) {
        return c;
      }
    }
    return Long.compare(key(leftVar), key(rightVar));
  }

  @Override
  public double metric(T v) {
    return (double) key(v);
  }

  private long key(T v) {
    int i = impacts.position(v);
    return i < 0 ? Long.MIN_VALUE : impacts.tieKey(i);
  }

  @Override
  public String toString() {
    return first == null ? "ImpactRandomTie" : "ImpactRandomTie(" + first + ")";
  }
}
