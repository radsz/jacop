/*
 * ImpactBased.java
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

import org.jacop.core.IntVar;

/**
 * Orders variables by their impact (P. Refalo, "Impact-Based Search Strategies for Constraint
 * Programming", CP 2004): the variable with the smallest estimate of its search tree, the sum of 1
 * - I(x = a) over the values left in its domain, the greatest impact, is selected first. The
 * impacts are learned by an {@link ImpactSelect} over the same {@link Impacts}; a selection that
 * uses this comparator learns nothing unless it is wrapped by one.
 *
 * @param <T> the type of the variables.
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class ImpactBased<T extends IntVar> implements ComparatorVariable<T> {

  private final Impacts impacts;

  /**
   * Creates the comparator.
   *
   * @param impacts the impacts of the search variables.
   */
  public ImpactBased(Impacts impacts) {
    this.impacts = impacts;
  }

  /**
   * Returns the impacts this comparator reads.
   *
   * @return the impacts.
   */
  public Impacts impacts() {
    return impacts;
  }

  /** Equivalent estimates (within rounding, see {@link ImpactsBase}) compare equal. */
  @Override
  public int compare(double left, T v) {
    double right = metric(v);
    return ImpactsBase.equivalent(left, right) ? 0 : Double.compare(left, right);
  }

  @Override
  public int compare(T leftVar, T rightVar) {
    return compare(metric(leftVar), rightVar);
  }

  /** The larger, the greater the impact: minus the estimate of the variable's search tree. */
  @Override
  public double metric(T v) {
    return -impacts.estimate(v);
  }

  @Override
  public String toString() {
    return "ImpactBased";
  }
}
