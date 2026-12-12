/*
 * ImpactAverage.java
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
 * Orders variables by the average impact of the decisions on them (P. Refalo, "Impact-Based Search
 * Strategies for Constraint Programming", CP 2004, Section 4.2), the greatest first; equivalent
 * impacts compare equal. The impacts are learned by a {@link VarImpactSelect} over the same {@link
 * VarImpacts}.
 *
 * @param <T> the type of the variables.
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class ImpactAverage<T extends Var> implements ComparatorVariable<T> {

  private final VarImpacts<?> impacts;

  /**
   * Creates the comparator.
   *
   * @param impacts the impacts of the search variables.
   */
  public ImpactAverage(VarImpacts<?> impacts) {
    this.impacts = impacts;
  }

  @Override
  public int compare(double left, T v) {
    double right = metric(v);
    return ImpactsBase.equivalent(left, right) ? 0 : Double.compare(left, right);
  }

  @Override
  public int compare(T leftVar, T rightVar) {
    return compare(metric(leftVar), rightVar);
  }

  @Override
  public double metric(T v) {
    return impacts.impact(v);
  }

  @Override
  public String toString() {
    return "ImpactAverage";
  }
}
