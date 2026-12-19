/*
 * ThenSplitFloat.java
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
package org.jacop.fz;

import java.util.Map;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.Var;
import org.jacop.search.SelectChoicePoint;

/**
 * Float splitting in two stages: the splits of the first selection, and once it has none (its
 * variables are narrower than the precision), those of the second. The second selection holds the
 * float variables that a constraint computes from the others: their bounds are only as narrow as
 * the precision times the derivative of the definition (h = 2000 x - 617, 1 / (x - 0.3), exp(x)),
 * so a computed float still wide at a leaf is split there, and one that is narrow costs nothing.
 *
 * @param <T> the type of the variables
 */
final class ThenSplitFloat<T extends Var> implements SelectChoicePoint<T> {

  private final SelectChoicePoint<T> first;
  private final SelectChoicePoint<T> then;

  /**
   * Creates the selection.
   *
   * @param first the selection split first
   * @param then the selection split once the first has no split left
   */
  ThenSplitFloat(SelectChoicePoint<T> first, SelectChoicePoint<T> then) {
    this.first = first;
    this.then = then;
  }

  @Override
  public T getChoiceVariable(int index) {
    return null;
  }

  @Override
  public int getChoiceValue() {
    throw new IllegalStateException("a float split has a constraint, not a value");
  }

  @Override
  public PrimitiveConstraint getChoiceConstraint(int index) {
    PrimitiveConstraint c = first.getChoiceConstraint(first.getIndex());
    return c != null ? c : then.getChoiceConstraint(then.getIndex());
  }

  @Override
  public Map<T, Integer> getVariablesMapping() {
    return first.getVariablesMapping();
  }

  @Override
  public int getIndex() {
    return 0;
  }
}
