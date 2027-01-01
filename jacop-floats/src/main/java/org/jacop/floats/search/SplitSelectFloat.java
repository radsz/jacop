/*
 * SplitSelectFloat.java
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

import static org.jacop.core.Store.ASSERTS_ENABLED;

import org.jacop.api.VarMap;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.Store;
import org.jacop.core.TimeStampInt;
import org.jacop.core.Var;
import org.jacop.floats.constraints.PeqC;
import org.jacop.floats.constraints.PgtC;
import org.jacop.floats.constraints.PltC;
import org.jacop.floats.constraints.PlteqC;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.search.ComparatorVariable;
import org.jacop.search.SimpleSelect;

// import org.jacop.search.Indomain;

/**
 * It is simple and customizable selector of decisions (constraints) which will be enforced by
 * search. However, it does not use P=c as a search decision but rather P {@literal <=} c
 * (potentially splitting the domain), unless c is equal to the maximal value in the domain of P
 * then the constraint P {@literal <} c is used.
 *
 * @param <T> type of variable being used in the search.
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class SplitSelectFloat<T extends Var> extends SimpleSelect<T> {

  final TimeStampInt roundRobinIndex;

  /**
   * It specifies if the left branch (values smaller or equal to the value selected) are first
   * considered.
   */
  public boolean leftFirst = true;

  public boolean roundRobin = true;

  /**
   * The constructor to create a simple choice select mechanism.
   *
   * @param store current store
   * @param variables variables upon which the choice points are created.
   * @param varSelect the variable comparator to choose the variable.
   */
  public SplitSelectFloat(Store store, T[] variables, ComparatorVariable<T> varSelect) {

    super(variables, varSelect, null);

    roundRobinIndex = new TimeStampInt(store, 0);
  }

  /**
   * It constructs a simple selection mechanism for choice points.
   *
   * @param store current store
   * @param variables variables used as basis of the choice point.
   * @param varSelect the main variable comparator.
   * @param tieBreakerVarSelect secondary variable comparator employed if the first one gives the
   *     same metric.
   */
  public SplitSelectFloat(
      Store store,
      T[] variables,
      ComparatorVariable<T> varSelect,
      ComparatorVariable<T> tieBreakerVarSelect) {
    // ,
    //      Indomain<T> indomain) {

    super(variables, varSelect, tieBreakerVarSelect, null);

    roundRobinIndex = new TimeStampInt(store, 0);
  }

  @Override
  public T getChoiceVariable(int index) {
    return null;
  }

  @Override
  public PrimitiveConstraint getChoiceConstraint(int index) {

    if (searchVariables.length == 0) {
      return null;
    }

    super.getChoiceVariable(index);
    T v;

    if (variableOrdering == null && roundRobin) {
      v = roundRobinVarSelection(index);
    } else {
      v = super.getChoiceVariable(index);
    }

    if (v == null) {
      return null;
    }

    if (ASSERTS_ENABLED && index < 0) {
      throw new IllegalStateException("Assertion failed");
    }

    double value = (((FloatVar) v).min() + ((FloatVar) v).max()) / 2.0;
    if (Double.isInfinite(value)) {
      // the sum of two bounds beyond Double.MAX_VALUE / 2 overflows; the split at infinity
      // narrowed nothing and the search recursed until the stack overflowed
      value = ((FloatVar) v).min() / 2 + ((FloatVar) v).max() / 2;
    }

    if (leftFirst) {
      if (((FloatVar) v).max() > value) {
        return value > ((FloatVar) v).min()
            ? new SplitLeft((FloatVar) v, value)
            : new PlteqC((FloatVar) v, value);
      } else {
        return new PltC((FloatVar) v, value);
      }
    } else if (((FloatVar) v).max() > value) {
      return value > ((FloatVar) v).min()
          ? new SplitRight((FloatVar) v, value)
          : new PgtC((FloatVar) v, value);
    } else {
      return new PeqC((FloatVar) v, value);
    }
  }

  /**
   * The left half x {@literal <=} c of a split, whose right branch (its negation in the search) is
   * the real x {@literal >} c kept in its closed box [c, max]. The right box keeps c: a real
   * solution strictly between c and the next double is in [c, next(c)] and in neither [min, c] nor
   * [next(c), max], so sin x = 0 on [7031138, 7031140] and cos x = 0 on [9861, 9865] had no
   * solution. The right branch fails when its domain is exactly the point c, which belongs to the
   * left half, so one box is not reported from both halves.
   */
  static final class SplitLeft extends PlteqC {

    SplitLeft(FloatVar p, double c) {
      super(p, c);
    }

    @Override
    public void notConsistency(Store store) {
      p.domain.inMin(store.level, p, c);
      if (p.max() <= c) {
        throw Store.failException;
      }
    }

    @Override
    public SplitLeft copy(VarMap map) {
      return new SplitLeft(map.get(p), c);
    }
  }

  /**
   * The right half of a split taken first: the real x {@literal >} c kept in the closed box [c,
   * max], failing when the domain is exactly the point c; its negation is x {@literal <=} c, which
   * holds c. See {@link SplitLeft}.
   */
  static final class SplitRight extends PgtC {

    SplitRight(FloatVar p, double c) {
      super(p, c);
    }

    @Override
    public void consistency(Store store) {
      p.domain.inMin(store.level, p, c);
      if (p.max() <= c) {
        throw Store.failException;
      }
      if (p.min() > c) {
        removeConstraint();
      }
    }

    @Override
    public int getDefaultConsistencyPruningEvent() {
      return FloatDomain.BOUND;
    }

    @Override
    public SplitRight copy(VarMap map) {
      return new SplitRight(map.get(p), c);
    }
  }

  T roundRobinVarSelection(int index) {

    if (ASSERTS_ENABLED && index >= searchVariables.length) {
      throw new IllegalStateException("Assertion failed");
    }

    int length = searchVariables.length;

    int n = 0;
    int i = roundRobinIndex.value();
    int ii;
    do {

      if (!searchVariables[i].singleton()) {
        roundRobinIndex.update((i + 1) % length);

        return searchVariables[i];
      }

      ii = i;
      i = (i + 1) % length;
      n++;

    } while (searchVariables[ii].singleton() && n < length);

    return null;
  }
}
