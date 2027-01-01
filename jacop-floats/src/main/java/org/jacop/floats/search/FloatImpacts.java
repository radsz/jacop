/*
 * FloatImpacts.java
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

package org.jacop.floats.search;

import java.util.List;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.floats.constraints.PgtC;
import org.jacop.floats.constraints.PlteqC;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.search.VarImpacts;

/**
 * The impacts of Impact-Based Search (P. Refalo, "Impact-Based Search Strategies for Constraint
 * Programming", CP 2004) over float variables, for {@link org.jacop.search.VarImpactSelect} with
 * {@link SplitSelectFloat}: the size of a domain is its width in steps of the precision, {@code 1 +
 * (max - min) / precision}, and each variable is probed before search with the two halves of its
 * domain, the decisions of a split search.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class FloatImpacts {

  private FloatImpacts() {}

  /**
   * Creates the impacts of the given float variables.
   *
   * @param vars the search variables.
   * @return the impacts.
   */
  public static VarImpacts<FloatVar> of(FloatVar[] vars) {
    return new VarImpacts<>(vars, FloatImpacts::logSize, FloatImpacts::halves);
  }

  /**
   * Returns the logarithm of the number of steps of the precision in the domain of a variable.
   *
   * @param x the variable.
   * @return log(1 + (max - min) / precision).
   */
  static double logSize(FloatVar x) {
    double width = x.max() - x.min();
    if (!(width > 0.0d)) {
      return 0.0d;
    }
    if (Double.isInfinite(width)) {
      width = Double.MAX_VALUE;
    }
    double step = Math.max(FloatDomain.precision(), Double.MIN_NORMAL);
    return Math.log1p(width / step);
  }

  private static List<PrimitiveConstraint> halves(FloatVar x) {
    double mid = x.min() / 2 + x.max() / 2;
    if (!(mid < x.max())) {
      return List.of();
    }
    return List.of(new PlteqC(x, mid), new PgtC(x, mid));
  }
}
