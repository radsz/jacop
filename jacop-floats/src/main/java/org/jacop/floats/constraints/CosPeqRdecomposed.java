/*
 * CosPeqRdecomposed.java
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

package org.jacop.floats.constraints;

import java.util.ArrayList;
import java.util.List;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.DecomposedConstraint;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;

/**
 * Constraints cos(P) = R.
 *
 * <p>Bounds consistency can be used; third parameter of constructor controls this.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class CosPeqRdecomposed extends DecomposedConstraint<Constraint> {

  /** It contains variable p. */
  private final FloatVar p;

  /** It contains variable q. */
  private final FloatVar q;

  /** It contains constraints of the CosPeqRdecomposed constraint decomposition. */
  List<Constraint> constraints;

  /**
   * It constructs cos(P) = Q constraints.
   *
   * @param p variable P
   * @param q variable Q
   */
  public CosPeqRdecomposed(FloatVar p, FloatVar q) {

    checkInputForNullness(new String[] {"p", "q"}, new Object[][] {{p}, {q}});
    this.p = p;
    this.q = q;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder("Decomposition of CosPeqR(" + p + ", " + q + "): { ");

    if (constraints != null) {
      // the constraints exist only once the decomposition is made
      for (Constraint c : constraints) {
        result.append(c).append(System.lineSeparator());
      }
    }
    result.append("}");

    return result.toString();
  }

  @Override
  public void imposeDecomposition(Store store) {

    if (constraints == null || constraints.isEmpty()) {
      constraints = decompose(store);
    }

    for (Constraint c : constraints) {
      store.impose(c);
    }
  }

  @Override
  public List<Constraint> decompose(Store store) {

    constraints = new ArrayList<>();

    FloatVar pPlus = new FloatVar(store, FloatDomain.MIN_FLOAT, FloatDomain.MAX_FLOAT);
    Constraint c1 = new PplusCeqR(p, FloatDomain.PI / 2, pPlus);
    Constraint c2 = new SinPeqR(pPlus, q);

    constraints.add(c1);
    constraints.add(c2);

    return constraints;
  }
}
