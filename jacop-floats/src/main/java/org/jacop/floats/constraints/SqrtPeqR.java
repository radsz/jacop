/*
 * SqrtPeqR.java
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

import java.util.Set;
import org.jacop.api.VarMap;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatVar;

/**
 * Constraint sqrt(P) = R for floats.
 *
 * <p>Boundary consistency is used.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class SqrtPeqR extends PmulQeqR {

  /**
   * It constructs a constraint sqrt(P) = R.
   *
   * @param p variable p.
   * @param r variable r.
   */
  public SqrtPeqR(FloatVar p, FloatVar r) {
    super(r, r, p);
  }

  @Override
  public void consistency(Store store) {
    // definition of SQRT requires that both p & r qre non-negative
    // r will be bound to non negative in super class
    p.domain.inMin(store.level, p, 0.0);

    super.consistency(store);
  }

  @Override
  public boolean satisfied() {
    // field p holds R, the root, which must be non-negative; R * R = P alone accepts R < 0
    return p.min() >= 0 && super.satisfied();
  }

  @Override
  public String toString() {

    return id() + " : SqrtPeqR(" + p + ", " + r + " )";
  }

  /**
   * Computes the derivative of this constraint with respect to a variable.
   *
   * @param store the constraint store
   * @param f the function variable for which to compute the derivative
   * @param vars the set of variables involved in the derivative computation
   * @param x the variable with respect to which the derivative is computed
   * @return the derivative variable, or null if f is not part of this constraint
   */
  @Override
  public FloatVar derivative(Store store, FloatVar f, Set<FloatVar> vars, FloatVar x) {

    // the field p holds the root and r the radicand: r = p * p
    if (f.equals(r)) {
      // f = p^2
      // f' = d(p)*2*p
      FloatVar v1 = new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
      FloatVar v = new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
      Derivative.poseDerivativeConstraint(store, new PmulCeqR(p, 2.0, v1));
      Derivative.poseDerivativeConstraint(
          store, new PmulQeqR(Derivative.getDerivative(store, p, vars, x), v1, v));
      return v;

    } else if (f.equals(p)) {
      // f = sqrt(r)
      // f' = d(r)*(1/(2*sqrt(r)))
      FloatVar v1 = new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
      FloatVar v2 = new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
      FloatVar v = new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
      Derivative.poseDerivativeConstraint(store, new PmulCeqR(p, 2.0, v1));
      Derivative.poseDerivativeConstraint(
          store, new PdivQeqR(new FloatVar(store, 1.0, 1.0), v1, v2));
      Derivative.poseDerivativeConstraint(
          store, new PmulQeqR(Derivative.getDerivative(store, r, vars, x), v2, v));
      return v;
    }

    return null;
  }

  @Override
  public SqrtPeqR copy(VarMap map) {
    return new SqrtPeqR(map.get(r), map.get(p));
  }
}
