/*
 * AtanPeqR.java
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

import org.jacop.api.VarMap;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;

/**
 * Constraints atan(P) = R.
 *
 * <p>Bounds consistency can be used; third parameter of constructor controls this.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class AtanPeqR extends TanPeqR {

  /**
   * It constructs sin(P) = Q constraints.
   *
   * @param p variable P
   * @param q variable Q
   */
  public AtanPeqR(FloatVar p, FloatVar q) {
    super(q, p);
  }

  /**
   * Propagates R = atan(P) on the principal branch: R is restricted to -PI/2..PI/2, where tan is
   * increasing, so both directions are bounds of monotone functions (tan(R) = P alone also accepted
   * R = atan(P) + kPI).
   */
  @Override
  void boundConsistency(Store store) {
    if (p == q) {
      // atan(x) - x is decreasing and 0 at 0: x = 0 is the only solution, which bound propagation
      // would only approach by about x^3 per pass
      p.domain.in(store.level, p, 0.0, 0.0);
      return;
    }

    do {
      store.propagationHasOccurred = false;

      if (satisfied()) {
        return;
      }

      if (q.min() == 0.0 && q.max() == 0.0) {
        // atan(0) = 0 exactly: an interval around it has a ceiling of 1 and a floor of -1
        p.domain.in(store.level, p, 0.0, 0.0);
      } else {
        p.domain.in(
            store.level,
            p,
            FloatDomain.down(Math.atan(q.min())),
            FloatDomain.up(Math.atan(q.max())));
      }
      // tan multiplies the rounding of a bound by 1 + q^2 (tan(atan(2)) is 1.9999999999999996),
      // so it is taken one step outside the bound, at which the preimage covers every q whose
      // rounded atan is the bound
      double pMin = FloatDomain.down(p.min());
      double pMax = FloatDomain.up(p.max());
      double qMin =
          pMin <= -FloatDomain.PI / 2 ? -FloatDomain.MAX_FLOAT : FloatDomain.down(Math.tan(pMin));
      double qMax =
          pMax >= FloatDomain.PI / 2 ? FloatDomain.MAX_FLOAT : FloatDomain.up(Math.tan(pMax));
      q.domain.in(store.level, q, qMin, qMax);
      // with p and q the same variable, atan(x) = x shrinks the bounds towards 0 by about x^3 per
      // pass, so the loop would not reach a fixpoint in any reasonable time; search splits instead
    } while (store.propagationHasOccurred && p != q);

    // the store does not run the constraint again for its own pruning, so check a value it left
    if (p == q && p.singleton() && !satisfied()) {
      throw Store.failException;
    }
  }

  @Override
  public boolean satisfied() {
    // also compare in the direction of atan, which is well conditioned where the forward
    // function is not (tan near its poles, sin and cos near their extrema)
    return (super.satisfied()
            || AbstractTrigConstraint.satisfiedWithTrigFunctionStatic(q, p, Math::atan))
        && p.min() >= FloatDomain.down(-FloatDomain.PI / 2)
        && p.max() <= FloatDomain.up(FloatDomain.PI / 2)
        && AbstractTrigConstraint.exactImage(q, p, 0.0, 0.0);
  }

  @Override
  public String toString() {

    return id() + " : AtanPeqR(" + q + ", " + p + " )";
  }

  @Override
  public AtanPeqR copy(VarMap map) {
    return new AtanPeqR(map.get(q), map.get(p));
  }
}
