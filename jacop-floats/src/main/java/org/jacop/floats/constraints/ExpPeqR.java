/*
 * ExpPeqR.java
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
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.Copyable;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.floats.core.InternalException;

/**
 * Constraints exp(P) #= Q for P and Q floats.
 *
 * <p>Domain consistency is used.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class ExpPeqR extends Constraint
    implements SatisfiedPresent, FloatDerivableConstraint, Copyable<ExpPeqR> {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** It specifies a left hand variable in equality constraint. */
  public final FloatVar p;

  /** It specifies a right hand variable in equality constraint. */
  public final FloatVar q;

  /**
   * It constructs constraint P = Q.
   *
   * @param p variable p.
   * @param q variable q.
   */
  public ExpPeqR(FloatVar p, FloatVar q) {

    checkInputForNullness(new String[] {"p", "q"}, new Object[] {p, q});

    numberId = idNumber.incrementAndGet();

    this.p = p;
    this.q = q;

    setScope(p, q);
  }

  @Override
  public void consistency(Store store) {
    if (p == q) {
      consistencySameVariable(store);
      return;
    }
    // each projection is computed again only when the bounds of the other variable changed since
    // it was last computed; with unchanged inputs it narrows nothing, so the fixpoint is the one of
    // recomputing both until a round changes nothing
    boolean pStale = true;
    boolean qStale = true;
    do {
      if (p.min() == p.max() && q.min() == q.max() && satisfied()) {
        // a ground pair that agrees within the float precision, such as (x, Math.exp(x)); the
        // pruning below rounds outward and need not keep the other value
        return;
      }

      if (pStale) {
        pStale = false;
        double min = p.min();
        double max = p.max();
        double[] pBounds = computeFirstBoundsFromSecond();
        p.domain.in(store.level, p, pBounds[0], pBounds[1]);
        if (min != p.min() || max != p.max()) {
          qStale = true;
        }
      }

      if (qStale) {
        qStale = false;
        double min = q.min();
        double max = q.max();
        double[] qBounds = computeSecondBoundsFromFirst();
        q.domain.in(store.level, q, qBounds[0], qBounds[1]);
        if (min != q.min() || max != q.max()) {
          pStale = true;
        }
      }
    } while (pStale || qStale);
    store.propagationHasOccurred = false;
  }

  // exp(p) = p: a change of one side is a change of the other
  private void consistencySameVariable(Store store) {
    do {
      if (p.min() == p.max() && q.min() == q.max() && satisfied()) {
        return;
      }

      double[] pBounds = computeFirstBoundsFromSecond();
      p.domain.in(store.level, p, pBounds[0], pBounds[1]);

      store.propagationHasOccurred = false;

      double[] qBounds = computeSecondBoundsFromFirst();
      q.domain.in(store.level, q, qBounds[0], qBounds[1]);

    } while (store.propagationHasOccurred);
  }

  /** Returns {pMin, pMax} for exp(p)=q. */
  private double[] computeFirstBoundsFromSecond() {
    if (q.min() == 1.0 && q.max() == 1.0) {
      return new double[] {0.0, 0.0};
    }
    // exp multiplies the rounding of its argument by the argument, so the bounds of one side,
    // roundings of exp or log, miss their preimage by more than an ulp (exp(log(x)) is not x): the
    // inverse is taken one step outside each bound
    double pMin;
    double qMin = FloatDomain.down(q.min());
    if (qMin > 0) {
      pMin = Math.log(qMin);
      if (Double.isNaN(pMin) || Double.isInfinite(pMin)) {
        throw new InternalException("Floating-point overflow in constraint " + this);
      }
      pMin = FloatDomain.down(pMin);
    } else if (q.min() > 0) {
      // q.min() is the smallest subnormal, whose step outside is 0: its logarithm, within an ulp,
      // two ulps lower
      pMin = FloatDomain.down(FloatDomain.down(Math.log(q.min())));
    } else if (q.max() > 0) {
      pMin = FloatDomain.MIN_FLOAT;
    } else {
      throw Store.failException;
    }
    double pMax = Math.log(outward(q.max(), FloatDomain.up(q.max())));
    if (Double.isNaN(pMax) || Double.isInfinite(pMax)) {
      throw new InternalException("Floating-point overflow in constraint " + this);
    }
    pMax = FloatDomain.up(pMax);
    return new double[] {pMin, pMax};
  }

  // the step outside a bound, or the bound itself when that step overflows
  private static double outward(double bound, double step) {
    return Double.isInfinite(step) && !Double.isInfinite(bound) ? bound : step;
  }

  /** Returns {qMin, qMax} for exp(p)=q. */
  private double[] computeSecondBoundsFromFirst() {
    if (p.min() == p.max() && p.min() == 0.0) {
      return new double[] {1.0, 1.0};
    }
    double qMin = Math.exp(FloatDomain.down(p.min()));
    if (Double.isNaN(qMin)) {
      throw new InternalException("Floating-point overflow in constraint " + this);
    }
    // exp overflows at the smallest p too: q is at least about the largest double (exp is within an
    // ulp, so the step below it is kept), and p is pruned from that q
    qMin =
        Double.isInfinite(qMin) ? FloatDomain.down(FloatDomain.MAX_FLOAT) : FloatDomain.down(qMin);

    // exp of the step above p.max() overflows when p.max() is near ln(MAX_VALUE) (about 709.78),
    // the largest q is then MAX_VALUE: the domain of q cannot exceed it anyway
    double qMax = Math.exp(outward(p.max(), FloatDomain.up(p.max())));
    if (Double.isNaN(qMax)) {
      throw new InternalException("Floating-point overflow in constraint " + this);
    }
    qMax = Double.isInfinite(qMax) ? FloatDomain.MAX_FLOAT : FloatDomain.up(qMax);
    return new double[] {qMin, qMax};
  }

  @Override
  public boolean satisfied() {
    // also compare ln(q) with p, which is better conditioned for large p
    return AbstractTrigConstraint.satisfiedWithTrigFunctionStatic(p, q, Math::exp)
        || AbstractTrigConstraint.satisfiedWithTrigFunctionStatic(q, p, Math::log);
  }

  @Override
  public String toString() {
    return id() + " : ExpPeqR(" + p + ", " + q + " )";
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
  public FloatVar derivative(Store store, FloatVar f, Set<FloatVar> vars, FloatVar x) {

    if (f.equals(q)) {
      // f = exp(p)
      // f' = d(p)*exp(p)
      FloatVar v = new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
      Derivative.poseDerivativeConstraint(
          store, new PmulQeqR(Derivative.getDerivative(store, p, vars, x), f, v));
      return v;

    } else if (f.equals(p)) {
      // f = ln(q)
      // f' = (1/q)*d(q)
      FloatVar v1 = new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
      FloatVar v = new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
      Derivative.poseDerivativeConstraint(
          store, new PdivQeqR(new FloatVar(store, 1.0, 1.0), q, v1));
      Derivative.poseDerivativeConstraint(
          store, new PmulQeqR(Derivative.getDerivative(store, q, vars, x), v1, v));
      return v;
    }

    return null;
  }

  @Override
  public ExpPeqR copy(VarMap map) {
    return new ExpPeqR(map.get(p), map.get(q));
  }
}
