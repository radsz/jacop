/*
 * AbstractTrigConstraint.java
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

import java.util.function.DoubleUnaryOperator;
import org.jacop.constraints.Constraint;
import org.jacop.core.InitOnce;
import org.jacop.core.IntDomain;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatInterval;
import org.jacop.floats.core.FloatIntervalDomain;
import org.jacop.floats.core.FloatVar;

/**
 * Abstract base class for trigonometric float constraints (cos, sin, etc.).
 *
 * <p>Provides shared fields and methods for constraints of the form trig(P) = Q.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public abstract class AbstractTrigConstraint extends Constraint {

  /** The smallest derivative of sin or cos whose sign {@link #mayContainExtremum} trusts. */
  private static final double MIN_RELIABLE_SLOPE = 1e-12;

  /** It contains variable p. */
  protected final FloatVar p;

  /** It contains variable q. */
  protected final FloatVar q;

  /** One-time work of the first consistency call. */
  protected final InitOnce init = new InitOnce();

  /**
   * It constructs a trigonometric constraint trig(P) = Q.
   *
   * @param p variable P
   * @param q variable Q
   */
  protected AbstractTrigConstraint(FloatVar p, FloatVar q) {

    checkInputForNullness(new String[] {"p", "q"}, new Object[] {p, q});

    this.queueIndex = 1;
    this.p = p;
    this.q = q;

    setScope(p, q);
  }

  @Override
  public void consistency(Store store) {

    if (init.begin(store)) {
      q.domain.in(store.level, q, -1.0, 1.0);
    }

    boundConsistency(store);
  }

  /**
   * Performs bound consistency propagation specific to the trigonometric function.
   *
   * @param store the constraint store
   */
  protected abstract void boundConsistency(Store store);

  /**
   * Checks if the constraint is satisfied when both variables are grounded, using the given
   * trigonometric function.
   *
   * @param trigFunction the trigonometric function to apply (e.g., Math::cos, Math::sin, Math::tan)
   * @return true if the constraint is satisfied, false otherwise
   */
  protected boolean satisfiedWithTrigFunction(DoubleUnaryOperator trigFunction) {
    return satisfiedWithTrigFunctionStatic(p, q, trigFunction);
  }

  /**
   * Static helper method to check if a trigonometric constraint is satisfied when both variables
   * are grounded.
   *
   * @param p the input variable
   * @param q the output variable
   * @param trigFunction the trigonometric function to apply (e.g., Math::cos, Math::sin, Math::tan)
   * @return true if the constraint is satisfied, false otherwise
   */
  static boolean satisfiedWithTrigFunctionStatic(
      FloatVar p, FloatVar q, DoubleUnaryOperator trigFunction) {
    if (p.singleton() && q.singleton()) {
      if (hasExactImageAtZero(p, trigFunction)) {
        return exactImage(p, q, 0.0, trigFunction.applyAsDouble(0.0));
      }
      double trigMin = trigFunction.applyAsDouble(p.min());
      double trigMax = trigFunction.applyAsDouble(p.max());
      if (!Double.isFinite(trigMin) || !Double.isFinite(trigMax)) {
        // outside the domain of the function (log of 0, asin of 2); an infinite difference
        // would pass the precision test below
        return false;
      }

      FloatInterval minDiff =
          trigMin < q.min()
              ? new FloatInterval(trigMin, q.min())
              : new FloatInterval(q.min(), trigMin);
      FloatInterval maxDiff =
          trigMax < q.max()
              ? new FloatInterval(trigMax, q.max())
              : new FloatInterval(q.max(), trigMax);

      return minDiff.singleton() && maxDiff.singleton();
    } else {
      return false;
    }
  }

  /**
   * Tells whether p is exactly 0 and the function maps 0 to exactly 0 or 1, as sin, tan, sinh,
   * tanh, cos, cosh, exp and pow do. Their propagation gives exactly that image, so a q one float
   * off (-4.9E-324 for sin(0)) is within the precision of it but no solution.
   *
   * @param p the input variable
   * @param trigFunction the function
   * @return true if p is exactly 0 and the image of 0 is exactly 0 or 1
   */
  private static boolean hasExactImageAtZero(FloatVar p, DoubleUnaryOperator trigFunction) {
    if (p.min() != 0.0 || p.max() != 0.0) {
      return false;
    }
    double image = trigFunction.applyAsDouble(0.0);
    return image == 0.0 || image == 1.0;
  }

  /**
   * Tells whether q is exactly image when p is exactly input. The propagation of the functions and
   * their inverses gives an exact image for such an input (sin(0) = 0, acos(1) = 0, ln(1) = 0),
   * while the comparison within the precision of {@link #satisfiedWithTrigFunctionStatic} also
   * accepts a value one float off, such as -4.9E-324, which a reified comparison can leave.
   *
   * @param p the input variable
   * @param q the output variable
   * @param input the input whose image is exact
   * @param image the exact image of input
   * @return false if p is exactly input and q is not exactly image, true otherwise
   */
  static boolean exactImage(FloatVar p, FloatVar q, double input, double image) {
    return p.min() != input || p.max() != input || q.min() == image && q.max() == image;
  }

  /**
   * A lower bound of the exact value whose rounding is v: v itself when v is 0, which the
   * trigonometric functions and their inverses only give for an exact 0.
   */
  static double downUnlessZero(double v) {
    return v == 0.0 ? v : FloatDomain.down(v);
  }

  /** An upper bound of the exact value whose rounding is v; see {@link #downUnlessZero}. */
  static double upUnlessZero(double v) {
    return v == 0.0 ? v : FloatDomain.up(v);
  }

  /**
   * Updates the p variable domain based on q bounds using the inverse trigonometric function.
   *
   * @param store the constraint store
   * @param qMin the minimum value of q
   * @param qMax the maximum value of q
   * @param inverseFunc the inverse trigonometric function (e.g., Math::acos, Math::asin)
   * @param nanMin the value to use for pMin when inverseFunc returns NaN
   * @param nanMax the value to use for pMax when inverseFunc returns NaN
   */
  protected void updateFirstDomainFromSecond(
      Store store,
      double qminValue,
      double qmaxValue,
      DoubleUnaryOperator inverseFunc,
      double nanMin,
      double nanMax) {
    // p update
    double pMin = inverseFunc.applyAsDouble(qmaxValue);
    double pMax = inverseFunc.applyAsDouble(qminValue);

    pMin = FloatDomain.down(pMin);
    pMax = FloatDomain.up(pMax);
    if (Double.isNaN(pMin)) {
      pMin = nanMin;
    }
    if (Double.isNaN(pMax)) {
      pMax = nanMax;
    }

    // 2 * k * PI is computed in doubles, so widen the shifted bounds by its error
    double k = Math.floor(p.min() / (2 * FloatDomain.PI));
    double low = pMin + 2 * k * FloatDomain.PI;
    low = FloatDomain.down(low - reductionError(low, 2 * FloatDomain.PI));
    k = Math.ceil(p.max() / (2 * FloatDomain.PI));
    double high = pMax + 2 * k * FloatDomain.PI;
    high = FloatDomain.up(high + reductionError(high, 2 * FloatDomain.PI));
    FloatIntervalDomain pDom = new FloatIntervalDomain(low, high);

    p.domain.in(store.level, p, pDom);
  }

  /**
   * Checks if the p domain spans a full period (2*PI) or more, in which case no propagation is
   * needed.
   *
   * @return true if p domain spans >= 2*PI
   */
  protected boolean spansFullPeriod() {
    return p.max() - p.min() >= 2 * FloatDomain.PI;
  }

  /**
   * Checks whether an interval may contain a point offset + k * period for an integer k. The test
   * is conservative: a point computed in doubles near a huge bound has a rounding error of a few
   * ulps of that bound, and every point within that error of the interval counts as contained.
   * Intervals so far from zero that the error reaches a quarter of the period always may contain
   * the point.
   *
   * @param min the lower bound of the interval
   * @param max the upper bound of the interval
   * @param offset the point for k = 0
   * @param period the distance between consecutive points
   * @return false only if no point lies in min..max
   */
  static boolean mayContain(double min, double max, double offset, double period) {
    double k = Math.ceil((min - offset) / period);
    double point = offset + k * period;
    double error = reductionError(point, period);
    if (error >= period / 4) {
      return true;
    }
    // point is the first one at or above min up to the error; the one before it may also be in
    return point - error <= max || point - period + error >= min;
  }

  /**
   * Checks whether an interval narrower than 2 * PI may contain a maximum or a minimum of sin or
   * cos, given the derivative of the function at its bounds. The derivative (cos or -sin) is
   * evaluated with Math.cos or Math.sin, which reduce their argument exactly, so its sign is right
   * however large the bounds are, whereas a point offset + k * period computed in doubles is a few
   * ulps of the bound off. A maximum lies where the derivative goes from positive to negative and a
   * minimum where it goes back; consecutive ones are PI apart. When the signs at the bounds differ
   * the interval holds one extremum, of the type the signs give; when they agree it holds none if
   * it is narrower than PI and one of each type if it is wider. A derivative too close to 0 to
   * trust its sign falls back to {@link #mayContain}.
   *
   * @param min the lower bound of the interval
   * @param max the upper bound of the interval, less than min + 2 * PI
   * @param slopeAtMin the derivative of the function at min
   * @param slopeAtMax the derivative of the function at max
   * @param maximum true to ask for a maximum, false for a minimum
   * @param offset an extremum of the asked type (for the fallback)
   * @return false only if no extremum of the asked type lies in min..max
   */
  static boolean mayContainExtremum(
      double min,
      double max,
      double slopeAtMin,
      double slopeAtMax,
      boolean maximum,
      double offset) {
    if (!(Math.abs(slopeAtMin) > MIN_RELIABLE_SLOPE && Math.abs(slopeAtMax) > MIN_RELIABLE_SLOPE)) {
      return mayContain(min, max, offset, 2 * FloatDomain.PI);
    }
    boolean risingAtMin = slopeAtMin > 0;
    boolean risingAtMax = slopeAtMax > 0;
    if (risingAtMin != risingAtMax) {
      return risingAtMin == maximum;
    }
    // no extremum or one of each type; the exact width is at most nextUp of the rounded one
    return Math.nextUp(max - min) >= Math.nextDown(FloatDomain.PI);
  }

  /**
   * Bounds the error of a point offset + k * period, computed in doubles, near the given value.
   *
   * @param value the computed point
   * @param period the period
   * @return an upper bound of the distance between the computed and the exact point
   */
  static double reductionError(double value, double period) {
    return 4 * Math.ulp(Math.abs(value) + period);
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  /**
   * Creates a new derivative variable with full float range.
   *
   * @param store the constraint store
   * @return a new FloatVar with Derivative min/max bounds
   */
  protected static FloatVar newDeriv(Store store) {
    return new FloatVar(store, Derivative.MIN_FLOAT, Derivative.MAX_FLOAT);
  }

  @Override
  public abstract String toString();
}
