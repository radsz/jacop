/*
 * PiecewiseLinear.java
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

package org.jacop.floats.constraints;

import java.util.Arrays;
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.Copyable;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.core.IntDomain;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;

/**
 * PiecewiseLinear states that the point (x, y) lies on the polygonal line through the knots
 * (xKnot[0], yKnot[0]), ..., (xKnot[k-1], yKnot[k-1]): for some segment i, x = xKnot[i] + s
 * (xKnot[i+1] - xKnot[i]) and y = yKnot[i] + s (yKnot[i+1] - yKnot[i]) with s in [0, 1]. With
 * increasing knots this is y = f(x) for the piecewise-linear function f on [xKnot[0], xKnot[k-1]];
 * two equal consecutive x knots give a vertical segment, that is a jump of f. It is MiniZinc's
 * {@code piecewise_linear}, whose decomposition uses a 0/1 variable and a fraction per segment.
 *
 * <p>Propagation is bounds consistency on the union of the segments: each segment is cut to the
 * range of its parameter s that keeps x and y in their domains, and x and y are narrowed to the
 * hull of what remains, with outward rounding. It is the projection rule of the interval constraint
 * propagation of Benhamou and Older, "Applying interval arithmetic to real, integer and boolean
 * constraints" (J. Logic Programming 32, 1997), applied to each segment, and the disjunctive hull
 * of the segments as in the piecewise-linear constraints of CP solvers (Refalo, "Tight cooperation
 * and its application in piecewise linear optimization", CP 1999).
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class PiecewiseLinear extends Constraint
    implements SatisfiedPresent, Copyable<PiecewiseLinear> {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  private final FloatVar x;
  private final FloatVar y;
  private final double[] xKnot;
  private final double[] yKnot;

  /**
   * It constructs a piecewise-linear constraint y = f(x).
   *
   * @param x the argument.
   * @param y the value.
   * @param xKnot the x coordinates of the knots.
   * @param yKnot the y coordinates of the knots, as many as xKnot.
   */
  public PiecewiseLinear(FloatVar x, FloatVar y, double[] xKnot, double[] yKnot) {
    checkInputForNullness(
        new String[] {"x", "y", "xKnot", "yKnot"}, new Object[] {x, y, xKnot, yKnot});
    if (xKnot.length != yKnot.length || xKnot.length == 0) {
      throw new IllegalArgumentException(
          "PiecewiseLinear needs as many x knots as y knots, and at least one, got "
              + xKnot.length
              + " and "
              + yKnot.length);
    }
    for (int i = 0; i < xKnot.length; i++) {
      if (!Double.isFinite(xKnot[i]) || !Double.isFinite(yKnot[i])) {
        throw new IllegalArgumentException("PiecewiseLinear needs finite knots.");
      }
    }
    numberId = idNumber.incrementAndGet();
    this.queueIndex = 0;
    this.x = x;
    this.y = y;
    this.xKnot = Arrays.copyOf(xKnot, xKnot.length);
    this.yKnot = Arrays.copyOf(yKnot, yKnot.length);
    setScope(x, y);
  }

  @Override
  public void consistency(Store store) {
    do {
      store.propagationHasOccurred = false;
      double xLo = Double.POSITIVE_INFINITY;
      double xHi = Double.NEGATIVE_INFINITY;
      double yLo = Double.POSITIVE_INFINITY;
      double yHi = Double.NEGATIVE_INFINITY;
      int segments = Math.max(1, xKnot.length - 1);
      double[] range = new double[2];
      for (int i = 0; i < segments; i++) {
        int j = Math.min(i + 1, xKnot.length - 1);
        range[0] = 0.0;
        range[1] = 1.0;
        if (!cut(range, xKnot[i], xKnot[j], x.min(), x.max())
            || !cut(range, yKnot[i], yKnot[j], y.min(), y.max())) {
          continue;
        }
        // a segment that cut lets pass by its precision step but whose enclosure misses the box
        // keeps the nearest bound of the box
        double sxLo = within(low(xKnot[i], xKnot[j], range), x.min(), x.max());
        double sxHi = within(high(xKnot[i], xKnot[j], range), x.min(), x.max());
        double syLo = within(low(yKnot[i], yKnot[j], range), y.min(), y.max());
        double syHi = within(high(yKnot[i], yKnot[j], range), y.min(), y.max());
        xLo = Math.min(xLo, sxLo);
        xHi = Math.max(xHi, sxHi);
        yLo = Math.min(yLo, syLo);
        yHi = Math.max(yHi, syHi);
      }
      if (xLo > xHi) {
        throw Store.failException;
      }
      x.domain.in(store.level, x, xLo, xHi);
      y.domain.in(store.level, y, yLo, yHi);
    } while (store.propagationHasOccurred);
  }

  /**
   * Narrows the parameter range so that v + s (w - v) stays in [lo, hi]; false when nothing stays.
   * The bounds are widened by a precision step, and the difference w - v, rounded when it is not a
   * double or beyond the largest double, is taken as an interval, so that rounding never cuts a
   * solution: with v = 878.3 and w = 38.5 the rounded difference alone moved the knot w by several
   * of its ulps.
   */
  private static boolean cut(double[] range, double v, double w, double lo, double hi) {
    double eps = Math.max(FloatDomain.epsilon(lo), FloatDomain.epsilon(hi));
    if (v == w) {
      return v >= lo - eps && v <= hi + eps;
    }
    double[] d = difference(v, w);
    double nLo = FloatDomain.down(FloatDomain.down(lo - eps) - v);
    double nHi = FloatDomain.up(FloatDomain.up(hi + eps) - v);
    double sLo = Double.POSITIVE_INFINITY;
    double sHi = Double.NEGATIVE_INFINITY;
    for (double n : new double[] {nLo, nHi}) {
      for (double e : d) {
        double q = n / e;
        if (Double.isNaN(q)) {
          // an unbounded side over an unbounded difference: no limit on s
          sLo = Double.NEGATIVE_INFINITY;
          sHi = Double.POSITIVE_INFINITY;
        } else {
          sLo = Math.min(sLo, q);
          sHi = Math.max(sHi, q);
        }
      }
    }
    range[0] = Math.max(range[0], FloatDomain.down(sLo));
    range[1] = Math.min(range[1], FloatDomain.up(sHi));
    return range[0] <= range[1];
  }

  private static double within(double v, double lo, double hi) {
    return Math.min(Math.max(v, lo), hi);
  }

  /** Encloses the exact difference w - v, v != w, in the doubles of the same sign around it. */
  private static double[] difference(double v, double w) {
    double d = w - v;
    if (Double.isInfinite(d)) {
      return new double[] {Math.copySign(Double.MAX_VALUE, d), d};
    }
    // TwoSum: the rounding error of w + (-v), zero exactly when d is the exact difference
    double bv = d - w;
    double av = d - bv;
    if ((w - av) + (-v - bv) == 0) {
      return new double[] {d, d};
    }
    // the exact difference is nonzero and of the sign of d; a neighbour of d may be 0 only when d
    // is the smallest double, which is exact
    return new double[] {Math.nextDown(d), Math.nextUp(d)};
  }

  /** The smallest value of v + s (w - v) over the parameter range, rounded down. */
  private static double low(double v, double w, double[] range) {
    if (v == w) {
      return v;
    }
    double p = Double.POSITIVE_INFINITY;
    for (double s : range) {
      for (double e : difference(v, w)) {
        p = Math.min(p, s == 0 ? 0 : s * e);
      }
    }
    double e = FloatDomain.down(FloatDomain.down(v + FloatDomain.down(p)));
    // the segment lies between its knots
    return Math.max(e, Math.min(v, w));
  }

  /** The largest value of v + s (w - v) over the parameter range, rounded up. */
  private static double high(double v, double w, double[] range) {
    if (v == w) {
      return v;
    }
    double p = Double.NEGATIVE_INFINITY;
    for (double s : range) {
      for (double e : difference(v, w)) {
        p = Math.max(p, s == 0 ? 0 : s * e);
      }
    }
    double e = FloatDomain.up(FloatDomain.up(v + FloatDomain.up(p)));
    return Math.min(e, Math.max(v, w));
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  @Override
  public boolean satisfied() {
    if (!x.singleton() || !y.singleton()) {
      return false;
    }
    double[] range = new double[2];
    int segments = Math.max(1, xKnot.length - 1);
    for (int i = 0; i < segments; i++) {
      int j = Math.min(i + 1, xKnot.length - 1);
      range[0] = 0.0;
      range[1] = 1.0;
      if (cut(range, xKnot[i], xKnot[j], x.min(), x.max())
          && cut(range, yKnot[i], yKnot[j], y.min(), y.max())) {
        return true;
      }
    }
    return false;
  }

  @Override
  public String toString() {
    return id()
        + " : PiecewiseLinear("
        + x
        + ", "
        + y
        + ", "
        + Arrays.toString(xKnot)
        + ", "
        + Arrays.toString(yKnot)
        + ")";
  }

  @Override
  public PiecewiseLinear copy(VarMap map) {
    return new PiecewiseLinear(map.get(x), map.get(y), xKnot, yKnot);
  }
}
