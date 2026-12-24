/*
 * PdivQeqR.java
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

import java.util.function.Consumer;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;

/**
 * Constraint P / Q = R for floats.
 *
 * <p>Boundary consistency is used.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class PdivQeqR extends PmulQeqR {

  /**
   * It constructs a constraint P / Q = R.
   *
   * @param p variable p.
   * @param q variable q.
   * @param r variable r.
   */
  public PdivQeqR(FloatVar p, FloatVar q, FloatVar r) {
    super(r, q, p);
  }

  @Override
  public void consistency(Store store) {
    // P / Q = R is decomposed as R * Q = P, which accepts Q = 0 with P = 0 and any R, so 0 is
    // removed from the bounds of Q (repeated when the product pruning moves a bound of Q to 0)
    do {
      // only the point 0: a singleton interval around 0 is up to the precision wide and its
      // values beside 0 may divide p into r
      if (q.min() == 0.0 && q.max() == 0.0) {
        throw Store.failException;
      }
      if (q.min() == 0.0) {
        noteZeroCut();
        q.domain.inMin(store.level, q, FloatDomain.next(0.0));
      }
      if (q.max() == 0.0) {
        noteZeroCut();
        q.domain.inMax(store.level, q, FloatDomain.previous(0.0));
      }
      super.consistency(store);
    } while (q.min() == 0.0 || q.max() == 0.0);
  }

  // called when a bound 0 of the divisor is moved off 0
  private Consumer<PdivQeqR> zeroCutListener;

  /**
   * Sets what is called with this constraint each time consistency moves a bound 0 of the divisor
   * to 4.9e-324 (or -4.9e-324). The cut removes the reals of (0, 4.9e-324) that the bound 0 stands
   * for, which may hold every solution when the divisor is an underflowed result: exp(p1) / exp(p2)
   * with p1 = -800 and p2 = -799 fails. {@link #divisorMayHoldUnderflow()} tells whether that may
   * be so; a search that used such a cut proves neither unsatisfiability nor optimality.
   *
   * @param listener the action called at each cut, or null for none.
   */
  public void setZeroCutListener(Consumer<PdivQeqR> listener) {
    zeroCutListener = listener;
  }

  private void noteZeroCut() {
    if (zeroCutListener != null) {
      zeroCutListener.accept(this);
    }
  }

  /**
   * Tells whether the divisor is the result of an operation whose real value may lie in (0,
   * 4.9e-324) within the current bounds of its arguments: an exp of an argument below about -744.4,
   * or a product, quotient or power of arguments away from 0 whose magnitude may be that small. A
   * result of arguments that reach 0 is taken, as any variable, to be 0 rather than smaller than
   * 4.9e-324. Every constraint ever attached to the divisor is looked at, so the answer may change
   * as constraints are imposed and bounds narrowed.
   *
   * @return true if a cut of a bound 0 of the divisor may remove an underflowed value.
   */
  public boolean divisorMayHoldUnderflow() {
    return mayHoldUnderflow(q);
  }

  /**
   * Tells, after a cut of a bound 0 of the divisor, whether the divisor is the result of an
   * operation whose real value may lie in (0, 4.9e-324): an exp of an argument down to about -744.4
   * (the cut itself raises it to there), or a product or power of arguments whose magnitudes,
   * bounded by their domains and by their comparisons with constants, give only values below half
   * of 4.9e-324. The cut raises the least magnitude of the arguments, so their greatest magnitudes
   * are used: the answer does not depend on whether the operation or the bounds of its arguments
   * were imposed before or after the cut.
   *
   * @return true if the cut may have removed an underflowed value of the divisor.
   */
  public boolean divisorMayHaveUnderflowed() {
    if (q.dom().modelConstraints == null) {
      return false;
    }
    for (Constraint[] event : q.dom().modelConstraints) {
      if (event == null) {
        continue;
      }
      for (Constraint c : event) {
        if (c != null && c != this && resultUnderflowedBefore(c, q)) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean resultUnderflowedBefore(Constraint c, FloatVar v) {
    switch (c) {
      case ExpPeqR exp -> {
        return exp.q == v && exp.p != v && exp.p.min() < LN_MIN_VALUE + 1e-9;
      }
      case PdivQeqR ignored -> {
        return false;
      }
      case PmulQeqR mul -> {
        return mul.r == v
            && mul.p != v
            && mul.q != v
            && excludesZero(mul.p)
            && excludesZero(mul.q)
            && belowLeastDouble(greatestBound(mul.p), greatestBound(mul.q));
      }
      case PdivCeqR ignored -> {
        return false;
      }
      case PmulCeqR mul -> {
        return mul.r == v
            && mul.p != v
            && excludesZero(mul.p)
            && belowLeastDouble(greatestBound(mul.p), Math.abs(mul.c));
      }
      case PowPeqR pow -> {
        double base = greatestBound(pow.p);
        return pow.r == v
            && pow.p != v
            && pow.n > 0
            && excludesZero(pow.p)
            && pow.n * Math.log(base) < LN_MIN_VALUE - Math.log(2);
      }
      default -> {
        return false;
      }
    }
  }

  // whether 0 < a * b < 2^-1075, half of 4.9e-324, for the greatest magnitudes a and b of two
  // factors, so that every product of their values rounds to 0. A cut that raised a factor keeps
  // the greatest product at 4.9e-324 or more, which tells a product that underflows by itself
  // from one that the cut pushed off 0 (y * y with y in 0..0.001)
  private static boolean belowLeastDouble(double a, double b) {
    return a > 0.0 && b > 0.0 && Math.scalb(a, 600) * Math.scalb(b, 475) < 1.0;
  }

  // a factor whose domain holds 0 is taken to be 0, as for a cut of a divisor that is no result
  private static boolean excludesZero(FloatVar v) {
    return v.min() > 0.0 || v.max() < 0.0;
  }

  // the greatest magnitude of v given its domain and its comparisons with constants; a lower
  // bound of the domain may have been raised by the cut, the constants were not
  private static double greatestBound(FloatVar v) {
    double low = v.min();
    double high = v.max();
    double lowConstant = Double.NEGATIVE_INFINITY;
    boolean lowGiven = false;
    if (v.dom().modelConstraints != null) {
      for (Constraint[] event : v.dom().modelConstraints) {
        if (event == null) {
          continue;
        }
        for (Constraint c : event) {
          if (c instanceof AbstractPcompC comparison && comparison.p == v) {
            if (c instanceof PlteqC || c instanceof PltC || c instanceof PeqC) {
              high = Math.min(high, comparison.c);
            }
            if (c instanceof PgteqC || c instanceof PgtC || c instanceof PeqC) {
              lowConstant = Math.max(lowConstant, comparison.c);
              lowGiven = true;
            }
          }
        }
      }
    }
    if (lowGiven) {
      low = lowConstant;
    }
    return Math.max(Math.abs(low), Math.abs(high));
  }

  // whether v is the result of another constraint whose arguments are away from 0, so that its
  // real value is not 0, while it may lie in (0, 4.9e-324) within their current bounds. A result of
  // arguments reaching 0 is taken, as any variable, to be 0 rather than smaller than 4.9e-324.
  // Every constraint ever attached to v is looked at
  private boolean mayHoldUnderflow(FloatVar v) {
    if (v.dom().modelConstraints == null) {
      return false;
    }
    for (Constraint[] event : v.dom().modelConstraints) {
      if (event == null) {
        continue;
      }
      for (Constraint c : event) {
        if (c != null && c != this && resultMayUnderflow(c, v)) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean resultMayUnderflow(Constraint c, FloatVar v) {
    switch (c) {
      case ExpPeqR exp -> {
        // a cut q >= 4.9e-324 itself moves p up to about LN_MIN_VALUE
        return exp.q == v && exp.p != v && exp.p.min() < LN_MIN_VALUE + 1e-9;
      }
      case PdivQeqR div -> {
        // field p is the quotient, r the numerator and q the divisor
        return div.p == v
            && div.r != v
            && div.q != v
            && div.r != div.q
            && awayFromZero(div.r)
            && underflows(least(div.r) / greatest(div.q));
      }
      case PmulQeqR mul -> {
        return mul.r == v
            && mul.p != v
            && mul.q != v
            && awayFromZero(mul.p)
            && awayFromZero(mul.q)
            && underflows(least(mul.p) * least(mul.q));
      }
      case PdivCeqR div -> {
        // field p is the quotient and r the numerator
        return div.p == v
            && div.r != v
            && awayFromZero(div.r)
            && underflows(least(div.r) / Math.abs(div.c));
      }
      case PmulCeqR mul -> {
        return mul.r == v
            && mul.p != v
            && awayFromZero(mul.p)
            && underflows(least(mul.p) * Math.abs(mul.c));
      }
      case PowPeqR pow -> {
        return pow.r == v
            && pow.p != v
            && awayFromZero(pow.p)
            && underflows(Math.pow(pow.n > 0 ? least(pow.p) : greatest(pow.p), pow.n));
      }
      default -> {
        return false;
      }
    }
  }

  // exp(p) is below the least positive double for p below it
  private static final double LN_MIN_VALUE = Math.log(Double.MIN_VALUE);

  // whether a least magnitude computed in double may be the rounding of a real below 4.9e-324: a
  // result of normal magnitude is within a few ulps of the real, far above it
  private static boolean underflows(double leastMagnitude) {
    return leastMagnitude < Double.MIN_NORMAL;
  }

  // a bound of 4.9e-324 is taken for 0: it is where a division moves a bound 0 of its divisor
  private static boolean awayFromZero(FloatVar v) {
    return v.min() > Double.MIN_VALUE || v.max() < -Double.MIN_VALUE;
  }

  private static double least(FloatVar v) {
    return Math.min(Math.abs(v.min()), Math.abs(v.max()));
  }

  private static double greatest(FloatVar v) {
    return Math.max(Math.abs(v.min()), Math.abs(v.max()));
  }

  @Override
  public boolean satisfied() {
    return !q.domain.contains(0.0) && super.satisfied();
  }

  @Override
  public String toString() {

    return id() + " : PdivQeqR(" + r + ", " + q + ", " + p + " )";
  }

  @Override
  public PdivQeqR copy(VarMap map) {
    PdivQeqR copy = new PdivQeqR(map.get(r), map.get(q), map.get(p));
    copy.zeroCutListener = zeroCutListener;
    return copy;
  }
}
