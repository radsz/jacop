/*
 * FloatOperationConstraints.java This file is part of JaCoP.
 *
 * <p>JaCoP is a Java Constraint Programming solver.
 *
 * <p>Copyright (C) 2000-2026 Krzysztof Kuchcinski and Radoslaw Szymanek
 *
 * <p>This program is free software: you can redistribute it and/or modify it under the terms of the
 * GNU Affero General Public License as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * <p>This program is distributed in the hope that it will be useful, but WITHOUT ANY WARRANTY;
 * without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Affero General Public License for more details.
 *
 * <p>Notwithstanding any other provision of this License, the copyright owners of this work
 * supplement the terms of this License with terms prohibiting misrepresentation of the origin of
 * this work and requiring that modified versions of this work be marked in reasonable ways as
 * different from the original version. This supplement of the license terms is in accordance with
 * Section 7 of GNU Affero General Public License version 3.
 *
 * <p>You should have received a copy of the GNU Affero General Public License along with this
 * program. If not, see http://www.gnu.org/licenses/.
 */

package org.jacop.fz.constraints;

import java.math.BigDecimal;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Set;
import org.jacop.constraints.And;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.IfThen;
import org.jacop.constraints.IfThenElse;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.Or;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.XeqC;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.constraints.AbsPeqR;
import org.jacop.floats.constraints.AcosPeqR;
import org.jacop.floats.constraints.AsinPeqR;
import org.jacop.floats.constraints.AtanPeqR;
import org.jacop.floats.constraints.CeilPeqX;
import org.jacop.floats.constraints.CosPeqR;
import org.jacop.floats.constraints.ExpPeqR;
import org.jacop.floats.constraints.FloorPeqX;
import org.jacop.floats.constraints.HyperbolicPeqR;
import org.jacop.floats.constraints.LinearFloat;
import org.jacop.floats.constraints.LnPeqR;
import org.jacop.floats.constraints.Max;
import org.jacop.floats.constraints.Min;
import org.jacop.floats.constraints.PdivCeqR;
import org.jacop.floats.constraints.PdivQeqR;
import org.jacop.floats.constraints.PeqC;
import org.jacop.floats.constraints.PeqQ;
import org.jacop.floats.constraints.PgtC;
import org.jacop.floats.constraints.PgteqC;
import org.jacop.floats.constraints.PiecewiseLinear;
import org.jacop.floats.constraints.PltC;
import org.jacop.floats.constraints.PlteqC;
import org.jacop.floats.constraints.PmulCeqR;
import org.jacop.floats.constraints.PmulQeqR;
import org.jacop.floats.constraints.PowPeqR;
import org.jacop.floats.constraints.PplusCeqR;
import org.jacop.floats.constraints.PplusQeqR;
import org.jacop.floats.constraints.RoundPeqX;
import org.jacop.floats.constraints.SinPeqR;
import org.jacop.floats.constraints.SqrtPeqR;
import org.jacop.floats.constraints.TanPeqR;
import org.jacop.floats.constraints.XeqP;
import org.jacop.floats.core.FloatVar;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;
import org.jacop.fz.Tables;

/**
 * Generation of set constraints in flatzinc.
 *
 * @author Krzysztof Kuchcinski
 */
class FloatOperationConstraints implements ParserTreeConstants {

  final Support support;
  final Store store;

  public FloatOperationConstraints(Support support) {
    this.support = support;
    this.store = support.store;
  }

  void gen_float_abs(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new AbsPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_acos(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new AcosPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_asin(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new AsinPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_atan(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new AtanPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_cos(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new CosPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_exp(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new ExpPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_ln(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new LnPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_log10(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    FloatVar tmp = new FloatVar(store, -1e150, 1e150);
    support.pose(new LnPeqR(support.getFloatVariable(p1), tmp));
    support.pose(new PdivCeqR(tmp, Math.log(10), support.getFloatVariable(p2)));
  }

  void gen_float_log2(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    FloatVar tmp = new FloatVar(store, -1e150, 1e150);
    support.pose(new LnPeqR(support.getFloatVariable(p1), tmp));
    support.pose(new PdivCeqR(tmp, Math.log(2), support.getFloatVariable(p2)));
  }

  /**
   * Posts f(x) = y for a hyperbolic function f, or x = f(y) for its inverse (asinh, acosh with y
   * &gt;= 0, atanh).
   */
  private void hyperbolic(SimpleNode node, HyperbolicPeqR.Function function, boolean inverse) {
    FloatVar x = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    FloatVar y = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    if (inverse) {
      if (function == HyperbolicPeqR.Function.COSH) {
        support.pose(new PgteqC(y, 0.0));
      }
      support.pose(new HyperbolicPeqR(y, function, x));
    } else {
      support.pose(new HyperbolicPeqR(x, function, y));
    }
  }

  void gen_jacop_piecewise_linear(SimpleNode node) {
    FloatVar x = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    FloatVar y = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    double[] xKnot = support.getFloatArray((SimpleNode) node.jjtGetChild(2));
    double[] yKnot = support.getFloatArray((SimpleNode) node.jjtGetChild(3));
    support.pose(new PiecewiseLinear(x, y, xKnot, yKnot));
  }

  void gen_float_sinh(SimpleNode node) {
    hyperbolic(node, HyperbolicPeqR.Function.SINH, false);
  }

  void gen_float_cosh(SimpleNode node) {
    hyperbolic(node, HyperbolicPeqR.Function.COSH, false);
  }

  void gen_float_tanh(SimpleNode node) {
    hyperbolic(node, HyperbolicPeqR.Function.TANH, false);
  }

  void gen_float_asinh(SimpleNode node) {
    hyperbolic(node, HyperbolicPeqR.Function.SINH, true);
  }

  void gen_float_acosh(SimpleNode node) {
    hyperbolic(node, HyperbolicPeqR.Function.COSH, true);
  }

  void gen_float_atanh(SimpleNode node) {
    hyperbolic(node, HyperbolicPeqR.Function.TANH, true);
  }

  void gen_float_sqrt(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new SqrtPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_sin(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new SinPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_tan(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new TanPeqR(support.getFloatVariable(p1), support.getFloatVariable(p2)));
  }

  void gen_float_max(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);
    ASTScalarFlatExpr p3 = (ASTScalarFlatExpr) node.jjtGetChild(2);

    FloatVar v1 = support.getFloatVariable(p1);
    FloatVar v2 = support.getFloatVariable(p2);
    FloatVar v3 = support.getFloatVariable(p3);

    support.pose(new Max(new FloatVar[] {v1, v2}, v3));
  }

  void gen_float_min(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);
    ASTScalarFlatExpr p3 = (ASTScalarFlatExpr) node.jjtGetChild(2);

    FloatVar v1 = support.getFloatVariable(p1);
    FloatVar v2 = support.getFloatVariable(p2);
    FloatVar v3 = support.getFloatVariable(p3);

    support.pose(new Min(new FloatVar[] {v1, v2}, v3));
  }

  void gen_float_plus(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);
    ASTScalarFlatExpr p3 = (ASTScalarFlatExpr) node.jjtGetChild(2);

    if (p1.getType() == 5) { // p1 int
      posePlusConstant(support.getFloatVariable(p2), support.getFloat(p1), p3);
    } else if (p2.getType() == 5) { // p2 int
      posePlusConstant(support.getFloatVariable(p1), support.getFloat(p2), p3);
    } else {
      support.pose(
          new PplusQeqR(
              support.getFloatVariable(p1),
              support.getFloatVariable(p2),
              support.getFloatVariable(p3)));
    }
  }

  // x + c = z; a constant that is not its decimal (0.1) is the interval of the doubles next to it,
  // which holds the decimal: PplusCeqR on the double would lose the solutions of the decimal
  // relation
  private void posePlusConstant(FloatVar x, double c, ASTScalarFlatExpr p3) {
    FloatVar z = support.getFloatVariable(p3);
    if (Support.isExactDecimal(c)) {
      support.pose(new PplusCeqR(x, c, z));
    } else {
      support.pose(new PplusQeqR(x, support.decimalConstant(c), z));
    }
  }

  // x * c = z; a constant that is not its decimal is the interval of the doubles next to it
  private void poseTimesConstant(FloatVar x, double c, ASTScalarFlatExpr p3) {
    FloatVar z = support.getFloatVariable(p3);
    if (Support.isExactDecimal(c)) {
      support.pose(new PmulCeqR(x, c, z));
    } else {
      support.pose(new PmulQeqR(x, support.decimalConstant(c), z));
    }
  }

  void gen_float_times(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);
    ASTScalarFlatExpr p3 = (ASTScalarFlatExpr) node.jjtGetChild(2);

    if (p1.getType() == 5) { // p1 float
      poseTimesConstant(support.getFloatVariable(p2), support.getFloat(p1), p3);
    } else if (p2.getType() == 5) { // p2 float
      poseTimesConstant(support.getFloatVariable(p1), support.getFloat(p2), p3);
    } else {
      support.pose(
          new PmulQeqR(
              support.getFloatVariable(p1),
              support.getFloatVariable(p2),
              support.getFloatVariable(p3)));
    }
  }

  void gen_float_pow(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);
    ASTScalarFlatExpr p3 = (ASTScalarFlatExpr) node.jjtGetChild(2);

    FloatVar v1 = support.getFloatVariable(p1);
    // the exponent stays the double of a constant, so that it is a constant exponent below
    FloatVar v2 = support.getFloatVariableOfDouble(p2);
    FloatVar v3 = support.getFloatVariable(p3);

    // only a point is a constant exponent: a singleton interval is up to the precision wide, and
    // x^min differs from x^y for the other y in it by more than the precision
    if (v2.min() == v2.max()) {
      powConstantExponent(v1, v2.min(), v3);
      return;
    }

    if (v1.min() < 0 && negativeBasePower(v1, v2, v3)) {
      return;
    }
    if (v1.min() < 0) {
      FzConsole.printlnWarningErr(
          "%% WARNING: constraint float_pow is not defined for negative numbers as first argument"
              + " and a variable exponent (decomposition x^y = exp(y*ln(x))); "
              + v1
              + " has minimal value negative (will be pruned).");
    }
    v1.domain.inMin(store.level, v1, 0.0);
    nonNegativeBasePower(v1, v2, v3);
  }

  // x^y = z for x >= 0
  private void nonNegativeBasePower(FloatVar v1, FloatVar v2, FloatVar v3) {
    if (v1.min() > 0) {
      powByLogarithm(v1, v2, v3);
      return;
    }
    // 0^y is 1 for y = 0, 0 for y > 0 and undefined for y < 0; exp(y*ln(x)) holds for x > 0 only
    v3.domain.inMin(store.level, v3, 0.0);
    FloatVar base = positiveBaseOrOne(v1);
    FloatVar power = new FloatVar(store, 0.0, 1e150);
    powByLogarithm(base, v2, power);
    support.pose(
        new IfThenElse(
            new PgtC(v1, 0),
            new PeqQ(v3, power),
            new IfThenElse(
                new PeqC(v2, 0), new PeqC(v3, 1), new And(new PgtC(v2, 0), new PeqC(v3, 0)))));
  }

  // 2^53: every double from it up is an even integer, and every integer below it is a double
  private static final double EVEN_EXPONENTS = 0x1p53;

  // the largest integer below 2^53
  private static final double LARGEST_EXACT = EVEN_EXPONENTS - 1;

  // an even divisor within the integer range: |k| = PARITY_BASE a + b with 0 <= b < PARITY_BASE
  // has the parity of b, and PARITY_BASE a stays below 2^53 for |k| < 2^53
  private static final int PARITY_BASE = 1 << 28;

  /**
   * Poses x^y = z for a base that may be negative and a variable exponent: a negative base has a
   * power for an integral exponent only, (-1)^k |x|^k, so the exponent is then an integer k whose
   * parity gives the sign of |x|^y. Beyond JaCoP's integer range the parity of k is that of b in
   * |k| = PARITY_BASE a + b, exact below 2^53, and an exponent of absolute value 2^53 or more is an
   * even integer. Returns false, posting nothing, when the exponent holds no integer; a negative
   * base then has no power.
   */
  private boolean negativeBasePower(FloatVar x, FloatVar y, FloatVar z) {
    double low = Math.max(Math.ceil(y.min()), -LARGEST_EXACT);
    double high = Math.min(Math.floor(y.max()), LARGEST_EXACT);
    boolean evenBeyond = y.min() <= -EVEN_EXPONENTS || y.max() >= EVEN_EXPONENTS;
    if (low > high && !evenBeyond) {
      return false;
    }
    FloatVar kf = low > high ? null : new FloatVar(store, low, high);
    IntVar odd = low > high ? null : parity(kf, low, high);
    double m = Math.max(Math.abs(x.min()), Math.abs(x.max()));
    FloatVar abs = new FloatVar(store, 0.0, m);
    support.pose(new AbsPeqR(x, abs));
    FloatVar power = new FloatVar(store, 0.0, 1e150);
    nonNegativeBasePower(abs, y, power);
    if (kf == null) {
      // every exponent is an even integer of absolute value 2^53 or more
      support.pose(new PeqQ(z, power));
      return true;
    }
    FloatVar negative = new FloatVar(store, -1e150, 0.0);
    support.pose(new PmulCeqR(power, -1.0, negative));
    PrimitiveConstraint oddPower = new And(new PltC(x, 0), new XeqC(odd, 1));
    if (evenBeyond || low < IntDomain.MIN_INT || high > IntDomain.MAX_INT) {
      // |z| = |x|^y for either sign: exp(y ln |x|) is off by up to e^(y ulp(ln |x|)) for a
      // huge y, and the sign alone then leaves z far from the power
      support.pose(new AbsPeqR(z, power));
    }
    if (y.min() <= LARGEST_EXACT - 1 && y.max() >= EVEN_EXPONENTS
        || y.max() >= -LARGEST_EXACT + 1 && y.min() <= -EVEN_EXPONENTS) {
      support.pose(new ParityEdge(x, y, support.dictionary));
    }
    if (evenBeyond) {
      // from 2^53 up the exponent is an even integer; below it, it is k. An interval of y one ulp
      // wide counts as a value and may hold two integers there: an odd power narrows y to k
      support.pose(
          new IfThen(
              new PltC(x, 0),
              new Or(
                  new PeqQ(y, kf),
                  new Or(new PgteqC(y, EVEN_EXPONENTS), new PlteqC(y, -EVEN_EXPONENTS)))));
      // 2^53 - 1 .. 2^53 counts as a value too and holds the odd 2^53 - 1 and the even 2^53: a
      // positive power there is that of 2^53 (and of -2^53 at the other end)
      support.pose(
          new IfThen(
              new And(
                  new PrimitiveConstraint[] {
                    new PltC(x, 0), new PgtC(z, 0), new PgtC(y, LARGEST_EXACT - 1)
                  }),
              new PgteqC(y, EVEN_EXPONENTS)));
      support.pose(
          new IfThen(
              new And(
                  new PrimitiveConstraint[] {
                    new PltC(x, 0), new PgtC(z, 0), new PltC(y, -LARGEST_EXACT + 1)
                  }),
              new PlteqC(y, -EVEN_EXPONENTS)));
      oddPower =
          new And(
              new PrimitiveConstraint[] {
                new PltC(x, 0),
                new XeqC(odd, 1),
                new PltC(y, EVEN_EXPONENTS),
                new PgtC(y, -EVEN_EXPONENTS)
              });
    } else {
      support.pose(new IfThen(new PltC(x, 0), new PeqQ(y, kf)));
    }
    support.pose(new IfThenElse(oddPower, new PeqQ(z, negative), new PeqQ(z, power)));
    return true;
  }

  // a 0/1 variable that is the parity of the integers kf in low..high, |low|, |high| < 2^53
  private IntVar parity(FloatVar kf, double low, double high) {
    if (low >= IntDomain.MIN_INT && high <= IntDomain.MAX_INT) {
      // k = 2 h + odd
      IntVar k = new IntVar(store, (int) low, (int) high);
      support.pose(new XeqP(k, kf));
      IntVar h = new IntVar(store, IntDomain.MIN_INT, IntDomain.MAX_INT);
      IntVar odd = new IntVar(store, 0, 1);
      support.pose(new LinearInt(new IntVar[] {k, h, odd}, new int[] {1, -2, -1}, "==", 0));
      return odd;
    }
    // |k| = PARITY_BASE a + b, b = 2 h + odd: on |k| no term reaches 2^53, where a double is
    // no longer every integer
    double maxAbs = Math.max(Math.abs(low), Math.abs(high));
    double minAbs = low <= 0 && high >= 0 ? 0 : Math.min(Math.abs(low), Math.abs(high));
    FloatVar kAbs = new FloatVar(store, minAbs, maxAbs);
    support.pose(new AbsPeqR(kf, kAbs));
    IntVar a =
        new IntVar(
            store, (int) Math.floor(minAbs / PARITY_BASE), (int) Math.floor(maxAbs / PARITY_BASE));
    IntVar b = new IntVar(store, 0, PARITY_BASE - 1);
    FloatVar af = new FloatVar(store, a.min(), a.max());
    FloatVar bf = new FloatVar(store, 0, PARITY_BASE - 1.0);
    support.pose(new XeqP(a, af));
    support.pose(new XeqP(b, bf));
    support.pose(
        new LinearFloat(new FloatVar[] {af, bf, kAbs}, new double[] {PARITY_BASE, 1, -1}, "==", 0));
    IntVar h = new IntVar(store, 0, PARITY_BASE / 2 - 1);
    IntVar odd = new IntVar(store, 0, 1);
    support.pose(new LinearInt(new IntVar[] {b, h, odd}, new int[] {1, -2, -1}, "==", 0));
    return odd;
  }

  /**
   * Notes a solution that may print a wrong exponent: 2^53 - 2 .. 2^53 (or its negation) is an
   * interval one ulp of 2^53 wide, so it counts as a value of y; it holds the even exponents 2^53 -
   * 2 and 2^53 and prints as the odd 2^53 - 1 between them. Once y is that interval while the base
   * may be negative, a completed search proves neither unsatisfiability nor optimality. It prunes
   * nothing.
   */
  static final class ParityEdge extends Constraint {

    private final FloatVar x;
    private final FloatVar y;
    private final Tables dictionary;

    ParityEdge(FloatVar x, FloatVar y, Tables dictionary) {
      super(new Var[] {x, y});
      this.x = x;
      this.y = y;
      this.dictionary = dictionary;
    }

    @Override
    public void consistency(Store store) {
      if (x.min() < 0
          && y.singleton()
          && (y.min() <= LARGEST_EXACT - 1 && y.max() >= EVEN_EXPONENTS
              || y.max() >= -LARGEST_EXACT + 1 && y.min() <= -EVEN_EXPONENTS)
          && dictionary.noteInexactFloatConstraint()) {
        FzConsole.printlnWarningErr(
            "%% WARNING: constraint float_pow of a negative base and an exponent that may be 2^53"
                + " - 2 .. 2^53 (or its negation) cannot tell those exponents apart within the float"
                + " precision; a completed search is reported neither as unsatisfiable nor as"
                + " complete");
      }
    }

    @Override
    public int getDefaultConsistencyPruningEvent() {
      return IntDomain.BOUND;
    }

    @Override
    public String toString() {
      return id() + " : ParityEdge(" + x + ", " + y + ")";
    }
  }

  /**
   * Poses x^c = z for a constant exponent c: a native power propagator (PowPeqR) keeps the sign of
   * the base and the hole around zero of an even power; x^-n is 1 / x^n.
   */
  private void powConstantExponent(FloatVar x, double c, FloatVar z) {
    if (c == 0) {
      // x^0 = 1 for every x, 0^0 included
      z.domain.in(store.level, z, 1.0, 1.0);
      return;
    }
    if (c > 0) {
      support.pose(power(x, c, z));
      return;
    }
    // x^-n = 1 / x^n, undefined for x = 0 (z * x^n = 1 has no solution with x^n = 0); x^n
    // exceeds the 1e150 of the model's variables when z is small (x = 1e100, n = 2)
    FloatVar one = new FloatVar(store, 1.0, 1.0);
    double maxAbs = Math.max(Math.abs(x.min()), Math.abs(x.max()));
    if (Double.isInfinite(Math.pow(maxAbs, -c))) {
      // x^n may even pass Double.MAX_VALUE (x = 1e110, n = 3), which would cut those x; then
      // z = (1 / x)^n, where 1 / x is within the double range for every x with a z: n > 1 here,
      // so |x|^-n <= Double.MAX_VALUE gives |x| >= 1 / Double.MAX_VALUE
      FloatVar r = new FloatVar(store, -Double.MAX_VALUE, Double.MAX_VALUE);
      support.pose(new PmulQeqR(x, r, one));
      support.pose(power(r, -c, z));
      return;
    }
    FloatVar xn = new FloatVar(store, -Double.MAX_VALUE, Double.MAX_VALUE);
    support.pose(power(x, -c, xn));
    support.pose(new PmulQeqR(z, xn, one));
  }

  // x^c = z for c > 0; a c that is not its decimal (0.3) is the interval from its double to the
  // next double on the side of the decimal: x^c on the double alone is off by |ln x| times its
  // rounding error, more than the ulp PowPeqR allows for x = 1e10 (1e10^0.3 = 1000)
  private static PowPeqR power(FloatVar x, double c, FloatVar z) {
    if (Support.isExactDecimal(c)) {
      return new PowPeqR(x, c, z);
    }
    BigDecimal exact = new BigDecimal(c); // NOSONAR the exact binary value is intended
    boolean above = new BigDecimal(Double.toString(c)).compareTo(exact) > 0;
    double low = above ? c : Math.nextDown(c);
    double high = above ? Math.nextUp(c) : c;
    if (Math.floor(low) != Math.floor(high) || low == Math.rint(low)) {
      return new PowPeqR(x, c, z);
    }
    return new PowPeqR(x, low, high, z);
  }

  /**
   * Poses x^y = z as exp(y * ln(x)) = z, which needs x > 0. y * ln(x) exceeds the 1e150 of the
   * model's variables when z is small (x = 1e-100, y = 1e149, z = 0).
   */
  private void powByLogarithm(FloatVar x, FloatVar y, FloatVar z) {
    FloatVar tmp1 = new FloatVar(store, -Double.MAX_VALUE, Double.MAX_VALUE);
    FloatVar tmp2 = new FloatVar(store, -Double.MAX_VALUE, Double.MAX_VALUE);
    support.pose(new LnPeqR(x, tmp1));
    support.pose(new PmulQeqR(tmp1, y, tmp2));
    support.pose(new ExpPeqR(tmp2, z));
  }

  /** A variable equal to x when x > 0 and to 1 when x = 0 (for x >= 0). */
  private FloatVar positiveBaseOrOne(FloatVar x) {
    FloatVar base = new FloatVar(store, Double.MIN_VALUE, Math.max(1.0, x.max()));
    support.pose(new IfThenElse(new PgtC(x, 0), new PeqQ(x, base), new PeqC(base, 1)));
    return base;
  }

  // not supported any longer
  void gen_float_div(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);
    ASTScalarFlatExpr p3 = (ASTScalarFlatExpr) node.jjtGetChild(2);

    PdivQeqR division =
        new PdivQeqR(divArgument(p1), divArgument(p2), support.getFloatVariable(p3));
    division.setZeroCutListener(this::noteZeroCut);
    support.pose(division);
  }

  // the divisions that cut a bound 0 of a divisor not known then to hold an underflowed value
  private final Set<PdivQeqR> laterCheckedCuts = Collections.newSetFromMap(new IdentityHashMap<>());

  // a cut of a bound 0 of a divisor that may hold an underflowed value (exp(-800), 1e-200 *
  // 1e-200) may remove every solution. The divisor's operation may be posted after the division,
  // or its arguments bounded later, so a cut not known to be one is checked again at the claim
  private void noteZeroCut(PdivQeqR division) {
    if (division.divisorMayHoldUnderflow()) {
      warnUnderflowCut();
    } else if (laterCheckedCuts.add(division)) {
      support.dictionary.noteInexactFloatCheck(
          () -> division.divisorMayHaveUnderflowed() && warnUnderflowCut());
    }
  }

  private boolean warnUnderflowCut() {
    if (support.dictionary.noteInexactFloatConstraint()) {
      FzConsole.printlnWarningErr(
          "%% WARNING: constraint float_div removed 0 from a divisor that may hold a value"
              + " below 4.9e-324 (an underflowed exp, product, quotient or power); a"
              + " completed search is reported neither as unsatisfiable nor as complete");
    }
    return true;
  }

  // a literal that is not its decimal (0.009) is the interval of the doubles next to it, which
  // holds the decimal, as for float_times: the double alone loses the solutions of the decimal
  // relation, x / 0.009 = -214 with x = -1.926
  private FloatVar divArgument(ASTScalarFlatExpr p) {
    if (p.getType() == 5 && !Support.isExactDecimal(support.getFloat(p))) {
      return support.decimalConstant(support.getFloat(p));
    }
    return support.getFloatVariable(p);
  }

  // a constant argument of float_round, float_floor and float_ceil is the point of its double. The
  // doubles next to it, which hold its decimal for the other constraints, reach the next integer
  // or half: float_round(0.49999999999999994, g) gave g = 0 and g = 1. A literal whose double is
  // itself an integer or a half takes the result of that double (8388608.4999999991 parses to
  // 8388608.5 and rounds to 8388609), as before
  private FloatVar roundingArgument(ASTScalarFlatExpr p) {
    return support.getFloatVariableOfDouble(p);
  }

  void gen_float_round(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new RoundPeqX(roundingArgument(p1), support.getVariable(p2)));
  }

  void gen_float_floor(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new FloorPeqX(roundingArgument(p1), support.getVariable(p2)));
  }

  void gen_float_ceil(SimpleNode node) {
    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    support.pose(new CeilPeqX(roundingArgument(p1), support.getVariable(p2)));
  }
}
