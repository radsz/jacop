/*
 * FloatComparisonConstraints.java This file is part of JaCoP.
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
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.floats.constraints.LinearFloat;
import org.jacop.floats.constraints.PeqC;
import org.jacop.floats.constraints.PeqQ;
import org.jacop.floats.constraints.PgtC;
import org.jacop.floats.constraints.PgteqC;
import org.jacop.floats.constraints.PltC;
import org.jacop.floats.constraints.PltQ;
import org.jacop.floats.constraints.PlteqC;
import org.jacop.floats.constraints.PlteqQ;
import org.jacop.floats.constraints.PneqC;
import org.jacop.floats.constraints.PneqQ;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;
import org.jacop.fz.VariablesParameters;

/**
 * Generation of set constraints in flatzinc.
 *
 * @author Krzysztof Kuchcinski
 */
class FloatComparisonConstraints implements ParserTreeConstants {

  final Support support;
  final Store store;
  boolean reified;

  public FloatComparisonConstraints(Support support) {
    this.support = support;
    this.store = support.store;
  }

  void gen_float_eq(SimpleNode node) {
    reified = false;
    float_comparison(Support.EQ, node);
  }

  void gen_float_eq_reif(SimpleNode node) {
    reified = true;
    float_comparison(Support.EQ, node);
  }

  void gen_float_ne(SimpleNode node) {
    reified = false;
    float_comparison(Support.NE, node);
  }

  void gen_float_ne_reif(SimpleNode node) {
    reified = true;
    float_comparison(Support.NE, node);
  }

  void gen_float_le(SimpleNode node) {
    reified = false;
    float_comparison(Support.LE, node);
  }

  void gen_float_le_reif(SimpleNode node) {
    reified = true;
    float_comparison(Support.LE, node);
  }

  void gen_float_lt(SimpleNode node) {
    reified = false;
    float_comparison(Support.LT, node);
  }

  void gen_float_lt_reif(SimpleNode node) {
    reified = true;
    float_comparison(Support.LT, node);
  }

  void float_comparison(int operation, SimpleNode node) {

    ASTScalarFlatExpr p1 = (ASTScalarFlatExpr) node.jjtGetChild(0);
    ASTScalarFlatExpr p2 = (ASTScalarFlatExpr) node.jjtGetChild(1);

    if (reified) {
      ASTScalarFlatExpr p3 = (ASTScalarFlatExpr) node.jjtGetChild(2);
      IntVar v3 = support.getVariable(p3);
      if (isConstant(p1) && isConstant(p2)) {
        // two constants: their doubles are ordered as their decimals
        double c1 = support.getFloat(p1);
        double c2 = support.getFloat(p2);
        boolean holds =
            switch (operation) {
              case Support.EQ -> c1 == c2;
              case Support.NE -> c1 != c2;
              case Support.LT -> c1 < c2;
              case Support.LE -> c1 <= c2;
              default -> throw new RuntimeException("Internal error in " + getClass().getName());
            };
        v3.domain.in(store.level, v3, holds ? 1 : 0, holds ? 1 : 0);
        return;
      }
      PrimitiveConstraint c = floatComparisonReifiedConstraint(operation, p1, p2, v3);
      if (c != null) {
        support.pose(new Reified(c, v3));
      }
      return;
    }

    floatComparisonNonReified(operation, p1, p2);
  }

  // a float literal or a float parameter: compared as its double, which stands for its decimal
  private boolean isConstant(ASTScalarFlatExpr p) {
    return p.getType() == 5
        || (p.getType() == 2 && support.dictionary.getFloatVariable(p.getIdent()) == null);
  }

  /**
   * Returns the constraint to reify, or null if the case was already fully handled (domain updates
   * and return).
   */
  private PrimitiveConstraint floatComparisonReifiedConstraint(
      int operation, ASTScalarFlatExpr p1, ASTScalarFlatExpr p2, IntVar v3) {
    // a constant that is not its decimal: the row x rel c of the decimal, widened by its rounding
    // error as float_lin rows are
    if (isConstant(p2) && !Support.isExactDecimal(support.getFloat(p2))) {
      return decimalComparison(operation, support.getFloatVariable(p1), 1, support.getFloat(p2));
    }
    if (isConstant(p1) && !Support.isExactDecimal(support.getFloat(p1))) {
      return decimalComparison(operation, support.getFloatVariable(p2), -1, -support.getFloat(p1));
    }
    if (isConstant(p2)) {
      FloatVar v1 = support.getFloatVariable(p1);
      double i2 = support.getFloat(p2);
      return floatComparisonReifiedVarFloat(operation, v1, i2, v3);
    }
    if (isConstant(p1)) {
      FloatVar v2 = support.getFloatVariable(p2);
      double i1 = support.getFloat(p1);
      return floatComparisonReifiedFloatVar(operation, v2, i1, v3);
    }
    FloatVar v1 = support.getFloatVariable(p1);
    FloatVar v2 = support.getFloatVariable(p2);
    return switch (operation) {
      case Support.EQ -> new PeqQ(v1, v2);
      case Support.NE -> new PneqQ(v1, v2);
      case Support.LT -> new PltQ(v1, v2);
      case Support.LE -> new PlteqQ(v1, v2);
      default -> throw new RuntimeException("Internal error in " + getClass().getName());
    };
  }

  // w * v rel c as a float_lin row of decimal constants
  private static PrimitiveConstraint decimalComparison(
      int operation, FloatVar v, double w, double c) {
    String rel =
        switch (operation) {
          case Support.EQ -> "==";
          case Support.NE -> "!=";
          case Support.LT -> "<";
          case Support.LE -> "<=";
          default -> throw new IllegalArgumentException("Internal error in float comparison");
        };
    return new LinearFloat(new FloatVar[] {v}, new double[] {w}, rel, c, true);
  }

  // the sign of the double c minus the decimal it stands for (0 when c is its decimal)
  private static int aboveDecimal(double c) {
    return Double.isFinite(c)
        ? new BigDecimal(c).compareTo(new BigDecimal(Double.toString(c))) // NOSONAR exact value
        : 0;
  }

  /** Returns the constraint to reify, or null if already fully handled. */
  private PrimitiveConstraint floatComparisonReifiedVarFloat(
      int operation, FloatVar v1, double i2, IntVar v3) {
    return switch (operation) {
      case Support.EQ -> floatComparisonReifiedVarFloatEq(v1, i2, v3);
      case Support.NE -> floatComparisonReifiedVarFloatNe(v1, i2, v3);
      case Support.LT -> floatComparisonReifiedVarFloatLt(v1, i2, v3);
      case Support.LE -> floatComparisonReifiedVarFloatLe(v1, i2, v3);
      default -> throw new RuntimeException("Internal error in " + getClass().getName());
    };
  }

  private PrimitiveConstraint floatComparisonReifiedVarFloatEq(FloatVar v1, double i2, IntVar v3) {
    if (v1.min() > i2 || v1.max() < i2) {
      v3.domain.in(store.level, v3, 0, 0);
      return null;
    }
    if (v1.singleton(i2)) {
      v3.domain.in(store.level, v3, 1, 1);
      return null;
    }
    if (v3.max() == 0) {
      removePoint(v1, i2);
      return null;
    }
    if (v3.min() == 1) {
      v1.domain.in(store.level, v1, i2, i2);
      return null;
    }
    return new PeqC(v1, i2);
  }

  private PrimitiveConstraint floatComparisonReifiedVarFloatNe(FloatVar v1, double i2, IntVar v3) {
    if (v1.min() > i2 || v1.max() < i2) {
      v3.domain.in(store.level, v3, 1, 1);
      return null;
    }
    if (v1.singleton(i2)) {
      v3.domain.in(store.level, v3, 0, 0);
      return null;
    }
    if (v3.max() == 0) {
      v1.domain.in(store.level, v1, i2, i2);
      return null;
    }
    if (v3.min() == 1) {
      removePoint(v1, i2);
      return null;
    }
    return new PneqC(v1, i2);
  }

  private PrimitiveConstraint floatComparisonReifiedVarFloatLt(FloatVar v1, double i2, IntVar v3) {
    if (v1.max() < i2) {
      v3.domain.in(store.level, v3, 1, 1);
      return null;
    }
    if (v1.min() >= i2) {
      v3.domain.in(store.level, v3, 0, 0);
      return null;
    }
    return new PltC(v1, i2);
  }

  private PrimitiveConstraint floatComparisonReifiedVarFloatLe(FloatVar v1, double i2, IntVar v3) {
    if (v1.max() <= i2) {
      v3.domain.in(store.level, v3, 1, 1);
      return null;
    }
    if (v1.min() > i2) {
      v3.domain.in(store.level, v3, 0, 0);
      return null;
    }
    return new PlteqC(v1, i2);
  }

  /** Returns the constraint to reify, or null if already fully handled. */
  private PrimitiveConstraint floatComparisonReifiedFloatVar(
      int operation, FloatVar v2, double i1, IntVar v3) {
    return switch (operation) {
      case Support.EQ -> floatComparisonReifiedFloatVarEq(v2, i1, v3);
      case Support.NE -> floatComparisonReifiedFloatVarNe(v2, i1, v3);
      case Support.LT -> floatComparisonReifiedFloatVarLt(v2, i1, v3);
      case Support.LE -> floatComparisonReifiedFloatVarLe(v2, i1, v3);
      default -> throw new RuntimeException("Internal error in " + getClass().getName());
    };
  }

  private PrimitiveConstraint floatComparisonReifiedFloatVarEq(FloatVar v2, double i1, IntVar v3) {
    if (v2.min() > i1 || v2.max() < i1) {
      v3.domain.in(store.level, v3, 0, 0);
      return null;
    }
    if (v2.singleton(i1)) {
      v3.domain.in(store.level, v3, 1, 1);
      return null;
    }
    if (v3.max() == 0) {
      removePoint(v2, i1);
      return null;
    }
    if (v3.min() == 1) {
      v2.domain.in(store.level, v2, i1, i1);
      return null;
    }
    return new PeqC(v2, i1);
  }

  private PrimitiveConstraint floatComparisonReifiedFloatVarNe(FloatVar v2, double i1, IntVar v3) {
    if (v2.min() > i1 || v2.max() < i1) {
      v3.domain.in(store.level, v3, 1, 1);
      return null;
    }
    if (v2.singleton(i1)) {
      v3.domain.in(store.level, v3, 0, 0);
      return null;
    }
    return new PneqC(v2, i1);
  }

  private PrimitiveConstraint floatComparisonReifiedFloatVarLt(FloatVar v2, double i1, IntVar v3) {
    if (i1 < v2.min()) {
      v3.domain.in(store.level, v3, 1, 1);
      return null;
    }
    if (i1 >= v2.max()) {
      v3.domain.in(store.level, v3, 0, 0);
      return null;
    }
    return new PgtC(v2, i1);
  }

  private PrimitiveConstraint floatComparisonReifiedFloatVarLe(FloatVar v2, double i1, IntVar v3) {
    if (i1 <= v2.min()) {
      v3.domain.in(store.level, v3, 1, 1);
      return null;
    }
    if (i1 > v2.max()) {
      v3.domain.in(store.level, v3, 0, 0);
      return null;
    }
    return new PgteqC(v2, i1);
  }

  private void floatComparisonNonReified(
      int operation, ASTScalarFlatExpr p1, ASTScalarFlatExpr p2) {
    boolean p1Float = isConstant(p1);
    if (p1Float && (p2.getType() == 0 || p2.getType() == 1 || isConstant(p2))) {
      floatComparisonNonReifiedTwoConstants(operation, support.getFloat(p1), support.getFloat(p2));
      return;
    }
    if (p1Float) {
      floatComparisonNonReifiedFloatVar(
          operation, support.getFloat(p1), support.getFloatVariable(p2));
      return;
    }
    if (isConstant(p2)) {
      floatComparisonNonReifiedVarFloat(
          operation, support.getFloatVariable(p1), support.getFloat(p2));
      return;
    }
    FloatVar v1 = support.getFloatVariable(p1);
    FloatVar v2 = support.getFloatVariable(p2);
    floatComparisonNonReifiedVarVar(operation, v1, v2);
  }

  private void floatComparisonNonReifiedTwoConstants(int operation, double i1, double i2) {
    switch (operation) {
      case Support.EQ:
        if (i1 != i2) {
          throw Store.failException;
        }
        break;
      case Support.NE:
        if (i1 == i2) {
          throw Store.failException;
        }
        break;
      case Support.LT:
        if (i1 >= i2) {
          throw Store.failException;
        }
        break;
      case Support.LE:
        if (i1 > i2) {
          throw Store.failException;
        }
        break;
      default:
        throw new RuntimeException("Internal error in " + getClass().getName());
    }
  }

  // restricts v to min..max; a constant beyond JaCoP's float range leaves no value (with
  // assertions on, the domain refuses an empty interval instead of failing)
  private void within(FloatVar v, double min, double max) {
    if (min > max) {
      throw Store.failException;
    }
    v.domain.in(store.level, v, min, max);
  }

  // a constant that is not its decimal (0.1) stands for the decimal: equal to it are the doubles
  // next to it, which hold the decimal (and print as it), and a bound moves to the double on the
  // other side of the decimal when the double of the constant is on the wrong side of it, but
  // never to zero: a nonzero decimal is not 0.0 (x <= -5.0e-324 is x <= -4.9E-324), and the doubles
  // next to +-4.9e-324 also hold zero, which the decimal row of the equality excludes
  private void floatComparisonNonReifiedFloatVar(int operation, double i1, FloatVar v2) {
    int above = aboveDecimal(i1);
    switch (operation) {
      case Support.EQ:
        if (above != 0) {
          v2.domain.in(store.level, v2, Math.nextDown(i1), Math.nextUp(i1));
          if (Support.nextToZero(i1)) {
            support.pose(Support.decimalEquality(v2, i1));
          }
        } else {
          v2.domain.in(store.level, v2, i1, i1);
        }
        break;
      case Support.NE:
        removePoint(v2, i1);
        break;
      case Support.LT:
        within(v2, above > 0 ? i1 : FloatDomain.next(i1), VariablesParameters.MAX_FLOAT);
        break;
      case Support.LE:
        within(v2, above > 0 ? Support.nextDownSameSign(i1) : i1, VariablesParameters.MAX_FLOAT);
        break;
      default:
        throw new RuntimeException("Internal error in " + getClass().getName());
    }
  }

  private void floatComparisonNonReifiedVarFloat(int operation, FloatVar v1, double i2) {
    int above = aboveDecimal(i2);
    switch (operation) {
      case Support.EQ:
        if (above != 0) {
          v1.domain.in(store.level, v1, Math.nextDown(i2), Math.nextUp(i2));
          if (Support.nextToZero(i2)) {
            support.pose(Support.decimalEquality(v1, i2));
          }
        } else {
          v1.domain.in(store.level, v1, i2, i2);
        }
        break;
      case Support.NE:
        removePoint(v1, i2);
        break;
      case Support.LT:
        within(v1, VariablesParameters.MIN_FLOAT, above < 0 ? i2 : FloatDomain.previous(i2));
        break;
      case Support.LE:
        within(v1, VariablesParameters.MIN_FLOAT, above < 0 ? Support.nextUpSameSign(i2) : i2);
        break;
      default:
        throw new RuntimeException("Internal error in " + getClass().getName());
    }
  }

  private void floatComparisonNonReifiedVarVar(int operation, FloatVar v1, FloatVar v2) {
    switch (operation) {
      case Support.EQ:
        support.pose(new PeqQ(v1, v2));
        break;
      case Support.NE:
        support.pose(new PneqQ(v1, v2));
        break;
      case Support.LT:
        support.pose(new PltQ(v1, v2));
        break;
      case Support.LE:
        support.pose(new PlteqQ(v1, v2));
        break;
      default:
        throw new RuntimeException("Internal error in " + getClass().getName());
    }
  }

  // floats within the precision of each other are equal (PeqC.satisfied, PneqC.consistency): a
  // domain within the precision of c is c, so removing the point c fails there instead of
  // splitting the domain into two intervals around it
  private void removePoint(FloatVar v, double c) {
    if (v.singleton(c)) {
      throw Store.failException;
    }
    v.domain.inComplement(store.level, v, c);
  }
}
