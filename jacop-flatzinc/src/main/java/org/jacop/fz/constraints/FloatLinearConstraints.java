/*
 * FloatLinearConstraints.java This file is part of JaCoP.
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

import org.jacop.constraints.Reified;
import org.jacop.core.FailException;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.floats.constraints.LinearFloat;
import org.jacop.floats.constraints.PeqQ;
import org.jacop.floats.constraints.PltQ;
import org.jacop.floats.constraints.PlteqQ;
import org.jacop.floats.constraints.PplusCeqR;
import org.jacop.floats.constraints.PplusQeqR;
import org.jacop.floats.core.FloatVar;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;

/**
 * Generation of set constraints in flatzinc.
 *
 * @author Krzysztof Kuchcinski
 */
class FloatLinearConstraints implements ParserTreeConstants {

  final Support support;
  final Store store;
  boolean reified;

  public FloatLinearConstraints(Support support) {
    this.support = support;
    this.store = support.store;
  }

  void gen_float_lin_eq(SimpleNode node) {
    reified = false;
    float_lin_relation(Support.EQ, node);
  }

  void gen_float_lin_eq_reif(SimpleNode node) {
    reified = true;
    float_lin_relation(Support.EQ, node);
  }

  void gen_float_lin_le(SimpleNode node) {
    reified = false;
    float_lin_relation(Support.LE, node);
  }

  void gen_float_lin_le_reif(SimpleNode node) {
    reified = true;
    float_lin_relation(Support.LE, node);
  }

  void gen_float_lin_lt(SimpleNode node) {
    reified = false;
    float_lin_relation(Support.LT, node);
  }

  void gen_float_lin_lt_reif(SimpleNode node) {
    reified = true;
    float_lin_relation(Support.LT, node);
  }

  void gen_float_lin_ne(SimpleNode node) {
    reified = false;
    float_lin_relation(Support.NE, node);
  }

  void gen_float_lin_ne_reif(SimpleNode node) {
    reified = true;
    float_lin_relation(Support.NE, node);
  }

  void float_lin_relation(int operation, SimpleNode node) throws FailException {
    // float_lin_*[_reif] (* = eq | ne | lt | gt | le | ge)

    double[] p1 = support.getFloatArray((SimpleNode) node.jjtGetChild(0));
    FloatVar[] p2 = support.getFloatVarArray((SimpleNode) node.jjtGetChild(1));
    double p3 = support.getFloat((ASTScalarFlatExpr) node.jjtGetChild(2));

    if (p2.length == 0) {
      // the empty sum is the constant test 0 rel p3, which LinearFloat rejects
      boolean holds =
          switch (operation) {
            case Support.EQ -> p3 == 0;
            case Support.NE -> p3 != 0;
            case Support.LT -> 0 < p3;
            case Support.LE -> 0 <= p3;
            default ->
                throw new IllegalArgumentException(
                    "%% ERROR: Constraint floating-point operation not supported.");
          };
      if (reified) {
        IntVar p4 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
        p4.domain.inValue(store.level, p4, holds ? 1 : 0);
      } else if (!holds) {
        throw Store.failException;
      }
      return;
    }

    if (reified) {
      IntVar p4 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
      floatLinRelationReified(operation, p1, p2, p3, p4);
      return;
    }
    floatLinRelationNonReified(operation, p1, p2, p3);
  }

  private void floatLinRelationReified(
      int operation, double[] p1, FloatVar[] p2, double p3, IntVar p4) {
    switch (operation) {
      case Support.EQ:
        support.pose(new Reified(new LinearFloat(p2, p1, "==", p3, true), p4));
        break;
      case Support.NE:
        support.pose(new Reified(new LinearFloat(p2, p1, "!=", p3, true), p4));
        break;
      case Support.LT:
        support.pose(new Reified(new LinearFloat(p2, p1, "<", p3, true), p4));
        break;
      case Support.LE:
        support.pose(new Reified(new LinearFloat(p2, p1, "<=", p3, true), p4));
        break;
      default:
        throw new IllegalArgumentException(
            "%% ERROR: Constraint floating-point operation not supported.");
    }
  }

  private void floatLinRelationNonReified(int operation, double[] p1, FloatVar[] p2, double p3) {
    if (hasInexactConstant(p2)) {
      // a literal among the variables that is not its decimal (0.98): LinearFloat of decimal
      // constants moves it into the sum at its decimal, the dedicated constraints keep its double
      String rel =
          switch (operation) {
            case Support.EQ -> "==";
            case Support.NE -> "!=";
            case Support.LT -> "<";
            case Support.LE -> "<=";
            default ->
                throw new IllegalArgumentException(
                    "%% ERROR: Constraint floating-point operation not supported.");
          };
      support.pose(new LinearFloat(p2, p1, rel, p3, true));
      return;
    }
    switch (operation) {
      case Support.EQ:
        poseFloatLinEq(p1, p2, p3);
        break;
      case Support.NE:
        support.pose(new LinearFloat(p2, p1, "!=", p3, true));
        break;
      case Support.LT:
        poseFloatLinLt(p1, p2, p3);
        break;
      case Support.LE:
        poseFloatLinLe(p1, p2, p3);
        break;
      default:
        throw new IllegalArgumentException(
            "%% ERROR: Constraint floating-point operation not supported.");
    }
  }

  private static boolean hasInexactConstant(FloatVar[] p2) {
    for (FloatVar v : p2) {
      if (v.min() == v.max() && !Support.isExactDecimal(v.min())) {
        return true;
      }
    }
    return false;
  }

  private void poseFloatLinEq(double[] p1, FloatVar[] p2, double p3) {
    if (!Support.isExactDecimal(p3) && p1.length == 2 && Math.abs(p1[0]) == 1 && p1[1] == -p1[0]) {
      // a constant that is not its decimal is the interval of the doubles next to it, which holds
      // the decimal: PplusCeqR on the double would lose the solutions of the decimal relation
      FloatVar c = support.decimalConstant(p3);
      if (p1[0] == 1) {
        support.pose(new PplusQeqR(p2[1], c, p2[0]));
      } else {
        support.pose(new PplusQeqR(p2[0], c, p2[1]));
      }
    } else if (!Support.isExactDecimal(p3) && p1.length == 2 && p1[0] == 1 && p1[1] == 1) {
      support.pose(new PplusQeqR(p2[0], p2[1], support.decimalConstant(p3)));
    } else if (!Support.isExactDecimal(p3)) {
      support.pose(new LinearFloat(p2, p1, "==", p3, true));
    } else if (p1.length == 2 && p1[0] == 1 && p1[1] == -1) {
      if (p3 != 0) {
        support.pose(new PplusCeqR(p2[1], p3, p2[0]));
      } else {
        support.pose(new PeqQ(p2[1], p2[0]));
      }
    } else if (p1.length == 2 && p1[0] == -1 && p1[1] == 1) {
      if (p3 != 0) {
        support.pose(new PplusCeqR(p2[0], p3, p2[1]));
      } else {
        support.pose(new PeqQ(p2[0], p2[1]));
      }
    } else if (p1.length == 2 && p1[0] == 1 && p1[1] == 1) {
      support.pose(new PplusQeqR(p2[0], p2[1], new FloatVar(store, p3, p3)));
    } else {
      support.pose(new LinearFloat(p2, p1, "==", p3, true));
    }
  }

  private void poseFloatLinLt(double[] p1, FloatVar[] p2, double p3) {
    if (p1.length == 2 && p1[0] == 1 && p1[1] == -1 && p3 == 0) {
      support.pose(new PltQ(p2[0], p2[1]));
    } else if (p1.length == 2 && p1[0] == -1 && p1[1] == 1 && p3 == 0) {
      support.pose(new PltQ(p2[1], p2[0]));
    } else {
      support.pose(new LinearFloat(p2, p1, "<", p3, true));
    }
  }

  private void poseFloatLinLe(double[] p1, FloatVar[] p2, double p3) {
    if (p1.length == 2 && p1[0] == 1 && p1[1] == -1 && p3 == 0) {
      support.pose(new PlteqQ(p2[0], p2[1]));
    } else if (p1.length == 2 && p1[0] == -1 && p1[1] == 1 && p3 == 0) {
      support.pose(new PlteqQ(p2[1], p2[0]));
    } else {
      support.pose(new LinearFloat(p2, p1, "<=", p3, true));
    }
  }
}
