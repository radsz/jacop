/*
 * LinearConstraints.java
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

package org.jacop.fz.constraints;

import java.util.Arrays;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Set;
import java.util.stream.IntStream;
import org.jacop.constraints.AndBoolSimple;
import org.jacop.constraints.Implies;
import org.jacop.constraints.LinearBool;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.LinearIntDom;
import org.jacop.constraints.Not;
import org.jacop.constraints.OrBoolSimple;
import org.jacop.constraints.OrBoolVector;
import org.jacop.constraints.OrBoolWatched;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.constraints.Sum;
import org.jacop.constraints.SumBool;
import org.jacop.constraints.SumInt;
import org.jacop.constraints.SumWeight;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.XgteqC;
import org.jacop.constraints.XltY;
import org.jacop.constraints.XlteqC;
import org.jacop.constraints.XlteqY;
import org.jacop.constraints.XmulCeqZ;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.XorBool;
import org.jacop.constraints.XplusCeqZ;
import org.jacop.constraints.XplusClteqZ;
import org.jacop.constraints.XplusClteqZImplied;
import org.jacop.constraints.XplusCneqZ;
import org.jacop.constraints.XplusYeqC;
import org.jacop.constraints.XplusYeqZ;
import org.jacop.constraints.XplusYlteqZ;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;
import org.jacop.lcg.LinearForm;
import org.jacop.satwrapper.SatTranslation;

/**
 * Generation of linear constraints in flatzinc.
 *
 * @author Krzysztof Kuchcinski
 */
class LinearConstraints implements ParserTreeConstants {

  /** The shortest list of a reified all-zero sum posted as {@link OrBoolWatched}. */
  static final int ORBOOL_WATCH_MIN = Integer.getInteger("org.jacop.fz.orBoolWatchMin", 8);

  final Store store;
  final Support support;
  final SatTranslation sat;

  public LinearConstraints(Support support) {
    this.store = support.store;
    this.support = support;
    this.sat = support.sat;
  }

  void gen_bool_lin_eq(SimpleNode node) {

    int[] p1 = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] p2 = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar par3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    // If a linear term contains only constants and can be evaluated
    // check if satisfied and do not generate constraint
    if (par3.min() == par3.max()) {
      Long sum = evaluateConstantLinearTerm(p1, p2);
      if (sum != null) {
        if (sum == par3.min()) {
          return;
        } else {
          throw Store.failException;
        }
      }
    }

    if (allWeightsOne(p1)) {
      poseSumBool(p2, "==", par3);
    } else if (p2.length >= 3
        && boolSum(p2)
        && !Arrays.asList(p2).contains(par3)
        && !sumsExceedInt(p1)) {
      support.pose(
          par3.singleton()
              ? new LinearBool(p2, p1, "==", par3.value())
              : new LinearBool(p2, p1, "==", par3));
    } else {
      if (p2.length < 100) {
        support.pose(new LinearInt(p2, p1, "==", par3));
      } else {
        support.pose(new SumWeight(p2, p1, par3));
      }
    }
  }

  /**
   * Whether the right-hand side of a bool_lin constraint is a variable: the library declares it
   * {@code var int} for every relation, while int_lin takes an int.
   *
   * @param node the constraint node
   * @return true for a variable right-hand side
   */
  boolean boolLinVariableRhs(SimpleNode node) {
    ASTScalarFlatExpr rhs = (ASTScalarFlatExpr) node.jjtGetChild(2);
    return switch (rhs.getType()) {
      case 2 -> support.dictionary.checkInt(rhs.getIdent()) == null;
      case 3 -> support.dictionary.getIntArray(rhs.getIdent()) == null;
      default -> false;
    };
  }

  /**
   * Poses bool_lin with a variable right-hand side c as sum(a * x) - c rel 0, reified by the fourth
   * argument when there is one.
   *
   * @param relation the relation of the row: "==", "!=", "<" or "<="
   * @param node the constraint node
   * @param reified whether the node has a Boolean fourth argument
   */
  void gen_bool_lin_variable_rhs(String relation, SimpleNode node, boolean reified) {
    int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    IntVar[] vars = Arrays.copyOf(x, x.length + 1);
    vars[x.length] = c;
    int[] weights = Arrays.copyOf(a, a.length + 1);
    weights[a.length] = -1;
    LinearInt row = new LinearInt(vars, weights, relation, 0);
    if (reified) {
      support.pose(new Reified(row, support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3))));
    } else {
      support.pose(row);
    }
  }

  void gen_int_lin_eq(SimpleNode node) {
    int_lin_relation(Support.EQ, node);
  }

  void gen_int_lin_eq_reif(SimpleNode node) {
    int_lin_relation_reif(Support.EQ, node);
  }

  void gen_int_lin_eq_imp(SimpleNode node) {
    int_lin_relation_imp(Support.EQ, node);
  }

  void gen_int_lin_ne(SimpleNode node) {
    int_lin_relation(Support.NE, node);
  }

  void gen_int_lin_ne_reif(SimpleNode node) {
    int_lin_relation_reif(Support.NE, node);
  }

  void gen_int_lin_ne_imp(SimpleNode node) {
    int_lin_relation_imp(Support.NE, node);
  }

  void gen_int_lin_lt(SimpleNode node) {
    int_lin_relation(Support.LT, node);
  }

  void gen_int_lin_lt_reif(SimpleNode node) {
    int_lin_relation_reif(Support.LT, node);
  }

  void gen_int_lin_lt_imp(SimpleNode node) {
    int_lin_relation_imp(Support.LT, node);
  }

  void gen_int_lin_le(SimpleNode node) {
    int_lin_relation(Support.LE, node);
  }

  void gen_int_lin_le_reif(SimpleNode node) {
    int_lin_relation_reif(Support.LE, node);
  }

  void gen_int_lin_le_imp(SimpleNode node) {
    int_lin_relation_imp(Support.LE, node);
  }

  void gen_int_lin_gt_imp(SimpleNode node) {
    int_lin_relation_imp(Support.GT, node);
  }

  void gen_int_lin_ge_imp(SimpleNode node) {
    int_lin_relation_imp(Support.GE, node);
  }

  void int_lin_relation_reif(int operation, SimpleNode node) throws FailException {
    int_lin_relation_reif_imp(operation, node, true);
  }

  void int_lin_relation_imp(int operation, SimpleNode node) throws FailException {
    int_lin_relation_reif_imp(operation, node, false);
  }

  void linearImplied(int operation, int[] a, IntVar[] x, int c, IntVar b) {
    switch (operation) {
      case Support.EQ -> intLinReifEq(a, x, c, b, false, 0, false);
      case Support.NE -> intLinReifNe(a, x, c, b, false);
      case Support.LE -> intLinReifLe(a, x, c, b, false);
      default -> throw new IllegalArgumentException("relation " + operation);
    }
  }

  private void int_lin_relation_reif_imp(int operation, SimpleNode node, boolean isReified)
      throws FailException {

    int[] p1 = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] p2 = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    LinearOverlapDetector.Rewrite rewrite = support.linearRewrites.get(node);
    if (rewrite != null) {
      p1 = rewrite.coefficients();
      p2 = rewrite.vars();
    }
    int p3 = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    boolean p2Fixed = allConstants(p2);
    long s = 0;
    if (p2Fixed) {
      for (int el = 0; el < p2.length; el++) {
        s += (long) p2[el].min() * p1[el];
      }
    }
    IntVar p4 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));

    FoldedRow folded = foldConstantsBeyondRange(p1, p2, p3);
    Boolean decided =
        folded == null
            ? decidedBeyondInt(operation, p1, p2, p3)
            : decidedBeyondInt(operation, folded.weights(), folded.vars(), folded.c());
    if (decided != null) {
      if (isReified || !decided) {
        p4.domain.inValue(store.level, p4, decided ? 1 : 0);
      }
      return;
    }
    if (folded != null && folded.c() == (int) folded.c()) {
      p1 = folded.weights();
      p2 = folded.vars();
      p3 = (int) folded.c();
      p2Fixed = allConstants(p2);
      s = 0;
    }

    if (p2.length == 0) {
      // the empty sum is the constant test 0 rel p3, which LinearInt rejects
      boolean holds =
          switch (operation) {
            case Support.EQ -> p3 == 0;
            case Support.NE -> p3 != 0;
            case Support.LT -> 0 < p3;
            case Support.LE -> 0 <= p3;
            case Support.GT -> 0 > p3;
            case Support.GE -> 0 >= p3;
            default ->
                throw new IllegalArgumentException(
                    "%% ERROR: Relation in linear constraint not supported.");
          };
      if (isReified) {
        p4.domain.inValue(store.level, p4, holds ? 1 : 0);
      } else if (!holds) {
        p4.domain.inValue(store.level, p4, 0);
      }
      return;
    }

    String atMinValue = p2Fixed ? null : relationAtMinValue(operation, p3);
    if (atMinValue != null) {
      poseReifiedOrImplied(new LinearInt(p2, p1, atMinValue, p3), p4, isReified);
      return;
    }

    switch (operation) {
      case Support.EQ:
        intLinReifEq(p1, p2, p3, p4, p2Fixed, s, isReified);
        return;
      case Support.NE:
        intLinReifNe(p1, p2, p3, p4, isReified);
        return;
      case Support.LT:
        poseReifiedOrImplied(new LinearInt(p2, p1, "<", p3), p4, isReified);
        return;
      case Support.GT:
        if (isReified) {
          throw new IllegalArgumentException(
              "%% ERROR: Relation GT not supported for reified constraint.");
        }
        support.pose(new Implies(p4, new LinearInt(p2, p1, ">", p3)));
        return;
      case Support.GE:
        if (isReified) {
          throw new IllegalArgumentException(
              "%% ERROR: Relation GE not supported for reified constraint.");
        }
        support.pose(new Implies(p4, new LinearInt(p2, p1, ">=", p3)));
        return;
      case Support.LE:
        intLinReifLe(p1, p2, p3, p4, isReified);
        return;
      default:
        throw new IllegalArgumentException(
            "%% ERROR: Relation in linear constraint not supported.");
    }
  }

  private void intLinReifEq(
      int[] p1, IntVar[] p2, int p3, IntVar p4, boolean p2Fixed, long s, boolean isReified) {
    if (p2Fixed) {
      handleIntLinReifEqFixed(p4, p3, s, isReified);
      return;
    }

    if (p1.length == 1) {
      handleIntLinReifEqSingleVar(p1[0], p2[0], p3, p4, isReified);
      return;
    }
    if (p1.length == 2 && handleIntLinReifEqTwoVars(p1, p2, p3, p4, isReified)) {
      return;
    }

    int pos = sumPossible(p1, p3);
    if (pos > -1) {
      IntVar[] vect = createVectorExcluding(p2, pos);
      poseSumBoolOrIntReified(vect, "==", p2[pos], p4, isReified);
    } else if (allWeightsOne(p1)) {
      poseSumBoolOrIntReified(p2, "==", p3, p4, isReified);
    } else if (allWeightsMinusOne(p1)) {
      poseSumBoolOrIntReified(p2, "==", -p3, p4, isReified);
    } else {
      poseReifiedOrImplied(new LinearInt(p2, p1, "==", p3), p4, isReified);
    }
  }

  private void handleIntLinReifEqFixed(IntVar p4, int p3, long s, boolean isReified) {
    if (isReified) {
      p4.domain.inValue(store.level, p4, s == p3 ? 1 : 0);
    } else if (s != p3) {
      p4.domain.inValue(store.level, p4, 0);
    }
  }

  private void handleIntLinReifEqSingleVar(int w, IntVar x, int p3, IntVar p4, boolean isReified) {
    if (w == 1) {
      if (isReified) {
        if (x.min() == 0 && x.max() == 1 && p3 >= 0 && p3 <= 1) {
          if (p3 == 0) {
            support.pose(new XneqY(x, p4));
          } else {
            support.pose(new XeqY(x, p4));
          }
        } else {
          support.pose(support.fzXeqCreified(x, p3, p4));
        }
      } else {
        support.pose(support.fzXeqCimplied(x, p3, p4));
      }
    } else {
      poseReifiedOrImplied(new XmulCeqZ(x, w, support.dictionary.getConstant(p3)), p4, isReified);
    }
  }

  private void handleIntLinReifLeTwoVarsOneMinusOne(
      IntVar x, IntVar y, int p3, IntVar p4, boolean isReified, boolean swapped) {
    if (p3 == 0) {
      if (!swapped) {
        if (isReified) {
          support.pose(new Reified(new XlteqY(x, y), p4));
        } else {
          support.pose(new Implies(p4, new XlteqY(x, y)));
        }
      } else {
        poseReifiedOrImplied(new XlteqY(x, y), p4, isReified);
      }
      return;
    }
    PrimitiveConstraint leqConstraint = new XplusClteqZ(x, -p3, y);
    if (isReified) {
      if (p4.min() == 1) {
        support.pose(leqConstraint);
      } else if (p4.max() == 0) {
        support.pose(new Not(leqConstraint));
      } else if (x.singleton()) {
        support.pose(new Reified(new XgteqC(y, x.value() - p3), p4));
      } else {
        support.pose(new Reified(leqConstraint, p4));
      }
    } else {
      if (x.singleton()) {
        support.pose(new Implies(p4, new XgteqC(y, x.value() - p3)));
      } else {
        support.pose(new XplusClteqZImplied(p4, x, -p3, y));
      }
    }
  }

  private boolean handleIntLinReifEqTwoVars(
      int[] p1, IntVar[] p2, int p3, IntVar p4, boolean isReified) {
    if (p1[0] == 1 && p1[1] == -1) {
      poseReifiedOrImplied(new XplusCeqZ(p2[1], p3, p2[0]), p4, isReified);
      return true;
    }
    if (p1[0] == -1 && p1[1] == 1) {
      poseReifiedOrImplied(new XplusCeqZ(p2[0], p3, p2[1]), p4, isReified);
      return true;
    }
    if (p1[0] == 1 && p1[1] == 1) {
      if (isReified && binaryVar(p2[0]) && binaryVar(p2[1]) && p3 >= 0 && p3 <= 2) {
        if (p3 == 0) {
          support.pose(new Not(new OrBoolSimple(p2[0], p2[1], p4)));
        } else if (p3 == 1) {
          support.pose(new XorBool(new IntVar[] {p2[0], p2[1]}, p4));
        } else {
          support.pose(new AndBoolSimple(p2[0], p2[1], p4));
        }
      } else {
        poseReifiedOrImplied(new XplusYeqC(p2[0], p2[1], p3), p4, isReified);
      }
      return true;
    }
    if (p1[0] == -1 && p1[1] == -1) {
      poseReifiedOrImplied(new XplusYeqC(p2[0], p2[1], -p3), p4, isReified);
      return true;
    }
    return false;
  }

  private void intLinReifNe(int[] p1, IntVar[] p2, int p3, IntVar p4, boolean isReified) {
    if (p1.length == 1 && p1[0] == 1) {
      handleSingleVarNe(p2[0], p3, p4, isReified);
    } else if (p1.length == 1 && p1[0] == -1) {
      handleSingleVarNe(p2[0], -p3, p4, isReified);
    } else if (p1.length == 2 && p1[0] == 1 && p1[1] == -1) {
      handleTwoVarNe(p2[0], p2[1], p3, p4, isReified);
    } else if (p1.length == 2 && p1[0] == -1 && p1[1] == 1) {
      handleTwoVarNe(p2[1], p2[0], p3, p4, isReified);
    } else if (p1.length == 2 && p1[0] == 1 && p1[1] == 1) {
      poseReifiedOrImplied(new Not(new XplusYeqC(p2[0], p2[1], p3)), p4, isReified);
    } else if (p1.length == 2 && p1[0] == -1 && p1[1] == -1) {
      poseReifiedOrImplied(new Not(new XplusYeqC(p2[0], p2[1], -p3)), p4, isReified);
    } else if (allWeightsOne(p1)) {
      poseSumBoolOrIntReified(p2, "!=", p3, p4, isReified);
    } else if (allWeightsMinusOne(p1)) {
      poseSumBoolOrIntReified(p2, "!=", -p3, p4, isReified);
    } else {
      poseReifiedOrImplied(new LinearInt(p2, p1, "!=", p3), p4, isReified);
    }
  }

  /**
   * Long lists use the watched form, which is not woken by each variable fixed to 0; it has no
   * explanation for lazy clause generation, so --lcg keeps Not(OrBoolVector).
   */
  private void poseAllZeroReif(IntVar[] x, IntVar b) {
    if (!support.options.lcg()
        && store.level == 0
        && x.length >= ORBOOL_WATCH_MIN
        && Arrays.stream(x).noneMatch(v -> v == b)) {
      support.pose(new OrBoolWatched(x, b, true));
    } else {
      support.pose(new Not(new OrBoolVector(x, b)));
    }
  }

  private void intLinReifLe(int[] p1, IntVar[] p2, int p3, IntVar p4, boolean isReified) {
    if (p1.length == 2 && p1[0] == 1 && p1[1] == -1) {
      handleIntLinReifLeTwoVarsOneMinusOne(p2[0], p2[1], p3, p4, isReified, false);
      return;
    }
    if (p1.length == 2 && p1[0] == -1 && p1[1] == 1) {
      handleIntLinReifLeTwoVarsOneMinusOne(p2[1], p2[0], p3, p4, isReified, true);
      return;
    }
    if (p1.length == 1 && p1[0] == 1) {
      poseReifiedOrImplied(new XlteqC(p2[0], p3), p4, isReified);
      return;
    }
    if (p1.length == 1 && p1[0] == -1) {
      poseReifiedOrImplied(new XgteqC(p2[0], -p3), p4, isReified);
      return;
    }
    if (boolSum(p2) && p3 == 0 && allPositive(p1)) {
      // very special case: positive weighted sum of 0/1 variables <= 0 =>  (all p2's zero <=>
      // p4)
      if (isReified) {
        // a variable of weight 0 does not take part in the sum
        IntVar[] weighted =
            IntStream.range(0, p2.length)
                .filter(i -> p1[i] != 0)
                .mapToObj(i -> p2[i])
                .toArray(IntVar[]::new);
        if (weighted.length == 0) {
          p4.domain.inValue(store.level, p4, 1);
        } else if (support.options.useSat()) {
          sat.generateAllZeroReif(support.unique(weighted), p4);
        } else {
          poseAllZeroReif(support.unique(weighted), p4);
        }
      } else {
        // This case doesn't exist in _imp version
        support.pose(new Implies(p4, new LinearInt(p2, p1, "<=", p3)));
      }
    } else if (boolSum(p2) && p3 == 0 && allNonPositive(p1)) {
      // very special case: negative weighted sum of 0/1 variables <= 0 =>  (p4 = 1)
      if (isReified) {
        p4.domain.inValue(store.level, p4, 1);
      } else {
        // This case doesn't exist in _imp version
        support.pose(new Implies(p4, new LinearInt(p2, p1, "<=", p3)));
      }
    } else if (allWeightsOne(p1)) {
      IntVar t = support.dictionary.getConstant(p3);
      if (boolSum(p2)) {
        if (isReified && p3 == 0) {
          // all p2's zero <=> p4
          if (support.options.useSat()) {
            sat.generateAllZeroReif(support.unique(p2), p4);
          } else {
            poseAllZeroReif(support.unique(p2), p4);
          }
        } else {
          poseReifiedOrImplied(new SumBool(p2, "<=", t), p4, isReified);
        }
      } else {
        if (isReified) {
          poseReifiedOrImplied(new SumInt(p2, "<=", t), p4, isReified);
        } else {
          if (p2.length == 2) {
            support.pose(new Implies(p4, new XplusYlteqZ(p2[0], p2[1], t)));
          } else {
            poseReifiedOrImplied(new SumInt(p2, "<=", t), p4, isReified);
          }
        }
      }
    } else if (allWeightsMinusOne(p1)) {
      poseSumBoolOrIntReified(p2, ">=", -p3, p4, isReified);
    } else {
      int posLe = sumLePossible(p1, p3);
      int posGe = sumGePossible(p1, p3);
      if (posLe > -1) {
        IntVar[] vect = createVectorExcluding(p2, posLe);
        if (boolSum(vect)) {
          poseReifiedOrImplied(new SumBool(vect, "<=", p2[posLe]), p4, isReified);
        } else if (vect.length == 2) {
          poseReifiedOrImplied(new XplusYlteqZ(vect[0], vect[1], p2[posLe]), p4, isReified);
        } else {
          poseReifiedOrImplied(new SumInt(vect, "<=", p2[posLe]), p4, isReified);
        }
      } else if (posGe > -1) {
        IntVar[] vect = createVectorExcluding(p2, posGe);
        poseSumBoolOrIntReified(vect, ">=", p2[posGe], p4, isReified);
      } else {
        poseReifiedOrImplied(new LinearInt(p2, p1, "<=", p3), p4, isReified);
      }
    }
  }

  void int_lin_relation(int operation, SimpleNode node) throws FailException {

    int[] p1 = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] p2 = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    LinearOverlapDetector.Rewrite rewrite = support.linearRewrites.get(node);
    if (rewrite != null) {
      p1 = rewrite.coefficients();
      p2 = rewrite.vars();
    }
    int p3 = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    if (repeated(p2)) {
      // merged aliases (CommonSubexpressions) can name a variable twice
      Map<IntVar, Long> terms = new LinkedHashMap<>();
      for (int i = 0; i < p2.length; i++) {
        terms.merge(p2[i], (long) p1[i], Long::sum);
      }
      terms.values().removeIf(c -> c == 0);
      // a merged coefficient beyond int is left to the constraint, which merges in long
      if (terms.values().stream().allMatch(c -> c == (int) (long) c)) {
        p2 = terms.keySet().toArray(new IntVar[0]);
        p1 = terms.values().stream().mapToInt(Long::intValue).toArray();
      }
    }

    FoldedRow folded = foldConstantsBeyondRange(p1, p2, p3);
    Boolean decided =
        folded == null
            ? decidedBeyondInt(operation, p1, p2, p3)
            : decidedBeyondInt(operation, folded.weights(), folded.vars(), folded.c());
    if (decided != null) {
      if (!decided) {
        throw Store.failException;
      }
      return;
    }
    if (folded != null && folded.c() == (int) folded.c()) {
      p1 = folded.weights();
      p2 = folded.vars();
      p3 = (int) folded.c();
    }

    Long s = evaluateConstantLinearTerm(p1, p2);
    boolean p2Fixed = s != null;

    String atMinValue = p2Fixed ? null : relationAtMinValue(operation, p3);
    if (atMinValue != null) {
      support.pose(new LinearInt(p2, p1, atMinValue, p3));
      return;
    }

    if (!p2Fixed && (operation == Support.EQ || operation == Support.LE)) {
      recordUnitSum(p1, p2, p3, operation == Support.EQ);
      if (rewrite != null && p2.length == 1) {
        support.dictionary.addOverlapUnitRow(
            new LinearForm(
                p2,
                new long[] {p1[0]},
                p3,
                operation == Support.EQ ? LinearForm.EQ : LinearForm.LE));
      }
    }

    switch (operation) {
      case Support.EQ:
        int_lin_relationEq(p1, p2, p3, s, p2Fixed);
        break;
      case Support.NE:
        int_lin_relationNe(p1, p2, p3, s, p2Fixed);
        break;
      case Support.LT:
        int_lin_relationLt(p1, p2, p3, s, p2Fixed);
        break;
      case Support.LE:
        int_lin_relationLe(p1, p2, p3, s, p2Fixed);
        break;
      default:
        throw new IllegalArgumentException(
            "%% ERROR: Relation in linear constraint not supported.");
    }
  }

  /**
   * Records sum(x) == c, sum(x) &lt;= c or sum(x) == y for an AlldiffSum: the coefficients are all
   * 1 or all -1, or, for an equality with c = 0, all but one of the same sign.
   */
  private void recordUnitSum(int[] p1, IntVar[] p2, int p3, boolean eq) {
    int plus = 0;
    int minus = 0;
    for (int w : p1) {
      if (w == 1) {
        plus++;
      } else if (w == -1) {
        minus++;
      } else {
        return;
      }
    }
    int n = p1.length;
    if (plus == n || minus == n) {
      int c = plus == n ? p3 : -p3;
      String rel = eq ? "==" : plus == n ? "<=" : ">=";
      support.recordUnitSum(p2, rel, support.dictionary.getConstant(c));
    } else if (eq && p3 == 0 && (plus == 1 || minus == 1)) {
      int single = plus == 1 ? 1 : -1;
      int pos = 0;
      while (p1[pos] != single) {
        pos++;
      }
      IntVar[] x = new IntVar[n - 1];
      int k = 0;
      for (int i = 0; i < n; i++) {
        if (i != pos) {
          x[k++] = p2[i];
        }
      }
      IntVar sum = p2[pos];
      support.recordUnitSum(x, "==", sum);
    }
  }

  /**
   * It posts sum(p1[i] * p2[i]) == p3 as int_lin_eq is posted.
   *
   * @param p1 the coefficients
   * @param p2 the variables
   * @param p3 the right-hand side
   */
  void poseLinearEquality(int[] p1, IntVar[] p2, int p3) {
    int_lin_relationEq(p1, p2, p3, null, false);
  }

  private void int_lin_relationEq(int[] p1, IntVar[] p2, int p3, Long s, boolean p2Fixed)
      throws FailException {
    if (p2Fixed) {
      if (s == p3) {
        return;
      }
      throw Store.failException;
    }
    if (p1.length == 1) {
      support.pose(new XmulCeqZ(p2[0], p1[0], support.dictionary.getConstant(p3)));
      return;
    }
    if (p1.length == 2 && poseIntLinRelationEqTwoVars(p1, p2, p3)) {
      return;
    }
    if (support.domainConsistency && !support.options.getBoundConsistency()) {
      int_lin_relationEqDomainConsistency(p1, p2, p3);
      return;
    }
    if (int_lin_relationEqSpecial3(p1, p2, p3)) {
      return;
    }
    if (int_lin_relationEqSpecial2(p1, p2, p3)) {
      return;
    }
    if (int_lin_relationEqXplusYeqZ(p1, p2, p3)) {
      return;
    }
    int_lin_relationEqDefault(p1, p2, p3);
  }

  private boolean poseIntLinRelationEqTwoVars(int[] p1, IntVar[] p2, int p3) {
    if (p1[0] == 1 && p1[1] == -1) {
      if (p3 != 0) {
        support.pose(new XplusCeqZ(p2[1], p3, p2[0]));
      } else {
        support.pose(new XeqY(p2[1], p2[0]));
      }
      return true;
    }
    if (p1[0] == -1 && p1[1] == 1) {
      if (p3 != 0) {
        support.pose(new XplusCeqZ(p2[0], p3, p2[1]));
      } else {
        support.pose(new XeqY(p2[0], p2[1]));
      }
      return true;
    }
    if (p1[0] == 1 && p1[1] == 1) {
      support.pose(new XplusYeqC(p2[0], p2[1], p3));
      return true;
    }
    if (p1[0] == -1 && p1[1] == -1) {
      support.pose(new XplusYeqC(p2[0], p2[1], p3 == 0 ? p3 : -p3));
      return true;
    }
    return false;
  }

  private void int_lin_relationEqDomainConsistency(int[] p1, IntVar[] p2, int p3) {
    int pos = sumPossible(p1);
    if (pos > -1) {
      IntVar[] vect = createVectorExcluding(p2, pos);
      if (boolSum(vect)) {
        if (p3 == 0) {
          support.pose(new SumBool(vect, "==", p2[pos]));
        } else {
          IntVar tmp = new IntVar(store, 0, IntDomain.MAX_INT);
          support.pose(new SumBool(vect, "==", tmp));
          support.pose(new XplusCeqZ(p2[pos], p3, tmp));
        }
        return;
      }
    }
    support.pose(new LinearIntDom(p2, p1, "==", p3));
  }

  private boolean int_lin_relationEqSpecial3(int[] p1, IntVar[] p2, int p3) {
    if (p3 != 0 || p1.length != 3) {
      return false;
    }
    if ((p1[0] == -1 && p1[1] == -1 && p1[2] == 1) || (p1[0] == 1 && p1[1] == 1 && p1[2] == -1)) {
      support.pose(new XplusYeqZ(p2[0], p2[1], p2[2]));
      return true;
    }
    return false;
  }

  private boolean int_lin_relationEqSpecial2(int[] p1, IntVar[] p2, int p3) {
    if (p3 != 0 || p1.length != 2) {
      return false;
    }
    if (p1[0] == 1) {
      support.poseXmulCeqZ(p2[1], -p1[1], p2[0]);
      return true;
    }
    if (p1[1] == 1) {
      support.poseXmulCeqZ(p2[0], -p1[0], p2[1]);
      return true;
    }
    if (p1[0] == -1) {
      support.poseXmulCeqZ(p2[1], p1[1], p2[0]);
      return true;
    }
    if (p1[1] == -1) {
      support.poseXmulCeqZ(p2[0], p1[0], p2[1]);
      return true;
    }
    return false;
  }

  private boolean int_lin_relationEqXplusYeqZ(int[] p1, IntVar[] p2, int p3) {
    if (p3 != 0 || p1.length != 3) {
      return false;
    }
    if (!((p1[0] == 1 && p1[1] == -1 && p1[2] == -1)
        || (p1[0] == -1 && p1[1] == 1 && p1[2] == 1))) {
      return false;
    }
    if (paramZero(p2[1])) {
      support.pose(new XeqY(p2[2], p2[0]));
    } else if (paramZero(p2[2])) {
      support.pose(new XeqY(p2[1], p2[0]));
    } else {
      support.pose(new XplusYeqZ(p2[1], p2[2], p2[0]));
    }
    return true;
  }

  private void int_lin_relationEqDefault(int[] p1, IntVar[] p2, int p3) {
    int pos = sumPossible(p1);
    if (pos > -1) {
      if (p3 == 0) {
        IntVar[] vect = createVectorExcluding(p2, pos);
        poseSumEq(vect, p2[pos]);
      } else {
        IntVar[] vect = new IntVar[p1.length];
        IntVar v = p2[pos];
        int constant = p1[pos] == 1 ? p3 : -p3;
        int n = 0;
        for (int i = 0; i < p2.length; i++) {
          vect[n++] = (i != pos) ? p2[i] : support.dictionary.getConstant(constant);
        }
        poseSumEq(vect, v);
      }
      return;
    }
    if (allWeightsOne(p1)) {
      poseSumBoolOrInt(p2, "==", support.dictionary.getConstant(p3));
    } else if (allWeightsMinusOne(p1)) {
      poseSumBoolOrInt(p2, "==", support.dictionary.getConstant(-p3));
    } else if (poseLinearBool(p1, p2, "==", p3)) {
      return;
    } else if (p2.length < 100) {
      support.pose(new LinearInt(p2, p1, "==", p3));
    } else {
      support.pose(new SumWeight(p2, p1, p3));
    }
  }

  private void int_lin_relationNe(int[] p1, IntVar[] p2, int p3, Long s, boolean p2Fixed)
      throws FailException {
    if (p2Fixed) {
      if (s != p3) {
        return;
      }
      throw Store.failException;
    }
    if (p1.length == 1 && p1[0] == 1) {
      p2[0].domain.inComplement(store.level, p2[0], p3);
      return;
    }
    if (p1.length == 1 && p1[0] == -1) {
      p2[0].domain.inComplement(store.level, p2[0], -p3);
      return;
    }
    if (p1.length == 2 && p3 == 0 && ((p1[0] == 1 && p1[1] == -1) || (p1[0] == -1 && p1[1] == 1))) {
      if (p2[0].max() >= p2[1].min() && p2[0].min() <= p2[1].max()) {
        support.pose(new XneqY(p2[0], p2[1]));
      }
      return;
    }
    if (p1.length == 2 && ((p1[0] == 1 && p1[1] == -1) || (p1[0] == -1 && p1[1] == 1))) {
      // x - y != c is x != y + c, so the variable with weight -1 gets the offset.
      IntVar x = p1[0] == 1 ? p2[0] : p2[1];
      IntVar y = p1[0] == 1 ? p2[1] : p2[0];
      if (x == y) {
        // x - x != c holds, as c is not 0 here
        return;
      }
      support.pose(new XplusCneqZ(y, p3, x));
      return;
    }
    int pos = sumPossible(p1, p3);
    if (pos > -1) {
      IntVar[] vect = createVectorExcluding(p2, pos);
      poseSumBoolOrInt(vect, "!=", p2[pos]);
    } else if (boolSum(p2) && allWeightsOne(p1)) {
      support.pose(new SumBool(p2, "!=", support.dictionary.getConstant(p3)));
    } else {
      support.pose(new LinearInt(p2, p1, "!=", p3));
    }
  }

  private void int_lin_relationLt(int[] p1, IntVar[] p2, int p3, Long s, boolean p2Fixed)
      throws FailException {
    if (p2Fixed) {
      if (s < p3) {
        return;
      }
      throw Store.failException;
    }
    if (p1.length == 2 && p1[0] == 1 && p1[1] == -1 && p3 == 0) {
      support.pose(new XltY(p2[0], p2[1]));
      return;
    }
    if (p1.length == 2 && p1[0] == -1 && p1[1] == 1 && p3 == 0) {
      support.pose(new XltY(p2[1], p2[0]));
      return;
    }
    int posLe = sumLePossible(p1, p3);
    int posGe = sumGePossible(p1, p3);
    if (posLe > -1) {
      IntVar[] vect = createVectorExcluding(p2, posLe);
      poseSumBoolOrInt(vect, "<", p2[posLe]);
    } else if (posGe > -1) {
      IntVar[] vect = createVectorExcluding(p2, posGe);
      poseSumBoolOrInt(vect, ">", p2[posGe]);
    } else {
      support.pose(new LinearInt(p2, p1, "<", p3));
    }
  }

  private void int_lin_relationLe(int[] p1, IntVar[] p2, int p3, Long s, boolean p2Fixed)
      throws FailException {
    if (p2Fixed) {
      if (s <= p3) {
        return;
      }
      throw Store.failException;
    }
    if (p1.length == 1) {
      int_lin_relationLeSingleWeight(p1[0], p2[0], p3);
      return;
    }
    if (p1.length == 2 && p1[0] == 1 && p1[1] == -1 && p3 == 0) {
      support.pose(new XlteqY(p2[0], p2[1]));
      return;
    }
    if (p1.length == 2 && p1[0] == -1 && p1[1] == 1 && p3 == 0) {
      support.pose(new XlteqY(p2[1], p2[0]));
      return;
    }
    if (p1.length == 2 && p1[0] == 1 && p1[1] == -1) {
      support.pose(new XplusClteqZ(p2[0], -p3, p2[1]));
      return;
    }
    if (p1.length == 2 && p1[0] == -1 && p1[1] == 1) {
      support.pose(new XplusClteqZ(p2[1], -p3, p2[0]));
      return;
    }
    if (allWeightsOne(p1)) {
      IntVar t = support.dictionary.getConstant(p3);
      if (boolSum(p2)) {
        if (p2.length == 2) {
          support.pose(new XplusYlteqZ(p2[0], p2[1], t));
        } else {
          poseSumBool(p2, "<=", t);
        }
      } else {
        support.pose(p2.length == 2 ? new XplusYlteqZ(p2[0], p2[1], t) : new SumInt(p2, "<=", t));
      }
      return;
    }
    if (allWeightsMinusOne(p1)) {
      poseSumBoolOrInt(p2, ">=", support.dictionary.getConstant(-p3));
      return;
    }
    int posLe = sumLePossible(p1, p3);
    int posGe = sumGePossible(p1, p3);
    if (posLe > -1) {
      IntVar[] vect = createVectorExcluding(p2, posLe);
      if (boolSum(vect)) {
        poseSumBool(vect, "<=", p2[posLe]);
      } else if (vect.length == 2) {
        support.pose(new XplusYlteqZ(vect[0], vect[1], p2[posLe]));
      } else {
        support.pose(new SumInt(vect, "<=", p2[posLe]));
      }
    } else if (posGe > -1) {
      IntVar[] vect = createVectorExcluding(p2, posGe);
      poseSumBoolOrInt(vect, ">=", p2[posGe]);
    } else if (!poseLinearBool(p1, p2, "<=", p3)) {
      support.pose(new LinearInt(p2, p1, "<=", p3));
    }
  }

  /**
   * Poses a linear constraint over 0/1 variables when the sum has at least three 0/1 variables and
   * at most one other variable, of weight 1 or -1 and with the constant 0.
   *
   * @return true if the constraint was posed.
   */
  private boolean poseLinearBool(int[] p1, IntVar[] p2, String rel, int p3) {
    int other = -1;
    for (int i = 0; i < p2.length; i++) {
      if (p1[i] == Integer.MIN_VALUE) {
        return false;
      }
      if (!binaryVar(p2[i])) {
        if (other != -1 || (p1[i] != 1 && p1[i] != -1) || p3 != 0) {
          return false;
        }
        other = i;
      }
    }
    int bools = other == -1 ? p2.length : p2.length - 1;
    if (bools < 3) {
      return false;
    }
    if (sumsExceedInt(p1)) {
      // variables already fixed to 0, such as those fixed by a cost cap, add nothing
      int n = 0;
      for (IntVar v : p2) {
        if (!v.singleton(0)) {
          n++;
        }
      }
      if (n < p2.length) {
        int[] w = new int[n];
        IntVar[] x = new IntVar[n];
        n = 0;
        for (int i = 0; i < p2.length; i++) {
          if (!p2[i].singleton(0)) {
            w[n] = p1[i];
            x[n++] = p2[i];
          }
        }
        return poseLinearBool(w, x, rel, p3);
      }
      if (other != -1) {
        return false;
      }
    }
    if (sumsExceedInt(p1) && (other != -1 || !"<=".equals(rel))) {
      // LinearBool holds its sums in int; LinearInt holds them in long
      return false;
    }
    if (other == -1) {
      if ("<=".equals(rel) && sumsExceedInt(p1)) {
        poseLinearBoolLeFixingHeavy(p1, p2, p3);
      } else {
        support.pose(new LinearBool(p2, p1, rel, p3));
      }
      return true;
    }
    // sum + s * y rel 0 is sum rel -s * y; for s = 1 it is (-sum) rel' y with rel' reversed.
    boolean negate = p1[other] == 1;
    IntVar[] vars = new IntVar[bools];
    int[] weights = new int[bools];
    int n = 0;
    for (int i = 0; i < p2.length; i++) {
      if (i != other) {
        vars[n] = p2[i];
        weights[n++] = negate ? -p1[i] : p1[i];
      }
    }
    String relation = negate && "<=".equals(rel) ? ">=" : rel;
    support.pose(new LinearBool(vars, weights, relation, p2[other]));
    return true;
  }

  /** True if the positive or the negative weights add up to more than an int holds. */
  private static boolean sumsExceedInt(int[] w) {
    long positive = 0;
    long negative = 0;
    for (int a : w) {
      if (a > 0) {
        positive += a;
      } else {
        negative += a;
      }
    }
    return positive > Integer.MAX_VALUE || negative < Integer.MIN_VALUE;
  }

  /**
   * Poses w[0]*x[0] + ... + w[n-1]*x[n-1] &lt;= c over 0/1 variables whose weights add up to more
   * than an int holds, which {@link LinearBool} rejects. A variable whose weight alone exceeds c
   * minus the sum of the negative weights cannot be 1: it is fixed to 0 and left out of the sum.
   * Pseudo-Boolean bounds on a weighted cost have this form, for example the cost cap of a weighted
   * CSP converted from the PB competition (each hard violation weighs more than the cap). If the
   * remaining weights still do not fit, the constraint is posed as a {@link LinearInt}.
   */
  private void poseLinearBoolLeFixingHeavy(int[] w, IntVar[] x, int c) {
    long negative = 0;
    for (int a : w) {
      if (a < 0) {
        negative += a;
      }
    }
    int n = 0;
    for (int a : w) {
      if (a <= c - negative) {
        n++;
      }
    }
    IntVar[] vars = new IntVar[n];
    int[] weights = new int[n];
    n = 0;
    for (int i = 0; i < w.length; i++) {
      if (w[i] <= c - negative) {
        vars[n] = x[i];
        weights[n++] = w[i];
      } else {
        x[i].domain.in(store.level, x[i], 0, 0);
      }
    }
    if (support.options.debug()) {
      FzConsole.println(
          "Fixed "
              + (w.length - n)
              + " 0/1 variables of a sum <= "
              + c
              + " to 0, their weights exceed it");
    }
    if (n == 0) {
      if (c < negative) {
        throw Store.failException;
      }
    } else if (sumsExceedInt(weights)) {
      support.pose(new LinearInt(vars, weights, "<=", c));
    } else {
      support.pose(new LinearBool(vars, weights, "<=", c));
    }
  }

  private void int_lin_relationLeSingleWeight(int w, IntVar x, int p3) {
    if (w == 0) {
      // 0 * x <= p3 is the constant test 0 <= p3
      if (p3 < 0) {
        throw Store.failException;
      }
      return;
    }
    if (w < 0) {
      // in long: the bound of -x <= Integer.MIN_VALUE does not fit an int
      long bound = Math.ceilDiv((long) p3, (long) w);
      if (bound > Integer.MAX_VALUE) {
        throw Store.failException;
      }
      int rhsValue = (int) bound;
      x.domain.inMin(store.level, x, rhsValue);
      if (support.options.debug()) {
        FzConsole.println("Pruned variable " + x + " to be >= " + rhsValue);
      }
    } else {
      int rhsValue = Math.floorDiv(p3, w);
      x.domain.inMax(store.level, x, rhsValue);
      if (support.options.debug()) {
        FzConsole.println("% Pruned variable " + x + " to be <= " + rhsValue);
      }
    }
  }

  boolean allPositive(int[] ws) {
    for (int w : ws) {
      if (w < 0) {
        return false;
      }
    }
    return true;
  }

  boolean allNonPositive(int[] ws) {
    for (int w : ws) {
      if (w > 0) {
        return false;
      }
    }
    return true;
  }

  boolean allConstants(IntVar[] p) {
    boolean sat = true;
    int k = 0;
    while (sat && k < p.length) {
      sat = p[k].min() == p[k].max();
      k++;
    }
    return sat;
  }

  boolean allWeightsOne(int[] w) {
    for (int j : w) {
      if (j != 1) {
        return false;
      }
    }
    return true;
  }

  boolean allWeightsMinusOne(int[] w) {
    for (int j : w) {
      if (j != -1) {
        return false;
      }
    }
    return true;
  }

  boolean boolSum(IntVar[] vs) {
    for (IntVar v : vs) {
      if (v.min() < 0 || v.max() > 1) {
        return false;
      }
    }
    return true;
  }

  int sumPossible(int[] ws, int result) {
    if (result != 0) {
      return -1;
    }
    return sumPossible(ws);
  }

  int sumPossible(int[] ws) {

    int one = 0;
    int minusOne = 0;
    int lastOnePosition = -1;
    int lastMinusOnePosition = -1;

    for (int i = 0; i < ws.length; i++) {
      if (ws[i] == 1) {
        one++;
        lastOnePosition = i;
      } else if (ws[i] == -1) {
        minusOne++;
        lastMinusOnePosition = i;
      }
    }

    if (one == 1 && minusOne == ws.length - 1) {
      return lastOnePosition;
    } else if (minusOne == 1 && one == ws.length - 1) {
      return lastMinusOnePosition;
    } else {
      return -1;
    }
  }

  /**
   * Checks if the weight array with a zero result allows a sum-le decomposition. Returns the
   * position of the single -1 weight when all others are 1, or -1 if not possible.
   */
  int sumLePossible(int[] ws, int result) {
    if (result != 0) {
      return -1;
    }
    return sumLeGePosition(ws, -1, 1);
  }

  /**
   * Checks if the weight array with a zero result allows a sum-ge decomposition. Returns the
   * position of the single 1 weight when all others are -1, or -1 if not possible.
   */
  int sumGePossible(int[] ws, int result) {
    if (result != 0) {
      return -1;
    }
    return sumLeGePosition(ws, 1, -1);
  }

  /**
   * Returns the position of the single occurrence of {@code singleWeight} in the array, provided
   * all other elements equal {@code otherWeight}. Returns -1 if the pattern does not match.
   */
  private int sumLeGePosition(int[] ws, int singleWeight, int otherWeight) {
    int singleCount = 0;
    int otherCount = 0;
    int lastSinglePosition = -1;

    for (int i = 0; i < ws.length; i++) {
      if (ws[i] == singleWeight) {
        singleCount++;
        lastSinglePosition = i;
      } else if (ws[i] == otherWeight) {
        otherCount++;
      }
    }

    if (singleCount == 1 && otherCount == ws.length - 1) {
      return lastSinglePosition;
    }
    return -1;
  }

  boolean paramZero(IntVar v) {
    return v.singleton() && v.value() == 0;
  }

  boolean binaryVar(IntVar v) {
    return v.min() >= 0 && v.max() <= 1;
  }

  /**
   * Poses a constraint as either reified or implied based on the isReified flag.
   *
   * @param c the primitive constraint to pose
   * @param boolVar the boolean variable for reification/implication
   * @param isReified true to use Reified constraint, false to use Implies constraint
   */
  private void poseReifiedOrImplied(PrimitiveConstraint c, IntVar boolVar, boolean isReified) {
    if (isReified) {
      support.pose(new Reified(c, boolVar));
    } else {
      support.pose(new Implies(boolVar, c));
    }
  }

  /**
   * Poses a SumBool or SumInt constraint as either reified or implied.
   *
   * @param vars the variables to sum
   * @param op the comparison operator
   * @param result the result variable
   * @param boolVar the boolean variable for reification/implication
   * @param isReified true to use Reified constraint, false to use Implies constraint
   */
  private void poseSumBoolOrIntReified(
      IntVar[] vars, String op, IntVar result, IntVar boolVar, boolean isReified) {
    if (boolSum(vars)) {
      poseReifiedOrImplied(new SumBool(vars, op, result), boolVar, isReified);
    } else {
      poseReifiedOrImplied(new SumInt(vars, op, result), boolVar, isReified);
    }
  }

  /**
   * Poses a SumBool or SumInt constraint as either reified or implied with a constant result.
   *
   * @param vars the variables to sum
   * @param op the comparison operator
   * @param constant the constant result value
   * @param boolVar the boolean variable for reification/implication
   * @param isReified true to use Reified constraint, false to use Implies constraint
   */
  private void poseSumBoolOrIntReified(
      IntVar[] vars, String op, int constant, IntVar boolVar, boolean isReified) {
    IntVar result = support.dictionary.getConstant(constant);
    poseSumBoolOrIntReified(vars, op, result, boolVar, isReified);
  }

  /**
   * Decides a short row whose sum or constant lies beyond int by the bounds of its terms, computed
   * in long. The two-variable constraints such rows are posted as add their bounds in int and
   * reject them; with unit weights and variables within the domain range, such a row is always
   * decided.
   *
   * @param operation the relation of the row
   * @param weights the weights
   * @param vars the variables
   * @param c the right-hand side
   * @return whether the row holds, or null when it is not decided or fits in int
   */
  /**
   * The relation of a row with the right-hand side Integer.MIN_VALUE, which the sums of unit
   * weights negate and -Integer.MIN_VALUE does not fit an int, so such a row is posted as a {@link
   * LinearInt}; null for any other right-hand side, which takes the usual forms at the cost of one
   * comparison.
   */
  private static String relationAtMinValue(int operation, int c) {
    if (c != Integer.MIN_VALUE) {
      return null;
    }
    return switch (operation) {
      case Support.EQ -> "==";
      case Support.NE -> "!=";
      case Support.LE -> "<=";
      default -> null;
    };
  }

  /**
   * A row with its constant terms moved to the right-hand side, computed in long.
   *
   * @param weights the weights of the variables left
   * @param vars the variables left
   * @param c the right-hand side less the constant terms
   */
  @SuppressWarnings("java:S6218") // never compared or printed
  private record FoldedRow(int[] weights, IntVar[] vars, long c) {}

  /**
   * Moves the constant terms of a row that has a constant beyond JaCoP's integer range to the
   * right-hand side in long. The forms of two or three variables add the bounds of such a constant
   * to those of the other terms in int and reject the row as an overflow, although its constant
   * terms fold into an ordinary right-hand side. A row without such a constant keeps its form and
   * costs one pass over the bounds of its variables.
   *
   * @param weights the weights
   * @param vars the variables
   * @param c the right-hand side
   * @return the folded row, or null when no variable is fixed beyond JaCoP's integer range
   */
  private static FoldedRow foldConstantsBeyondRange(int[] weights, IntVar[] vars, int c) {
    boolean beyond = false;
    for (IntVar v : vars) {
      if (v.min() < IntDomain.MIN_INT || v.max() > IntDomain.MAX_INT) {
        beyond = true;
        break;
      }
    }
    if (!beyond) {
      return null;
    }
    long rhs = c;
    int n = 0;
    for (IntVar v : vars) {
      if (!v.singleton()) {
        n++;
      }
    }
    int[] w = new int[n];
    IntVar[] x = new IntVar[n];
    n = 0;
    for (int i = 0; i < vars.length; i++) {
      if (vars[i].singleton()) {
        rhs -= (long) weights[i] * vars[i].value();
      } else {
        w[n] = weights[i];
        x[n++] = vars[i];
      }
    }
    return new FoldedRow(w, x, rhs);
  }

  private static Boolean decidedBeyondInt(int operation, int[] weights, IntVar[] vars, long c) {
    if (vars.length > 3) {
      return null;
    }
    long lo = 0;
    long hi = 0;
    for (int i = 0; i < vars.length; i++) {
      long a = (long) weights[i] * vars[i].min();
      long b = (long) weights[i] * vars[i].max();
      lo += Math.min(a, b);
      hi += Math.max(a, b);
    }
    if (vars.length > 0
        && lo >= Integer.MIN_VALUE
        && hi <= Integer.MAX_VALUE
        && c >= IntDomain.MIN_INT
        && c <= IntDomain.MAX_INT) {
      return null;
    }
    return switch (operation) {
      case Support.EQ -> c < lo || c > hi ? Boolean.FALSE : lo == hi ? Boolean.TRUE : null;
      case Support.NE -> c < lo || c > hi ? Boolean.TRUE : lo == hi ? Boolean.FALSE : null;
      case Support.LE -> hi <= c ? Boolean.TRUE : lo > c ? Boolean.FALSE : null;
      case Support.LT -> hi < c ? Boolean.TRUE : lo >= c ? Boolean.FALSE : null;
      default -> null;
    };
  }

  /**
   * Evaluates a linear term if all variables are constants.
   *
   * @param weights the weights array
   * @param vars the variables array
   * @return the computed sum if all variables are constants, or null if not all are constants
   */
  private Long evaluateConstantLinearTerm(int[] weights, IntVar[] vars) {
    if (!allConstants(vars)) {
      return null;
    }
    // in long: the terms of int coefficients and values overflow int
    long sum = 0;
    for (int i = 0; i < vars.length; i++) {
      sum += (long) vars[i].min() * weights[i];
    }
    return sum;
  }

  /**
   * Handles the two-variable NE case x - y != c; the caller orders the variables by coefficient.
   *
   * @param x first variable
   * @param y second variable
   * @param c constant value
   * @param boolVar boolean variable for reification/implication
   * @param isReified true for reified, false for implied
   */
  private void handleTwoVarNe(IntVar x, IntVar y, int c, IntVar boolVar, boolean isReified) {
    if (c == 0) {
      if (isReified && binaryVar(x) && binaryVar(y)) {
        // (x != y) <=> b == x xor y = b
        support.pose(new XorBool(new IntVar[] {x, y}, boolVar));
      } else if (x.singleton()) {
        poseXneqConstReifiedOrImplied(y, x.value(), boolVar, isReified);
      } else if (y.singleton()) {
        poseXneqConstReifiedOrImplied(x, y.value(), boolVar, isReified);
      } else {
        poseReifiedOrImplied(new XneqY(x, y), boolVar, isReified);
      }
    } else {
      poseReifiedOrImplied(new Not(new XplusCeqZ(y, c, x)), boolVar, isReified);
    }
  }

  /**
   * Handles the single-variable NE case: x != c.
   *
   * @param aVar the variable
   * @param value the constant value
   * @param boolVar the boolean variable for reification/implication
   * @param isReified true for reified, false for implied
   */
  private void handleSingleVarNe(IntVar aVar, int value, IntVar boolVar, boolean isReified) {
    if (isReified) {
      if (aVar.domain.isIntersecting(value, value)) {
        support.pose(support.fzXneqCreified(aVar, value, boolVar));
      } else {
        boolVar.domain.inValue(store.level, boolVar, 1);
      }
    } else {
      support.pose(support.fzXneqCimplied(aVar, value, boolVar));
    }
  }

  /**
   * Poses XneqC constraint as either reified or implied.
   *
   * @param aVar the variable
   * @param value the constant value
   * @param boolVar the boolean variable for reification/implication
   * @param isReified true to use reified, false to use implied
   */
  private void poseXneqConstReifiedOrImplied(
      IntVar aVar, int value, IntVar boolVar, boolean isReified) {
    if (isReified) {
      support.pose(support.fzXneqCreified(aVar, value, boolVar));
    } else {
      support.pose(support.fzXneqCimplied(aVar, value, boolVar));
    }
  }

  /**
   * Poses a sum-equality constraint, choosing the best variant for the given variables.
   *
   * @param vars the variables to sum
   * @param result the result variable
   */
  private void poseSumEq(IntVar[] vars, IntVar result) {
    if (boolSum(vars)) {
      poseSumBool(vars, "==", result);
    } else if (vars.length == 2) {
      support.pose(new XplusYeqZ(vars[0], vars[1], result));
    } else if (vars.length < 100) {
      support.pose(new SumInt(vars, "==", result));
    } else {
      support.pose(new Sum(vars, result));
    }
  }

  /**
   * Creates a new array by excluding the element at the given index.
   *
   * @param vars the source array
   * @param excludeIndex the index to exclude
   * @return a new array without the element at excludeIndex
   */
  private IntVar[] createVectorExcluding(IntVar[] vars, int excludeIndex) {
    IntVar[] vect = new IntVar[vars.length - 1];
    int n = 0;
    for (int i = 0; i < vars.length; i++) {
      if (i != excludeIndex) {
        vect[n++] = vars[i];
      }
    }
    return vect;
  }

  /**
   * Poses a SumBool or SumInt constraint directly (non-reified).
   *
   * @param vars the variables to sum
   * @param op the comparison operator
   * @param result the result variable
   */
  private void poseSumBoolOrInt(IntVar[] vars, String op, IntVar result) {
    if (boolSum(vars)) {
      poseSumBool(vars, op, result);
    } else {
      support.pose(new SumInt(vars, op, result));
    }
  }

  /**
   * Poses a sum of 0/1 variables. A long sum becomes a LinearBool with weights 1, which keeps the
   * bounds of the sum incrementally, and with a constant right hand side watches only enough of the
   * variables (see {@link LinearBool}), where SumBool visits every variable at each call.
   */
  private void poseSumBool(IntVar[] vars, String op, IntVar result) {
    if (vars.length >= LinearBool.WATCH_MIN_LENGTH) {
      if (result.singleton()) {
        int c = result.value();
        String rel = op;
        if ("<".equals(op)) {
          rel = "<=";
          c--;
        } else if (">".equals(op)) {
          rel = ">=";
          c++;
        }
        if ("==".equals(rel) || "<=".equals(rel) || ">=".equals(rel)) {
          support.pose(new LinearBool(vars, ones(vars.length), rel, c));
          return;
        }
      } else if (("==".equals(op) || "<=".equals(op) || ">=".equals(op))
          && !Arrays.asList(vars).contains(result)) {
        support.pose(new LinearBool(vars, ones(vars.length), op, result));
        return;
      }
    }
    support.pose(new SumBool(vars, op, result));
  }

  private static int[] ones(int n) {
    int[] ones = new int[n];
    Arrays.fill(ones, 1);
    return ones;
  }

  private static boolean repeated(IntVar[] x) {
    Set<IntVar> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    for (IntVar v : x) {
      if (!v.singleton() && !seen.add(v)) {
        return true;
      }
    }
    return false;
  }
}
