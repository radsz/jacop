/*
 * ElementConstraints.java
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
import java.util.HashMap;
import java.util.Map;
import java.util.Objects;
import org.jacop.constraints.ElementBool;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.ElementIntegerFast;
import org.jacop.constraints.ElementVariable;
import org.jacop.constraints.ElementVariableFast;
import org.jacop.constraints.In;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XeqY;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.floats.constraints.ElementFloat;
import org.jacop.floats.constraints.ElementFloatVariable;
import org.jacop.floats.constraints.PeqC;
import org.jacop.floats.core.FloatVar;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;
import org.jacop.set.constraints.ElementSet;
import org.jacop.set.constraints.ElementSetVariable;
import org.jacop.set.core.SetVar;

/*
 * Generation of element constraints in flatzinc
 *
 * @author Krzysztof Kuchcinski
 */
class ElementConstraints implements ParserTreeConstants {

  final Support support;
  final Store store;

  // elements over equal lists of parameters, by the list and the index offset: they share the list
  // and what ElementInteger derives from it (2000 elements over one array of 20,000 held 350 KB
  // each); lists shorter than SHARED_LIST cost less than looking them up
  private final Map<ListKey, ElementInteger> elementsByList = new HashMap<>();

  private static final int SHARED_LIST = 64;

  private record ListKey(int[] list, int offset) {
    @Override
    public boolean equals(Object o) {
      return o instanceof ListKey(int[] otherList, int otherOffset)
          && offset == otherOffset
          && Arrays.equals(list, otherList);
    }

    @Override
    public int hashCode() {
      return 31 * Arrays.hashCode(list) + offset;
    }

    @Override
    public String toString() {
      return "ListKey[" + list.length + ", " + offset + "]";
    }
  }

  public ElementConstraints(Support support) {
    this.support = support;
    this.store = support.store;
  }

  void gen_array_int_element(SimpleNode node) {
    generateIntElementConstraint(node);
  }

  void gen_array_bool_element(SimpleNode node) {
    generateBoolElementConstraint(node);
  }

  void gen_array_var_int_element(SimpleNode node) {
    generateVarElementConstraint(node);
  }

  /**
   * Element on an array whose first index is the fourth argument (array_var_int_element_nonshifted
   * and array_var_bool_element_nonshifted), so no auxiliary variable is needed for the shifted
   * index.
   */
  void gen_jacop_array_var_int_element_nonshifted(SimpleNode node) {
    int first = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    generateVarElementConstraint(node, first);
  }

  void gen_array_var_set_element(SimpleNode node) {
    generateVarSetElementConstraint(node);
  }

  void gen_array_set_element(SimpleNode node) {
    generateSetElementConstraint(node);
  }

  void gen_array_float_element(SimpleNode node) {
    generateFloatElementConstraint(node);
  }

  void gen_array_var_float_element(SimpleNode node) {
    generateVarFloatElementConstraint(node);
  }

  void generateIntElementConstraint(SimpleNode node) throws FailException {

    IntVar p1 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    int[] p2 = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar p3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    poseElementInteger(p1, p2, p3, 1);
  }

  /** Poses p2[p1] = p3 where first is the index of p2[0]. */
  void poseElementInteger(IntVar p1, int[] p2, IntVar p3, int first) {
    failOutsideIndexes(p1, first, p2.length);
    failOutsideValue(p3, p2);
    p1.domain.in(store.level, p1, first, IntDomain.MAX_INT);
    // a constant beyond the range of domains is no value of p3, and XeqC rejects it
    for (int k = 0; k < p2.length; k++) {
      if (p2[k] < IntDomain.MIN_INT || p2[k] > IntDomain.MAX_INT) {
        p1.domain.inComplement(store.level, p1, first + k);
      }
    }
    support.permutationElementSums.add(p1, p2, p3, first);

    int[] newP2 = extractSubArray(p1, p2, first);
    if (newP2.length == 0) {
      throw Store.failException;
    }

    if (p2.length > 1 && allEqual(p2)) {
      p3.domain.in(store.level, p3, p2[0], p2[0]);
      p1.domain.in(store.level, p1, first, first + p2.length - 1);
      return;
    }

    if (p1.singleton() && newP2.length == 1) {
      support.pose(new XeqC(p3, newP2[0]));
    } else if (support.options.getBoundConsistency()) {
      support.pose(new ElementIntegerFast(p1, newP2, p3, p1.min() - 1));
    } else {
      support.pose(elementInteger(p1, newP2, p3, p1.min() - 1));
    }
  }

  void generateBoolElementConstraint(SimpleNode node) throws FailException {
    IntVar p1 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    int[] p2 = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar p3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    failOutsideIndexes(p1, 1, p2.length);
    failOutsideValue(p3, p2);
    p1.domain.in(store.level, p1, 1, IntDomain.MAX_INT);

    int[] newP2 = extractSubArray(p1, p2, 1);

    if (p2.length > 1 && allEqual(p2)) {
      p3.domain.in(store.level, p3, p2[0], p2[0]);
      p1.domain.in(store.level, p1, 1, p2.length);
      return;
    }

    if (p1.singleton(1) && newP2.length == 1) {
      support.pose(new XeqC(p3, newP2[0]));
    } else {
      support.pose(new ElementBool(p1, newP2, p3, p1.min() - 1));
    }
  }

  // under --proof, an index with no value among the length indexes from first fails by a posed In,
  // which the proof derives, where narrowing it to an empty domain left no proof
  private void failOutsideIndexes(IntVar index, int first, int length) {
    if (support.options.proof() == null) {
      return;
    }
    IntervalDomain indexes =
        length == 0 ? new IntervalDomain() : new IntervalDomain(first, first + length - 1);
    if (!index.domain.isIntersecting(indexes)) {
      support.pose(new In(index, indexes));
    }
  }

  // under --proof, the value of an element over an array of one repeated value fails by a posed In
  // when it cannot take that value, as the index outside the array
  private void failOutsideValue(IntVar value, int[] list) {
    if (support.options.proof() != null
        && list.length > 1
        && allEqual(list)
        && !value.domain.contains(list[0])) {
      support.pose(new In(value, new IntervalDomain(list[0], list[0])));
    }
  }

  private ElementInteger elementInteger(IntVar index, int[] list, IntVar value, int offset) {
    if (list.length < SHARED_LIST) {
      return new ElementInteger(index, list, value, offset);
    }
    ListKey key = new ListKey(list, offset);
    ElementInteger same = elementsByList.get(key);
    if (same != null) {
      return new ElementInteger(index, value, same);
    }
    ElementInteger c = new ElementInteger(index, list, value, offset);
    elementsByList.put(key, c);
    return c;
  }

  /** Returns the part of p2 from index p1.min(), where first is the index of p2[0]. */
  private int[] extractSubArray(IntVar p1, int[] p2, int first) {
    int newP2Length = p1.max() - p1.min() + 1;
    int listLength = Math.max(0, Math.min(p2.length - (p1.min() - first), newP2Length));
    int[] newP2 = new int[listLength];
    for (int i = 0; i < listLength; i++) {
      newP2[i] = p2[p1.min() - first + i];
    }
    return newP2;
  }

  void generateVarElementConstraint(SimpleNode node) throws FailException {
    generateVarElementConstraint(node, 1);
  }

  /** Poses array_var_int_element where first is the index of the first array element. */
  void generateVarElementConstraint(SimpleNode node, int first) throws FailException {
    IntVar p1 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    IntVar p3 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    IntVar[] p2var = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    if (allSingleton(p2var)) {
      int[] p2int = new int[p2var.length];
      for (int i = 0; i < p2int.length; i++) {
        p2int[i] = p2var[i].value();
      }

      poseElementInteger(p1, p2int, p3, first);
    } else {
      failOutsideIndexes(p1, first, p2var.length);
      p1.domain.in(store.level, p1, first, IntDomain.MAX_INT);

      int newP2Length = p1.max() - p1.min() + 1;
      int listLength = Math.max(0, Math.min(p2var.length - (p1.min() - first), newP2Length));
      IntVar[] newP2 = new IntVar[listLength];
      for (int i = 0; i < listLength; i++) {
        newP2[i] = p2var[p1.min() - first + i];
      }
      if (newP2.length == 0) {
        throw Store.failException;
      }

      if (p1.singleton() && newP2.length == 1) {
        support.pose(new XeqY(newP2[0], p3));
      } else if (support.boundsConsistency || support.options.getBoundConsistency()) {
        support.pose(new ElementVariableFast(p1, newP2, p3, p1.min() - 1));
      } else {
        support.pose(new ElementVariable(p1, newP2, p3, p1.min() - 1));
      }
    }
  }

  void generateSetElementConstraint(SimpleNode node) throws FailException {
    IntVar p1 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    IntDomain[] p2 = support.getSetArray((SimpleNode) node.jjtGetChild(1));
    SetVar p3 = support.getSetVariable(node, 2);

    for (IntDomain intDomain : p2) {
      if (intDomain == null) {
        throw new IllegalArgumentException(
            "%% var_set_element with list of set variables is not avaible in org.jacop.set");
      }
    }

    support.pose(new ElementSet(p1, p2, p3));
  }

  void generateVarSetElementConstraint(SimpleNode node) throws FailException {

    IntVar p1 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    SetVar p3 = support.getSetVariable(node, 2);

    IntDomain[] p2 = support.getSetArray((SimpleNode) node.jjtGetChild(1));
    // an array literal gives no domain (null) for each of its set variables
    if (p2 != null && Arrays.stream(p2).noneMatch(Objects::isNull)) {
      support.pose(new ElementSet(p1, p2, p3));

    } else {
      SetVar[] vs = support.getSetVarArray((SimpleNode) node.jjtGetChild(1));
      support.pose(new ElementSetVariable(p1, vs, p3));
    }
  }

  void generateFloatElementConstraint(SimpleNode node) throws FailException {

    IntVar p1 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    double[] p2 = support.getFloatArray((SimpleNode) node.jjtGetChild(1));
    FloatVar p3 = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    poseElementFloat(p1, p2, p3);
  }

  void generateVarFloatElementConstraint(SimpleNode node) throws FailException {

    IntVar p1 = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    FloatVar[] p2 = support.getFloatVarArray((SimpleNode) node.jjtGetChild(1));
    FloatVar p3 = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    if (allFloatSingleton(p2)) {
      double[] p2double = new double[p2.length];
      for (int i = 0; i < p2.length; i++) {
        p2double[i] = p2[i].value();
      }

      poseElementFloat(p1, p2double, p3);
    } else {
      support.pose(new ElementFloatVariable(p1, support.decimalConstants(p2), p3));
    }
  }

  void poseElementFloat(IntVar p1, double[] p2, FloatVar p3) {
    // the index lies in 1..p2.length; the values copied below start at p1.min()
    if (p2.length == 0) {
      throw Store.failException;
    }
    p1.domain.in(store.level, p1, 1, p2.length);

    for (double v : p2) {
      if (!Support.isExactDecimal(v)) {
        // a value that is not its decimal is the interval of the doubles next to it, which holds
        // the decimal: ElementFloat on the doubles loses the solutions of the decimal relation
        FloatVar[] vs = new FloatVar[p2.length];
        for (int i = 0; i < p2.length; i++) {
          vs[i] =
              Support.isExactDecimal(p2[i])
                  ? new FloatVar(store, p2[i], p2[i])
                  : support.decimalConstant(p2[i]);
        }
        support.pose(new ElementFloatVariable(p1, vs, p3));
        return;
      }
    }

    int listLength = p1.max() - p1.min() + 1;
    double[] newP2 = new double[listLength];
    for (int i = 0; i < listLength; i++) {
      newP2[i] = p2[p1.min() - 1 + i];
    }

    if (p1.singleton(1) && newP2.length == 1) {
      support.pose(new PeqC(p3, newP2[0]));
    } else {
      support.pose(new ElementFloat(p1, newP2, p3, p1.min() - 1));
    }
  }

  boolean allSingleton(IntVar[] vs) {
    for (IntVar v : vs) {
      if (!v.singleton()) {
        return false;
      }
    }
    return true;
  }

  boolean allFloatSingleton(FloatVar[] vs) {
    for (FloatVar v : vs) {
      if (v.min() != v.max()) {
        return false;
      }
    }
    return true;
  }

  boolean allEqual(int[] v) {

    int e = v[0];
    for (int i = 1; i < v.length; i++) {
      if (e != v[i]) {
        return false;
      }
    }
    return true;
  }
}
