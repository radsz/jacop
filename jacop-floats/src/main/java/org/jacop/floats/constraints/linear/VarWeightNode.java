/*
 * VarWeightNode.java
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

package org.jacop.floats.constraints.linear;

import org.jacop.core.Store;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatIntervalDomain;
import org.jacop.floats.core.FloatVar;

/** Variable node with weight for linear constraint tree. */
public class VarWeightNode extends VariableNode {

  final double weight;

  // the bounds of the weight: the weight itself, or for a row of decimal constants the doubles
  // around the decimal the weight stands for
  final double weightMin;
  final double weightMax;

  // a decimal weight around zero bounds nothing by division
  final boolean prunes;

  // bounds for this node
  final BoundsVar bound;

  /**
   * Constructs a weighted variable node for a FloatVar with a weight coefficient.
   *
   * @param store the constraint store
   * @param v the FloatVar associated with this node
   * @param w the weight coefficient for this variable
   */
  public VarWeightNode(Store store, FloatVar v, double w) {
    this(store, v, w, w, w);
  }

  /**
   * Constructs a weighted variable node whose weight is known to lie between two bounds.
   *
   * @param store the constraint store
   * @param v the FloatVar associated with this node
   * @param w the weight coefficient for this variable
   * @param wMin the lower bound of the weight
   * @param wMax the upper bound of the weight
   */
  public VarWeightNode(Store store, FloatVar v, double w, double wMin, double wMax) {

    id = n.incrementAndGet();
    this.store = store;
    bound = new BoundsVar(store);

    this.v = v;
    weight = w;
    weightMin = wMin;
    weightMax = wMax;
    prunes = !(wMin <= 0 && wMax >= 0 && (wMin != wMax || w != 0));

    // unbounded at first, like the inner nodes: a product may exceed the largest double
    bound.value.setValue(
        Double.NEGATIVE_INFINITY,
        Double.POSITIVE_INFINITY,
        Double.NEGATIVE_INFINITY,
        Double.POSITIVE_INFINITY);
  }

  @Override
  void propagate() {
    propagateInternal(false);
  }

  @Override
  void propagateAndPrune() {
    propagateInternal(true);
  }

  private void propagateInternal(boolean andPrune) {
    FloatIntervalDomain mul = FloatDomain.mulBounds(v.min(), v.max(), weightMin, weightMax);
    double min = mul.min();
    double max = mul.max();

    updateBoundsAndPropagate(min, max, min, max, andPrune);
  }

  @Override
  void prune() {

    if (!prunes) {
      return;
    }

    double lMin = min();
    double lMax = max();

    FloatIntervalDomain d = FloatDomain.divBounds(lMin, lMax, weightMin, weightMax);
    double divMin = d.min();
    double divMax = d.max();

    narrow(divMin, divMax);
  }

  @Override
  double min() {
    return ((BoundsVarValue) bound.value()).min;
  }

  @Override
  double max() {
    return ((BoundsVarValue) bound.value()).max;
  }

  @Override
  double lb() {
    return ((BoundsVarValue) bound.value()).lb;
  }

  @Override
  double ub() {
    return ((BoundsVarValue) bound.value()).ub;
  }

  @Override
  void updateBounds(double min, double max, double lb, double ub) {

    bound.update(min, max, lb, ub);
  }

  /**
   * Returns a string representation of this weighted variable node.
   *
   * @return string representation including relation, variable, weight, and bounds
   */
  @Override
  public String toString() {
    return super.toString()
        + " (rel = "
        + rel
        + ", "
        + v
        + " * "
        + weight
        + ")"
        + ", ("
        + bound
        + ")";
  }
}
