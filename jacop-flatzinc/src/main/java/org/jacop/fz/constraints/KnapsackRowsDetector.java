/*
 * KnapsackRowsDetector.java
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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.jacop.constraints.knapsack.KnapsackRowBounds;
import org.jacop.core.IntVar;
import org.jacop.fz.ASTConstElem;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;

/**
 * It finds the int_lin_le and int_lin_eq rows over both the capacity and the profit of a
 * jacop_knapsack, such as an objective profit - capacity, and posts a redundant {@link
 * KnapsackRowBounds} over the knapsack and those rows. The knapsack and a row over both of its sums
 * otherwise narrow each other's bounds in turns, by a unit or two per turn when the items have
 * nearly the same efficiency, for hundreds of millions of turns. The front end propagates each
 * constraint as it is posted, so the bounds are posted with the knapsack, before the turns start;
 * the rows are read from the model, whether they are posted before or after the knapsack.
 *
 * <p>Setting the system property {@code org.jacop.fz.knapsackRows} to false turns the detection
 * off.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class KnapsackRowsDetector implements ParserTreeConstants {

  // at most this many rows per knapsack
  static final int MAX_ROWS = 16;

  /*
   * At most this many variables of a row besides the capacity and the profit. The rows that cycle
   * with the knapsack are an objective over its two sums and a bound on their difference, with at
   * most an objective variable or two besides; a row over many other variables, such as an
   * objective summing many knapsacks, is wide by their ranges, so it barely cuts the polygon, while
   * the bounds would be woken by every change of those variables: an objective over 800 knapsacks
   * gave 800 bounds of 1599 others each.
   */
  static final int MAX_OTHERS = 4;

  private final Support support;

  private final List<ASTConstElem> linear = new ArrayList<>();

  // the rows read, by the variables in them
  private Map<IntVar, List<Integer>> rowsOf;
  private final List<IntVar[]> rowVars = new ArrayList<>();
  private final List<int[]> rowCoefficients = new ArrayList<>();
  private final List<ASTConstElem> rowNodes = new ArrayList<>();

  // the knapsacks of the model not yet posted; the rows are released after the last one
  private int knapsacksLeft;

  /**
   * It creates a detector reading the int_lin_le and int_lin_eq rows of the model that are posted.
   *
   * @param support the support of the FlatZinc front end.
   * @param astTree the root of the parsed model.
   * @param replaced the constraint nodes that are not posted.
   */
  public KnapsackRowsDetector(Support support, SimpleNode astTree, Set<SimpleNode> replaced) {
    this.support = support;
    for (int i = 0; i < astTree.jjtGetNumChildren(); i++) {
      SimpleNode node = (SimpleNode) astTree.jjtGetChild(i);
      if (node.getId() == JJTCONSTRAINTITEMS) {
        collect(node, replaced);
      }
    }
    if (knapsacksLeft == 0) {
      linear.clear();
    }
  }

  // collects the linear rows of the constraint items that are posted, and counts the knapsacks
  private void collect(SimpleNode node, Set<SimpleNode> replaced) {
    for (int j = 0; j < node.jjtGetNumChildren(); j++) {
      SimpleNode item = (SimpleNode) ((SimpleNode) node.jjtGetChild(j)).jjtGetChild(0);
      if (item.getId() == JJTCONSTELEM && !replaced.contains(item)) {
        String name = ((ASTConstElem) item).getName();
        if (name.equals("jacop_knapsack")) {
          knapsacksLeft++;
        } else if (name.equals("int_lin_le") || name.equals("int_lin_eq")) {
          linear.add((ASTConstElem) item);
        }
      }
    }
  }

  /**
   * It tells if the detection is on.
   *
   * @return false if the system property org.jacop.fz.knapsackRows is false.
   */
  public static boolean enabled() {
    return !"false".equalsIgnoreCase(System.getProperty("org.jacop.fz.knapsackRows"));
  }

  private static SimpleNode child(SimpleNode node, int i) {
    return (SimpleNode) node.jjtGetChild(i);
  }

  // reads the variables of the rows once, when the first knapsack is posted
  private void readRows() {
    rowsOf = new IdentityHashMap<>();
    for (ASTConstElem node : linear) {
      int[] a = support.getIntArray(child(node, 0));
      IntVar[] vars = support.getVarArray(child(node, 1));
      // a row over more variables has more than MAX_OTHERS others (unless it repeats one)
      if (a == null || vars == null || a.length != vars.length || a.length > MAX_OTHERS + 2) {
        continue;
      }
      int index = rowNodes.size();
      rowNodes.add(node);
      rowVars.add(vars);
      rowCoefficients.add(a);
      for (IntVar v : vars) {
        List<Integer> list = rowsOf.computeIfAbsent(v, _ -> new ArrayList<>());
        if (list.isEmpty() || list.get(list.size() - 1) != index) {
          list.add(index);
        }
      }
    }
  }

  /**
   * It is told of each knapsack posted, and posts the bounds of the knapsack cut by the rows over
   * both its capacity and its profit if it has such rows and they are wanted. The rows are released
   * after the last knapsack the model has.
   *
   * @param weights the weights of the items.
   * @param profits the profits of the items.
   * @param x the quantities of the items.
   * @param capacity the capacity, the sum of the weights.
   * @param profit the profit, the sum of the profits.
   * @param wanted false when the knapsack is posted as two rows or under a substituted control.
   */
  public void post(
      int[] weights, int[] profits, IntVar[] x, IntVar capacity, IntVar profit, boolean wanted) {
    try {
      if (wanted) {
        postBounds(weights, profits, x, capacity, profit);
      }
    } finally {
      if (--knapsacksLeft <= 0) {
        // the last knapsack: the rows are not read again
        linear.clear();
        rowsOf = null;
        rowVars.clear();
        rowCoefficients.clear();
        rowNodes.clear();
      }
    }
  }

  private void postBounds(
      int[] weights, int[] profits, IntVar[] x, IntVar capacity, IntVar profit) {
    if (linear.isEmpty()
        || capacity == profit
        || capacity.singleton()
        || profit.singleton()
        || Arrays.stream(weights).anyMatch(w -> w <= 0)
        || Arrays.stream(profits).anyMatch(p -> p <= 0)) {
      return;
    }
    if (rowsOf == null) {
      readRows();
    }
    List<KnapsackRowBounds.Row> rows = new ArrayList<>();
    for (int index : rowsOf.getOrDefault(capacity, List.of())) {
      KnapsackRowBounds.Row r = row(index, capacity, profit);
      if (r != null && rows.size() < MAX_ROWS) {
        rows.add(r);
      }
    }
    if (rows.isEmpty()) {
      return;
    }
    KnapsackRowBounds bounds;
    try {
      bounds =
          new KnapsackRowBounds(
              profits, weights, x, capacity, profit, rows.toArray(new KnapsackRowBounds.Row[0]));
    } catch (IllegalArgumentException _) {
      // a quantity listed twice with weights or profits beyond an int, or a large magnitude
      return;
    }
    // redundant, so degree-based variable selections see the degrees of the model
    bounds.setDegreeWeight(0);
    if (support.options.debug()) {
      FzConsole.println("% redundant " + bounds);
    }
    support.implied(() -> support.pose(bounds));
  }

  // the row over both the capacity and the profit, or null
  private KnapsackRowBounds.Row row(int index, IntVar capacity, IntVar profit) {
    int[] a = rowCoefficients.get(index);
    IntVar[] vars = rowVars.get(index);
    long capacityCoefficient = 0;
    long profitCoefficient = 0;
    // IntVar keeps the identity of Object, so the map merges the terms of one variable
    Map<IntVar, Long> others = new LinkedHashMap<>();
    for (int k = 0; k < a.length; k++) {
      if (vars[k] == capacity) {
        capacityCoefficient += a[k];
      } else if (vars[k] == profit) {
        profitCoefficient += a[k];
      } else {
        others.merge(vars[k], (long) a[k], Long::sum);
      }
    }
    if (capacityCoefficient == 0
        || profitCoefficient == 0
        || others.size() > MAX_OTHERS
        || capacityCoefficient != (int) capacityCoefficient
        || profitCoefficient != (int) profitCoefficient
        || others.values().stream().anyMatch(c -> c != c.intValue())) {
      return null;
    }
    ASTConstElem node = rowNodes.get(index);
    IntVar[] y = others.keySet().toArray(new IntVar[0]);
    int[] c = others.values().stream().mapToInt(Long::intValue).toArray();
    long rhs = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    return new KnapsackRowBounds.Row(
        (int) capacityCoefficient,
        (int) profitCoefficient,
        y,
        c,
        node.getName().equals("int_lin_eq"),
        rhs);
  }
}
