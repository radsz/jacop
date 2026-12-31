/*
 * TokenAggregationDetector.java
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
import org.jacop.constraints.CountValues;
import org.jacop.constraints.LinearInt;
import org.jacop.core.IntVar;
import org.jacop.core.ValueEnumeration;
import org.jacop.fz.ASTConstElem;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.SimpleNode;

/**
 * It aggregates interchangeable unit tokens into counts. A model that splits the demand of a
 * customer into unit tokens gives each token a variable x_t (the facility that serves it) and a
 * cost c[x_t] read from the customer's cost array; a cardinality constraint counts the tokens of
 * each facility. The linear relaxation of such a model sees neither the costs (they are element
 * constraints) nor how many tokens of a customer go to a facility, so its bound is the cheapest
 * facility of every token, whatever the capacities.
 *
 * <p>For every cardinality constraint over tokens x_1..x_n with values V and counters N[v], the
 * tokens are grouped by their cost array (tokens with no cost form one group), and for every group
 * g and value v a counter y[g,v] = |{t in g : x_t = v}| is posted with the rows
 *
 * <ul>
 *   <li>sum over v of y[g,v] = |g| (at most |g| when a token of a group with no cost can take a
 *       value outside V; a group with a cost array gets counters for those values too),
 *   <li>sum over t in g of c[x_t] = sum over v of c[v] * y[g,v] for a group with a cost array,
 *   <li>N[v] = sum over g of y[g,v].
 * </ul>
 *
 * <p>The rows hold for every grouping of the tokens, so the constraints are redundant. They give
 * the relaxation the transportation problem between groups and values, which with the capacities
 * and the opening Booleans of the model is the textbook relaxation of capacitated facility
 * location. On the 2026 MiniZinc Challenge warehouse model (wlp02, 3,219 tokens of 253 stores over
 * 100 facilities) the root bound rises from 43,502 to 49,480 (best known solution 53,031).
 *
 * <p>The aggregation of identical columns is a presolve reduction of mixed integer programming
 * (Achterberg, Bixby, Gu, Rothberg and Weninger, Presolve reductions in mixed integer programming,
 * INFORMS Journal on Computing 32(2), 2020: parallel columns); the counts are the occurrence
 * representation of a multiset (Frisch, Harvey, Jefferson, Martinez-Hernandez and Miguel, Essence:
 * a constraint language for specifying combinatorial problems, Constraints 13(3), 2008).
 *
 * <p>It is off by default; the system property org.jacop.fz.tokenAggregation=true turns it on.
 */
public class TokenAggregationDetector {

  // the most counters posted for one cardinality constraint
  private static final int MAX_COUNTERS = 200_000;

  // the fewest tokens per group, on average, worth the counters
  private static final int MIN_GROUP = 2;

  private static final Set<String> GATE_KINDS = Set.of("jacop_count_values");

  private final Support support;

  // the cost of each index variable: its first element over a constant array
  private final Map<IntVar, Cost> costs = new IdentityHashMap<>();

  private final List<Count> counts = new ArrayList<>();

  private int posted;
  private int groups;
  private int counters;

  /** The cost c[x] of an index variable x, read by an element constraint. */
  private static final class Cost {
    private final IntVar value;
    private final int[] array;
    private final int first;

    Cost(IntVar value, int[] array, int first) {
      this.value = value;
      this.array = array;
      this.first = first;
    }

    IntVar value() {
      return value;
    }

    int[] array() {
      return array;
    }

    int first() {
      return first;
    }
  }

  /** A cardinality constraint: counter[k] is the number of x equal to values[k]. */
  private static final class Count {
    private final IntVar[] x;
    private final int[] values;
    private final IntVar[] counter;

    Count(IntVar[] x, int[] values, IntVar[] counter) {
      this.x = x;
      this.values = values;
      this.counter = counter;
    }

    IntVar[] x() {
      return x;
    }

    int[] values() {
      return values;
    }

    IntVar[] counter() {
      return counter;
    }
  }

  /** The key of a cost array: equal arrays with equal first indices are one key. */
  private record ArrayKey(int[] array, int first) {
    @Override
    public boolean equals(Object o) {
      return o instanceof ArrayKey(int[] otherArray, int otherFirst)
          && first == otherFirst
          && Arrays.equals(array, otherArray);
    }

    @Override
    public int hashCode() {
      return 31 * Arrays.hashCode(array) + first;
    }

    @Override
    public String toString() {
      return first + ":" + Arrays.toString(array);
    }
  }

  /**
   * It creates a detector reading variables through the given support.
   *
   * @param support the support of the FlatZinc front end.
   */
  public TokenAggregationDetector(Support support) {
    this.support = support;
  }

  /**
   * It tells if the detection is on.
   *
   * @return true if the system property org.jacop.fz.tokenAggregation is true.
   */
  public static boolean enabled() {
    return Boolean.getBoolean("org.jacop.fz.tokenAggregation");
  }

  /**
   * It scans the constraint items of the model and posts the counts of the token groups. It is
   * called after the constraints of the model are posted.
   *
   * @param astTree the root of the parsed model.
   */
  public void detect(SimpleNode astTree) {
    if (!support.hasConstraint(astTree, GATE_KINDS)) {
      return;
    }
    support.forEachConstraint(astTree, this::collect);
    for (Count c : counts) {
      aggregate(c);
    }
    if (support.options.debug() && posted > 0) {
      FzConsole.println(
          "% token aggregation: "
              + posted
              + " cardinality constraints, "
              + groups
              + " groups, "
              + counters
              + " counters");
    }
  }

  /**
   * It tells how many cardinality constraints got the counts of their groups.
   *
   * @return the number of aggregated cardinality constraints.
   */
  public int posted() {
    return posted;
  }

  private void collect(ASTConstElem node) {
    switch (node.getName()) {
      case "array_int_element", "array_var_int_element" -> element(node, 1);
      case "jacop_array_var_int_element_nonshifted", "jacop_array_int_element_nonshifted" ->
          element(node, support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3)));
      case "jacop_count_values" ->
          counts.add(
              new Count(
                  support.getVarArray((SimpleNode) node.jjtGetChild(0)),
                  support.getIntArray((SimpleNode) node.jjtGetChild(1)),
                  support.getVarArray((SimpleNode) node.jjtGetChild(2))));
      default -> {
        // not read
      }
    }
  }

  private void element(ASTConstElem node, int first) {
    IntVar index = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    IntVar value = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    if (index.singleton() || costs.containsKey(index)) {
      return;
    }
    IntVar[] vars = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int[] array = new int[vars.length];
    for (int k = 0; k < vars.length; k++) {
      if (!vars[k].singleton()) {
        return;
      }
      array[k] = vars[k].value();
    }
    costs.put(index, new Cost(value, array, first));
  }

  private void aggregate(Count c) {
    IntVar[] x = c.x();
    int[] values = c.values();
    if (x.length < 2 * MIN_GROUP || values.length == 0 || values.length != c.counter().length) {
      return;
    }
    Map<IntVar, Boolean> seen = new IdentityHashMap<>();
    for (IntVar v : x) {
      if (seen.put(v, Boolean.TRUE) != null) {
        return;
      }
    }
    for (int i = 0; i < values.length; i++) {
      for (int j = i + 1; j < values.length; j++) {
        if (values[i] == values[j]) {
          return;
        }
      }
    }
    // the tokens grouped by cost array; null is the group of the tokens with no cost
    Map<ArrayKey, List<IntVar>> byArray = new LinkedHashMap<>();
    for (IntVar v : x) {
      Cost cost = costs.get(v);
      ArrayKey key = cost == null ? null : new ArrayKey(cost.array(), cost.first());
      byArray.computeIfAbsent(key, k -> new ArrayList<>()).add(v);
    }
    int g = byArray.size();
    // one group counts what the cardinality constraint counts already, and groups without a cost
    // add counts that no row prices
    if (g < 2
        || g == x.length
        || x.length < (long) MIN_GROUP * g
        || byArray.keySet().stream().allMatch(k -> k == null)) {
      return;
    }
    if ((long) g * values.length > MAX_COUNTERS) {
      return;
    }
    if (!costsFit(byArray)) {
      return;
    }
    // the values each group counts: a group with a cost array counts the values of its tokens
    // outside V too, so that its cost row prices them
    List<int[]> countedOf = new ArrayList<>();
    List<Boolean> coveredOf = new ArrayList<>();
    long total = 0;
    for (Map.Entry<ArrayKey, List<IntVar>> e : byArray.entrySet()) {
      boolean covered = covers(values, e.getValue());
      int[] counted =
          covered || e.getKey() == null ? values : withUncounted(e.getKey(), e.getValue(), values);
      countedOf.add(counted);
      coveredOf.add(covered || e.getKey() != null);
      total += counted.length;
    }
    if (total > MAX_COUNTERS) {
      return;
    }
    List<List<IntVar>> perValue = new ArrayList<>();
    for (int k = 0; k < values.length; k++) {
      perValue.add(new ArrayList<>());
    }
    int index = 0;
    for (Map.Entry<ArrayKey, List<IntVar>> e : byArray.entrySet()) {
      group(e.getKey(), e.getValue(), values, countedOf.get(index), coveredOf.get(index), perValue);
      index++;
    }
    // the counter of each value is the sum of the counters of the groups
    for (int k = 0; k < values.length; k++) {
      List<IntVar> ys = perValue.get(k);
      IntVar[] vars = new IntVar[ys.size() + 1];
      int[] weights = new int[vars.length];
      for (int i = 0; i < ys.size(); i++) {
        vars[i] = ys.get(i);
        weights[i] = 1;
      }
      vars[ys.size()] = c.counter()[k];
      weights[ys.size()] = -1;
      support.pose(new LinearInt(vars, weights, "==", 0));
    }
    posted++;
  }

  // whether every row of costs times counts stays within int
  private static boolean costsFit(Map<ArrayKey, List<IntVar>> byArray) {
    for (Map.Entry<ArrayKey, List<IntVar>> e : byArray.entrySet()) {
      ArrayKey key = e.getKey();
      if (key == null) {
        continue;
      }
      long n = e.getValue().size();
      for (int a : key.array()) {
        if (Math.abs((long) a) * n > Integer.MAX_VALUE / 4) {
          return false;
        }
      }
      for (IntVar t : e.getValue()) {
        if (t.min() < key.first() || t.max() >= key.first() + key.array().length) {
          // the element constrains the index to its array, so the posted index lies within it
          return false;
        }
      }
    }
    return true;
  }

  // the counters of one group, their sum and their cost
  private void group(
      ArrayKey key,
      List<IntVar> tokens,
      int[] values,
      int[] counted,
      boolean covered,
      List<List<IntVar>> perValue) {
    IntVar[] xs = tokens.toArray(new IntVar[0]);
    IntVar[] ys = new IntVar[counted.length];
    for (int k = 0; k < counted.length; k++) {
      int can = 0;
      for (IntVar t : xs) {
        if (t.dom().contains(counted[k])) {
          can++;
        }
      }
      ys[k] = new IntVar(support.store, 0, can);
      if (k < values.length) {
        perValue.get(k).add(ys[k]);
      }
    }
    support.pose(new CountValues(xs, ys, counted));
    int[] ones = new int[ys.length];
    Arrays.fill(ones, 1);
    support.pose(new LinearInt(ys, ones, covered ? "==" : "<=", xs.length));
    if (key != null) {
      // sum of the costs of the tokens = sum of c[v] * y[v]
      IntVar[] vars = new IntVar[xs.length + ys.length];
      int[] weights = new int[vars.length];
      for (int i = 0; i < xs.length; i++) {
        vars[i] = costs.get(xs[i]).value();
        weights[i] = 1;
      }
      for (int k = 0; k < ys.length; k++) {
        int v = counted[k] - key.first();
        vars[xs.length + k] = ys[k];
        weights[xs.length + k] = v >= 0 && v < key.array().length ? -key.array()[v] : 0;
      }
      support.pose(new LinearInt(vars, weights, "==", 0));
    }
    groups++;
    counters += ys.length;
  }

  // whether V holds every value of the tokens; the values are listed from the domain, since the
  // interval of a domain such as {1, 500000000} spans a hole of half a billion values
  private static boolean covers(int[] values, List<IntVar> tokens) {
    for (IntVar t : tokens) {
      for (ValueEnumeration e = t.dom().valueEnumeration(); e.hasMoreElements(); ) {
        if (indexOf(values, e.nextElement()) < 0) {
          return false;
        }
      }
    }
    return true;
  }

  // the values V followed by the values of the tokens outside V, which lie within the cost array
  private static int[] withUncounted(ArrayKey key, List<IntVar> xs, int[] values) {
    int[] all = Arrays.copyOf(values, values.length + key.array().length);
    int n = values.length;
    for (int v = key.first(); v < key.first() + key.array().length; v++) {
      if (indexOf(values, v) >= 0) {
        continue;
      }
      for (IntVar t : xs) {
        if (t.dom().contains(v)) {
          all[n++] = v;
          break;
        }
      }
    }
    return Arrays.copyOf(all, n);
  }

  private static int indexOf(int[] values, int v) {
    for (int k = 0; k < values.length; k++) {
      if (values[k] == v) {
        return k;
      }
    }
    return -1;
  }
}
