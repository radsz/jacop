/*
 * GatedAlldifferentDetector.java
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
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.jacop.constraints.AlldifferentExcept;
import org.jacop.constraints.LinearInt;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.fz.ASTConstElem;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.SimpleNode;

/**
 * It finds items whose values must differ pairwise when their keys are equal and present, and posts
 * an all-different over the pairs (key, value) of the present items. A model that gives each group
 * a facility f (0 for an unused group) and a day d often states, for every two groups,
 *
 * <pre>
 *   f_i != 0 /\ f_j != 0 /\ f_i = f_j -&gt; d_i != d_j
 * </pre>
 *
 * <p>which flattens to a clause {@code f_i = 0 \/ f_j = 0 \/ f_i != f_j \/ d_i != d_j} of
 * half-reified literals (MiniZinc may drop one of the absence literals, which the inequality of the
 * keys then covers). The clauses propagate a pair at a time; the all-different counts the free
 * slots of each key. Each item gets {@code z = W f + d - min d}, which encodes the pair (f, d) one
 * to one, and the all-different leaves out the values of z with f = 0. A clause with the absence
 * value c on its keys, the inequality of the keys and the inequality of the values implies that two
 * items differ in z or one of them has f = c, so the constraint is implied by the clauses. Which
 * key belongs to which value is read from all clauses: the true pairing recurs in every clause of
 * an item. The all-different is posted over the items of each group in which every two items have
 * their clause or keys or values that cannot meet.
 *
 * <p>The idea is the optional all-different of scheduling with optional activities (Laborie,
 * Rogerie, Shaw and Vilim, Reasoning with conditional time-intervals, Part II: an algebraical model
 * for resources, FLAIRS 2009) and the alldifferent_except of Beldiceanu, Carlsson and Rampon
 * (Global constraint catalog); it was found in the MiniZinc Challenge gfd-schedule model of 2015
 * and 2016, where the pairs leave one instance without a solution in 120 s that the all-different
 * proves in 1 s.
 *
 * <p>It is off by default; the system property org.jacop.fz.gatedAlldifferent=true turns it on.
 */
public class GatedAlldifferentDetector {

  private static final int MIN_ITEMS = 3;

  // the absence value of a gate whose keys cannot be absent
  private static final int ANY = Integer.MIN_VALUE;

  private final Support support;

  // b -> x != y
  private final Map<IntVar, IntVar[]> unequal = new IdentityHashMap<>();
  // b -> x = c
  private final Map<IntVar, IntVar> equalVar = new IdentityHashMap<>();
  private final Map<IntVar, Integer> equalValue = new IdentityHashMap<>();
  private final List<IntVar[]> clauses = new ArrayList<>();
  // x != y posted unconditionally
  private final List<IntVar[]> plain = new ArrayList<>();

  private int posted;
  private int items;

  /** A clause read as: key pair, value pair and the absence value of the keys. */
  private record Gate(IntVar k1, IntVar k2, IntVar v1, IntVar v2, int absent) {}

  /**
   * It creates a detector reading variables through the given support.
   *
   * @param support the support of the FlatZinc front end.
   */
  public GatedAlldifferentDetector(Support support) {
    this.support = support;
  }

  /**
   * It tells if the detection is on.
   *
   * @return true if the system property org.jacop.fz.gatedAlldifferent is true.
   */
  public static boolean enabled() {
    return Boolean.getBoolean("org.jacop.fz.gatedAlldifferent");
  }

  /**
   * It tells how many all-different constraints it posted.
   *
   * @return the number of constraints.
   */
  public int posted() {
    return posted;
  }

  /**
   * It scans the model and posts an all-different over every group of gated items.
   *
   * @param astTree the root of the parsed model.
   */
  public void detect(SimpleNode astTree) {
    support.forEachConstraint(astTree, this::collect);
    List<Gate> gates = new ArrayList<>();
    for (IntVar[] clause : clauses) {
      Gate g = gate(clause);
      if (g != null) {
        gates.add(g);
      }
    }
    if (gates.size() < MIN_ITEMS) {
      return;
    }
    // clauses of the two inequalities alone, for keys that cannot be absent: the keys are the pair
    // of variables that the gates use as keys and never as values
    Set<IntVar> keySide = Collections.newSetFromMap(new IdentityHashMap<>());
    Set<IntVar> valueSide = Collections.newSetFromMap(new IdentityHashMap<>());
    for (Gate g : gates) {
      keySide.add(g.k1());
      keySide.add(g.k2());
      valueSide.add(g.v1());
      valueSide.add(g.v2());
    }
    for (IntVar[] all : clauses) {
      IntVar[] clause =
          Arrays.stream(all).filter(b -> !b.singleton() || b.value() != 0).toArray(IntVar[]::new);
      if (clause.length == 1 && unequal.get(clause[0]) != null) {
        // the other literals are false: the values differ in any case
        plain.add(unequal.get(clause[0]));
        continue;
      }
      if (clause.length != 2 || unequal.get(clause[0]) == null || unequal.get(clause[1]) == null) {
        continue;
      }
      Gate found = null;
      int ways = 0;
      for (int k = 0; k < 2; k++) {
        IntVar[] key = unequal.get(clause[k]);
        IntVar[] val = unequal.get(clause[1 - k]);
        boolean keys = !valueSide.contains(key[0]) && !valueSide.contains(key[1]);
        boolean vals = !keySide.contains(val[0]) && !keySide.contains(val[1]);
        boolean seen = valueSide.contains(val[0]) || valueSide.contains(val[1]);
        if (keys
            && vals
            && seen
            && key[0] != key[1]
            && val[0] != val[1]
            && !val[0].singleton()
            && !val[1].singleton()) {
          found = new Gate(key[0], key[1], val[0], val[1], ANY);
          ways++;
        }
      }
      if (ways == 1) {
        gates.add(found);
      }
    }
    // the votes of each value variable for the keys it meets
    Map<IntVar, Map<IntVar, Integer>> votes = new IdentityHashMap<>();
    for (Gate g : gates) {
      for (IntVar v : new IntVar[] {g.v1(), g.v2()}) {
        Map<IntVar, Integer> m = votes.computeIfAbsent(v, x -> new IdentityHashMap<>());
        m.merge(g.k1(), 1, Integer::sum);
        if (g.k2() != g.k1()) {
          m.merge(g.k2(), 1, Integer::sum);
        }
      }
    }
    Map<IntVar, IntVar> keyOf = new IdentityHashMap<>();
    for (Map.Entry<IntVar, Map<IntVar, Integer>> e : votes.entrySet()) {
      IntVar best = null;
      int most = 0;
      boolean tie = false;
      for (Map.Entry<IntVar, Integer> c : e.getValue().entrySet()) {
        if (c.getValue() > most) {
          best = c.getKey();
          most = c.getValue();
          tie = false;
        } else if (c.getValue() == most) {
          tie = true;
        }
      }
      if (best != null && !tie && most >= 2) {
        keyOf.put(e.getKey(), best);
      }
    }
    // the items (by value variable), the pairs kept apart and the absence value
    Map<IntVar, Integer> index = new IdentityHashMap<>();
    List<IntVar> values = new ArrayList<>();
    Map<Integer, Set<Integer>> apart = new HashMap<>();
    Integer absent = null;
    for (Gate g : gates) {
      IntVar a = keyOf.get(g.v1());
      IntVar b = keyOf.get(g.v2());
      boolean matches =
          a != null && b != null && (a == g.k1() && b == g.k2() || a == g.k2() && b == g.k1());
      if (!matches || g.absent() != ANY && absent != null && absent != g.absent()) {
        continue;
      }
      if (g.absent() != ANY) {
        absent = g.absent();
      }
      int i = index.computeIfAbsent(g.v1(), x -> add(values, x));
      int j = index.computeIfAbsent(g.v2(), x -> add(values, x));
      apart.computeIfAbsent(i, k -> new HashSet<>()).add(j);
      apart.computeIfAbsent(j, k -> new HashSet<>()).add(i);
    }
    if (absent == null) {
      return;
    }
    // values that differ in any case are apart too (items whose keys are the same constant)
    for (IntVar[] p : plain) {
      Integer i = index.get(p[0]);
      Integer j = index.get(p[1]);
      if (i != null && j != null && !i.equals(j)) {
        apart.get(i).add(j);
        apart.get(j).add(i);
      }
    }
    if (support.options.debug()) {
      FzConsole.println(
          "% gated alldifferent scan: "
              + gates.size()
              + " gates, "
              + keyOf.size()
              + " keys, "
              + values.size()
              + " items");
    }
    List<Integer> order = new ArrayList<>(apart.keySet());
    order.sort((p, q) -> Integer.compare(apart.get(q).size(), apart.get(p).size()));
    Set<Integer> placed = new HashSet<>();
    for (int start : order) {
      if (placed.contains(start)) {
        continue;
      }
      List<Integer> group = new ArrayList<>();
      group.add(start);
      for (int k : order) {
        if (k == start || placed.contains(k)) {
          continue;
        }
        boolean all = true;
        for (int g : group) {
          if (!separated(k, g, apart, values, keyOf, absent)) {
            all = false;
            break;
          }
        }
        if (all) {
          group.add(k);
        }
      }
      if (group.size() >= MIN_ITEMS) {
        placed.addAll(group);
        post(group, values, keyOf, absent);
      }
    }
    if (support.options.debug() && posted > 0) {
      FzConsole.println("% gated alldifferent: " + posted + " constraints, " + items + " items");
    }
  }

  private static int add(List<IntVar> values, IntVar x) {
    values.add(x);
    return values.size() - 1;
  }

  // two items kept apart by a clause, or whose keys (but the absence value) or values cannot meet
  private static boolean separated(
      int i,
      int j,
      Map<Integer, Set<Integer>> apart,
      List<IntVar> values,
      Map<IntVar, IntVar> keyOf,
      int absent) {
    if (apart.get(i).contains(j)) {
      return true;
    }
    IntVar vi = values.get(i);
    IntVar vj = values.get(j);
    if (!vi.dom().isIntersecting(vj.dom())) {
      return true;
    }
    IntDomain common = keyOf.get(vi).dom().intersect(keyOf.get(vj).dom());
    return common.isEmpty() || common.getSize() == 1 && common.contains(absent);
  }

  private void post(
      List<Integer> group, List<IntVar> values, Map<IntVar, IntVar> keyOf, int absent) {
    int low = Integer.MAX_VALUE;
    int high = Integer.MIN_VALUE;
    long keyLow = Long.MAX_VALUE;
    long keyHigh = Long.MIN_VALUE;
    for (int k : group) {
      IntVar v = values.get(k);
      IntVar key = keyOf.get(v);
      low = Math.min(low, v.min());
      high = Math.max(high, v.max());
      keyLow = Math.min(keyLow, Math.min(key.min(), absent));
      keyHigh = Math.max(keyHigh, Math.max(key.max(), absent));
    }
    long width = (long) high - low + 1;
    if (width * Math.max(Math.abs(keyLow), Math.abs(keyHigh) + 1) + width > IntDomain.MAX_INT) {
      return;
    }
    int w = (int) width;
    IntVar[] z = new IntVar[group.size()];
    for (int n = 0; n < group.size(); n++) {
      IntVar v = values.get(group.get(n));
      IntVar key = keyOf.get(v);
      z[n] = new IntVar(support.store, (int) (w * keyLow), (int) (w * keyHigh + w - 1));
      // z = w key + v - low
      support.pose(new LinearInt(new IntVar[] {z[n], key, v}, new int[] {1, -w, -1}, "==", -low));
    }
    support.pose(new AlldifferentExcept(z, new IntervalDomain(w * absent, w * absent + w - 1)));
    posted++;
    items += group.size();
  }

  // the clause as gated inequality, or null
  private Gate gate(IntVar[] clause) {
    List<IntVar[]> ne = new ArrayList<>();
    List<IntVar> eqVars = new ArrayList<>();
    Integer value = null;
    for (IntVar b : clause) {
      if (b.singleton()) {
        if (b.value() == 0) {
          // a false literal adds nothing to the clause
          continue;
        }
        return null;
      }
      IntVar[] pair = unequal.get(b);
      if (pair != null) {
        ne.add(pair);
        continue;
      }
      IntVar x = equalVar.get(b);
      if (x == null || value != null && !value.equals(equalValue.get(b))) {
        return null;
      }
      value = equalValue.get(b);
      eqVars.add(x);
    }
    if (ne.size() != 2 || eqVars.isEmpty()) {
      return null;
    }
    for (int k = 0; k < 2; k++) {
      IntVar[] key = ne.get(k);
      IntVar[] val = ne.get(1 - k);
      boolean onKeys = eqVars.stream().allMatch(x -> x == key[0] || x == key[1]);
      boolean distinct =
          key[0] != key[1] && val[0] != val[1] && !val[0].singleton() && !val[1].singleton();
      if (onKeys && distinct && !onKeysOf(eqVars, val)) {
        return new Gate(key[0], key[1], val[0], val[1], value);
      }
    }
    return null;
  }

  private static boolean onKeysOf(List<IntVar> eqVars, IntVar[] pair) {
    return eqVars.stream().allMatch(x -> x == pair[0] || x == pair[1]);
  }

  private void collect(ASTConstElem node) {
    switch (node.getName()) {
      case "int_lin_ne_imp", "int_lin_ne_reif" -> {
        int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
        IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(1));
        int c = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
        IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
        if (a != null
            && a.length == 2
            && v.length == 2
            && c == 0
            && a[0] == -a[1]
            && Math.abs(a[0]) == 1) {
          unequal.putIfAbsent(b, v);
        }
      }
      case "int_ne" -> {
        IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
        IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
        plain.add(new IntVar[] {x, y});
      }
      case "int_lin_ne" -> {
        int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
        IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(1));
        int c = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
        if (a != null
            && a.length == 2
            && v.length == 2
            && c == 0
            && a[0] == -a[1]
            && Math.abs(a[0]) == 1) {
          plain.add(v);
        }
      }
      case "int_ne_imp", "int_ne_reif" -> {
        IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
        IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
        IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
        unequal.putIfAbsent(b, new IntVar[] {x, y});
      }
      case "int_eq_imp", "int_eq_reif" -> {
        ASTScalarFlatExpr second = (ASTScalarFlatExpr) node.jjtGetChild(1);
        IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
        IntVar y = support.getVariable(second);
        IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
        if (y.singleton() && !x.singleton()) {
          equalVar.putIfAbsent(b, x);
          equalValue.putIfAbsent(b, y.value());
        }
      }
      case "bool_clause" -> {
        IntVar[] pos = support.getVarArray((SimpleNode) node.jjtGetChild(0));
        IntVar[] neg = support.getVarArray((SimpleNode) node.jjtGetChild(1));
        if (pos.length >= 2 && pos.length <= 4 && neg.length == 0) {
          clauses.add(pos);
        }
      }
      default -> {
        // not read
      }
    }
  }
}
