/*
 * PairwiseDiffnDetector.java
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
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.jacop.constraints.diffn.Diffn;
import org.jacop.core.IntVar;
import org.jacop.fz.ASTConstElem;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.SimpleNode;

/**
 * It finds rectangles whose non-overlap is written pair by pair and posts a {@link Diffn} over
 * them. A model that places boxes with origins (x_i, y_i) and fixed sizes (w_i, h_i) often states,
 * for every two boxes,
 *
 * <pre>
 *   x_i + w_i &lt;= x_j \/ x_j + w_j &lt;= x_i \/ y_i + h_i &lt;= y_j \/ y_j + h_j &lt;= y_i
 * </pre>
 *
 * <p>which flattens to a clause of four literals, each implying (or equivalent to) a difference
 * {@code u - v <= -d}. The disjunctions propagate a pair at a time; diffn reasons over all boxes
 * (energy, sweep, the cumulative profiles of the projections), and proves strip packing instances
 * that the pairs leave open.
 *
 * <p>The literals of a clause form two axes, each two opposite differences between the same two
 * variables. Which variable of the second axis belongs to the box of a variable of the first is
 * read from all clauses: the true pairing recurs in every clause of the box, the other only in one.
 * A size is the distance of every difference that starts at the variable; a variable with two sizes
 * is in no box. The diffn constraint is posted over the boxes of each group in which every two
 * boxes have their clause, so it is implied by the clauses. Sizes must be positive.
 *
 * <p>Inferring globals from their decompositions follows Leo, Mears, Tack and Garcia de la Banda
 * (Globalizer: automatically inferring global constraints from models, Artificial Intelligence 302,
 * 2022); the sweep of the non-overlapping rectangles is Beldiceanu and Carlsson (Sweep as a generic
 * pruning technique applied to the non-overlapping rectangles constraint, CP 2001).
 *
 * <p>It is off by default; the system property org.jacop.fz.pairwiseDiffn=true turns it on.
 */
public class PairwiseDiffnDetector {

  // the fewest boxes worth a diffn
  private static final int MIN_BOXES = 3;

  private final Support support;

  // the difference each literal implies: u + d <= v
  private final Map<IntVar, Difference> literal = new IdentityHashMap<>();

  private final List<IntVar[]> clauses = new ArrayList<>();

  private int posted;
  private int boxes;

  private record Difference(IntVar u, IntVar v, int d) {}

  /** A box: its origin and its sizes. */
  private record Box(IntVar x, IntVar y, int w, int h) {}

  /**
   * It creates a detector reading variables through the given support.
   *
   * @param support the support of the FlatZinc front end.
   */
  public PairwiseDiffnDetector(Support support) {
    this.support = support;
  }

  /**
   * It tells if the detection is on.
   *
   * @return true if the system property org.jacop.fz.pairwiseDiffn is true.
   */
  public static boolean enabled() {
    return Boolean.getBoolean("org.jacop.fz.pairwiseDiffn");
  }

  /**
   * It scans the model and posts a diffn over every group of boxes whose pairs are all kept apart.
   *
   * @param astTree the root of the parsed model.
   */
  public void detect(SimpleNode astTree) {
    support.forEachConstraint(astTree, this::collect);
    if (clauses.size() < MIN_BOXES) {
      return;
    }
    // the clauses as two axes each: (a, b) and (c, d) with a - b and c - d both ways
    List<Difference[]> pairs = new ArrayList<>();
    Map<IntVar, Integer> size = new IdentityHashMap<>();
    Set<IntVar> conflicting = Collections.newSetFromMap(new IdentityHashMap<>());
    for (IntVar[] clause : clauses) {
      Difference[] axes = axes(clause);
      if (axes == null) {
        continue;
      }
      pairs.add(axes);
      for (Difference e : axes) {
        Integer before = size.put(e.u(), e.d());
        if (before != null && before != e.d()) {
          conflicting.add(e.u());
        }
      }
    }
    // the votes for each pairing of a first-axis variable with a second-axis one
    Map<IntVar, Map<IntVar, Integer>> votes = new IdentityHashMap<>();
    for (Difference[] axes : pairs) {
      IntVar a = axes[0].u();
      IntVar b = axes[0].v();
      IntVar c = axes[2].u();
      IntVar d = axes[2].v();
      vote(votes, a, c);
      vote(votes, a, d);
      vote(votes, b, c);
      vote(votes, b, d);
      vote(votes, c, a);
      vote(votes, d, a);
      vote(votes, c, b);
      vote(votes, d, b);
      union(a, b);
      union(c, d);
    }
    Map<IntVar, IntVar> partner = new IdentityHashMap<>();
    for (Map.Entry<IntVar, Map<IntVar, Integer>> e : votes.entrySet()) {
      IntVar best = null;
      int most = 0;
      boolean tie = false;
      for (Map.Entry<IntVar, Integer> v : e.getValue().entrySet()) {
        if (v.getValue() > most) {
          best = v.getKey();
          most = v.getValue();
          tie = false;
        } else if (v.getValue() == most) {
          tie = true;
        }
      }
      if (best != null && !tie && most >= 2) {
        partner.put(e.getKey(), best);
      }
    }
    // the boxes and the pairs of boxes that a clause keeps apart
    Map<IntVar, Integer> boxOf = new IdentityHashMap<>();
    List<Box> all = new ArrayList<>();
    Map<Integer, Set<Integer>> apart = new HashMap<>();
    for (Difference[] axes : pairs) {
      int i = box(axes[0].u(), partner, size, conflicting, boxOf, all);
      int j = box(axes[0].v(), partner, size, conflicting, boxOf, all);
      if (i < 0 || j < 0 || i == j) {
        continue;
      }
      // the second axis must hold the partners of the first
      IntVar yi = partner.get(axes[0].u());
      IntVar yj = partner.get(axes[0].v());
      boolean matches =
          (axes[2].u() == yi && axes[2].v() == yj) || (axes[2].u() == yj && axes[2].v() == yi);
      if (!matches) {
        continue;
      }
      apart.computeIfAbsent(i, k -> new HashSet<>()).add(j);
      apart.computeIfAbsent(j, k -> new HashSet<>()).add(i);
    }
    // groups of boxes apart from each other: greedy cliques
    Set<Integer> placed = new HashSet<>();
    List<Integer> order = new ArrayList<>(apart.keySet());
    order.sort((p, q) -> Integer.compare(apart.get(q).size(), apart.get(p).size()));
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
        boolean all2 = true;
        for (int g : group) {
          if (!apart.get(k).contains(g)) {
            all2 = false;
            break;
          }
        }
        if (all2) {
          group.add(k);
        }
      }
      if (group.size() >= MIN_BOXES && oriented(group, all)) {
        placed.addAll(group);
        post(group, all);
      }
    }
    if (support.options.debug() && posted > 0) {
      FzConsole.println("% pairwise diffn: " + posted + " diffn, " + boxes + " boxes");
    }
  }

  /**
   * It tells how many diffn constraints it posted.
   *
   * @return the number of diffn constraints.
   */
  public int posted() {
    return posted;
  }

  // the two axes of a group are two classes, with one variable of each box in each
  private boolean oriented(List<Integer> group, List<Box> all) {
    IntVar first = find(all.get(group.get(0)).x());
    IntVar second = find(all.get(group.get(0)).y());
    if (first == second) {
      return false;
    }
    for (int k : group) {
      IntVar rx = find(all.get(k).x());
      IntVar ry = find(all.get(k).y());
      boolean straight = rx == first && ry == second;
      boolean swapped = rx == second && ry == first;
      if (!straight && !swapped) {
        return false;
      }
    }
    return true;
  }

  private void post(List<Integer> group, List<Box> all) {
    IntVar[][] rectangles = new IntVar[group.size()][];
    // the boxes of a group are linked by their clauses, so their first axes share one class
    IntVar axis = find(all.get(group.get(0)).x());
    for (int k = 0; k < group.size(); k++) {
      Box b = all.get(group.get(k));
      if (find(b.x()) != axis) {
        b = new Box(b.y(), b.x(), b.h(), b.w());
      }
      rectangles[k] =
          new IntVar[] {
            b.x(),
            b.y(),
            new IntVar(support.store, b.w(), b.w()),
            new IntVar(support.store, b.h(), b.h())
          };
    }
    support.pose(new Diffn(rectangles, false));
    posted++;
    boxes += group.size();
  }

  // the axis classes: the variables compared on one axis of some clause
  private final Map<IntVar, IntVar> parent = new IdentityHashMap<>();

  private IntVar find(IntVar v) {
    IntVar root = v;
    IntVar p;
    while ((p = parent.get(root)) != null && p != root) {
      root = p;
    }
    IntVar w = v;
    while (w != root) {
      IntVar next = parent.get(w);
      parent.put(w, root);
      w = next;
    }
    return root;
  }

  private void union(IntVar a, IntVar b) {
    IntVar ra = find(a);
    IntVar rb = find(b);
    if (ra != rb) {
      parent.put(ra, rb);
    }
  }

  private static void vote(Map<IntVar, Map<IntVar, Integer>> votes, IntVar a, IntVar b) {
    votes.computeIfAbsent(a, k -> new IdentityHashMap<>()).merge(b, 1, Integer::sum);
  }

  // the box of a first-axis variable, made on first sight; -1 if it has no box
  private static int box(
      IntVar x,
      Map<IntVar, IntVar> partner,
      Map<IntVar, Integer> size,
      Set<IntVar> conflicting,
      Map<IntVar, Integer> boxOf,
      List<Box> all) {
    Integer known = boxOf.get(x);
    if (known != null) {
      return known;
    }
    IntVar y = partner.get(x);
    if (y == null
        || partner.get(y) != x
        || conflicting.contains(x)
        || conflicting.contains(y)
        || boxOf.containsKey(y)) {
      return -1;
    }
    Integer w = size.get(x);
    Integer h = size.get(y);
    if (w == null || h == null || w <= 0 || h <= 0) {
      return -1;
    }
    all.add(new Box(x, y, w, h));
    boxOf.put(x, all.size() - 1);
    boxOf.put(y, all.size() - 1);
    return all.size() - 1;
  }

  // the four differences of a clause as [a - b, b - a, c - d, d - c], or null
  private Difference[] axes(IntVar[] clause) {
    if (clause.length != 4) {
      return null;
    }
    Difference[] e = new Difference[4];
    for (int k = 0; k < 4; k++) {
      e[k] = literal.get(clause[k]);
      if (e[k] == null) {
        return null;
      }
    }
    // pair the literals: the opposite of e[0] is among the other three
    for (int k = 1; k < 4; k++) {
      if (e[k].u() == e[0].v() && e[k].v() == e[0].u()) {
        Difference[] rest = new Difference[2];
        int r = 0;
        for (int m = 1; m < 4; m++) {
          if (m != k) {
            rest[r++] = e[m];
          }
        }
        if (rest[0].u() != rest[1].v() || rest[0].v() != rest[1].u()) {
          return null;
        }
        Set<IntVar> distinct = Collections.newSetFromMap(new IdentityHashMap<>());
        distinct.add(e[0].u());
        distinct.add(e[0].v());
        distinct.add(rest[0].u());
        distinct.add(rest[0].v());
        if (distinct.size() != 4) {
          return null;
        }
        return new Difference[] {e[0], e[k], rest[0], rest[1]};
      }
    }
    return null;
  }

  private void collect(ASTConstElem node) {
    switch (node.getName()) {
      case "int_lin_le_imp", "int_lin_le_reif" -> {
        int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
        IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(1));
        int c = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
        IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
        if (a == null || a.length != 2 || v.length != 2 || v[0] == v[1] || b.singleton()) {
          return;
        }
        // a0 * v0 + a1 * v1 <= c
        if (a[0] == 1 && a[1] == -1) {
          literal.putIfAbsent(b, new Difference(v[0], v[1], -c));
        } else if (a[0] == -1 && a[1] == 1) {
          literal.putIfAbsent(b, new Difference(v[1], v[0], -c));
        }
      }
      case "bool_clause" -> {
        IntVar[] pos = support.getVarArray((SimpleNode) node.jjtGetChild(0));
        IntVar[] neg = support.getVarArray((SimpleNode) node.jjtGetChild(1));
        if (pos.length == 4 && neg.length == 0) {
          clauses.add(pos);
        }
      }
      default -> {
        // not read
      }
    }
  }
}
