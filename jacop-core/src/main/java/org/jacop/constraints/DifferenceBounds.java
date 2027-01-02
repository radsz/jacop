/*
 * DifferenceBounds.java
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

package org.jacop.constraints;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import org.jacop.core.IntVar;

/**
 * Difference constraints y - x &lt;= w over a few variables and their bounds, solved by
 * Bellman-Ford: the tightest bounds they imply, or that a cycle of them is negative (no solution).
 * Propagating such constraints bound by bound moves round a negative cycle by its weight per pass,
 * which over wide domains takes as many passes as values.
 */
final class DifferenceBounds {

  /** The node of zero, for a bound x &lt;= w or -x &lt;= w. */
  static final int ZERO = -1;

  private final List<IntVar> vars = new ArrayList<>();

  private int[] from = new int[8];

  private int[] to = new int[8];

  private long[] weight = new long[8];

  private int edges;

  /** It removes every variable and constraint. */
  void clear() {
    vars.clear();
    edges = 0;
  }

  /** The number of constraints, to drop the ones added after it with {@link #drop}. */
  int mark() {
    return edges;
  }

  /** It drops the constraints added after the mark. */
  void drop(int mark) {
    edges = mark;
  }

  /** The node of a variable, which it adds if it is new. */
  int node(IntVar x) {
    for (int k = 0; k < vars.size(); k++) {
      if (vars.get(k) == x) {
        return k;
      }
    }
    vars.add(x);
    return vars.size() - 1;
  }

  /** The variables, by node. */
  List<IntVar> vars() {
    return vars;
  }

  /** It adds y - x &lt;= w for the nodes x and y, either of which may be ZERO. */
  void atMost(int y, int x, long w) {
    if (edges == from.length) {
      from = Arrays.copyOf(from, 2 * edges);
      to = Arrays.copyOf(to, 2 * edges);
      weight = Arrays.copyOf(weight, 2 * edges);
    }
    from[edges] = x;
    to[edges] = y;
    weight[edges] = w;
    edges++;
  }

  /**
   * The largest value of each variable the constraints and the bounds imply, or with lowest true
   * the negated smallest value, by node; null if they have no solution.
   */
  long[] bounds(boolean lowest) {
    int n = vars.size();
    // node n is zero: x - zero <= x.max() and zero - x <= -x.min()
    long[] dist = new long[n + 1];
    Arrays.fill(dist, Long.MAX_VALUE);
    dist[n] = 0;
    for (int pass = 0; pass <= n + 1; pass++) {
      boolean changed = relaxBounds(dist, lowest);
      changed |= relaxEdges(dist, lowest);
      if (!changed) {
        return dist;
      }
    }
    // still shorter after n + 1 passes: a negative cycle
    return null;
  }

  private boolean relaxEdges(long[] dist, boolean lowest) {
    int n = vars.size();
    boolean changed = false;
    for (int e = 0; e < edges; e++) {
      int u = from[e] == ZERO ? n : from[e];
      int v = to[e] == ZERO ? n : to[e];
      changed |= lowest ? relax(dist, v, u, weight[e]) : relax(dist, u, v, weight[e]);
    }
    return changed;
  }

  private boolean relaxBounds(long[] dist, boolean lowest) {
    int n = vars.size();
    boolean changed = false;
    for (int k = 0; k < n; k++) {
      long max = vars.get(k).max();
      long negatedMin = -(long) vars.get(k).min();
      changed |= relax(dist, lowest ? k : n, lowest ? n : k, max);
      changed |= relax(dist, lowest ? n : k, lowest ? k : n, negatedMin);
    }
    return changed;
  }

  // the edge u -> v of weight w shortens the path to v
  private static boolean relax(long[] dist, int u, int v, long w) {
    if (dist[u] == Long.MAX_VALUE || dist[u] + w >= dist[v]) {
      return false;
    }
    dist[v] = dist[u] + w;
    return true;
  }
}
