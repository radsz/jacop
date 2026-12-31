/*
 * MatchGraph.java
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

package org.jacop.constraints.graph;

import java.util.Arrays;
import java.util.HashMap;
import java.util.Map;
import org.jacop.core.IntDomain;
import org.jacop.core.ValueEnumeration;

/**
 * A graph for the graph matching constraints ({@link GraphMatch}, {@link SubGraphMatch}, {@link
 * GraphIsomorphism}): for each node, its neighbours in increasing order and the kind of each
 * relation. The kind of the pair (u, v) seen from u has bit 1 when there is an edge u to v and bit
 * 2 when there is an edge v to u, so an undirected edge is kind 3 both ways and two nodes that are
 * not adjacent are kind 0. Self-loops are left out, as the matching constraints only compare
 * distinct nodes. Nodes are numbered from 0.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
final class MatchGraph {

  /** The number of nodes. */
  final int n;

  /** The neighbours of each node, in increasing order. */
  final int[][] neighbours;

  /** The kind of each relation, parallel to {@link #neighbours}. */
  final byte[][] kinds;

  /** The number of nodes of each kind 0..3 seen from each node, except the node itself. */
  final int[][] counts;

  private MatchGraph(int n, int[][] neighbours, byte[][] kinds) {
    this.n = n;
    this.neighbours = neighbours;
    this.kinds = kinds;
    counts = new int[n][4];
    for (int u = 0; u < n; u++) {
      for (byte k : kinds[u]) {
        counts[u][k]++;
      }
      counts[u][0] = n - 1 - neighbours[u].length;
    }
  }

  /**
   * The graph of an edge list.
   *
   * @param name the constraint, for the error messages.
   * @param what the graph, for the error messages.
   * @param n the number of nodes.
   * @param from the first end of each edge, a node number from base.
   * @param to the second end of each edge, a node number from base.
   * @param base the number of the first node.
   * @param directed true when edge e goes from from[e] to to[e], false for an undirected edge.
   * @return the graph.
   */
  static MatchGraph ofEdges(
      String name, String what, int n, int[] from, int[] to, int base, boolean directed) {
    if (from.length != to.length) {
      throw new IllegalArgumentException(name + ": the " + what + " edges need two ends each");
    }
    Map<Long, Integer> relation = new HashMap<>();
    for (int e = 0; e < from.length; e++) {
      int u = node(name, what, from[e], base, n);
      int v = node(name, what, to[e], base, n);
      if (u == v) {
        continue;
      }
      relation.merge(key(u, v), directed ? 1 : 3, (a, b) -> a | b);
      relation.merge(key(v, u), directed ? 2 : 3, (a, b) -> a | b);
    }
    return of(n, relation);
  }

  /**
   * The directed graph of the out-neighbour sets of its nodes. A value of a set that is no node is
   * no edge, as in MiniZinc's decomposition of {@code graph_isomorphism}, which only asks whether
   * the image of a node is in a set.
   *
   * @param out the out-neighbours of each node, node numbers from base.
   * @param base the number of the first node.
   * @return the graph.
   */
  static MatchGraph ofSets(IntDomain[] out, int base) {
    int n = out.length;
    Map<Long, Integer> relation = new HashMap<>();
    // only the values that are nodes: a set may hold billions of values
    int last = (int) Math.min(Integer.MAX_VALUE, (long) base + n - 1);
    for (int u = 0; u < n; u++) {
      IntDomain nodes = out[u].intersect(base, last);
      for (ValueEnumeration e = nodes.valueEnumeration(); e.hasMoreElements(); ) {
        int v = e.nextElement() - base;
        if (v == u) {
          continue;
        }
        relation.merge(key(u, v), 1, (a, b) -> a | b);
        relation.merge(key(v, u), 2, (a, b) -> a | b);
      }
    }
    return of(n, relation);
  }

  private static MatchGraph of(int n, Map<Long, Integer> relation) {
    int[] degree = new int[n];
    for (long k : relation.keySet()) {
      degree[(int) (k >>> 32)]++;
    }
    int[][] neighbours = new int[n][];
    for (int u = 0; u < n; u++) {
      neighbours[u] = new int[degree[u]];
    }
    int[] fill = new int[n];
    for (long k : relation.keySet()) {
      int u = (int) (k >>> 32);
      neighbours[u][fill[u]++] = (int) k;
    }
    byte[][] kinds = new byte[n][];
    for (int u = 0; u < n; u++) {
      Arrays.sort(neighbours[u]);
      kinds[u] = new byte[degree[u]];
      for (int i = 0; i < degree[u]; i++) {
        kinds[u][i] = (byte) (int) relation.get(key(u, neighbours[u][i]));
      }
    }
    return new MatchGraph(n, neighbours, kinds);
  }

  private static long key(int u, int v) {
    return ((long) u << 32) | v;
  }

  private static int node(String name, String what, int value, int base, int n) {
    long u = (long) value - base;
    if (u < 0 || u >= n) {
      throw new IllegalArgumentException(
          name
              + ": node "
              + value
              + " of the "
              + what
              + " is outside "
              + base
              + ".."
              + ((long) base + n - 1));
    }
    return (int) u;
  }

  /**
   * The kind of the pair (u, v) seen from u.
   *
   * @param u a node.
   * @param v another node.
   * @return 0 when they are not adjacent, otherwise 1, 2 or 3.
   */
  int kind(int u, int v) {
    int i = Arrays.binarySearch(neighbours[u], v);
    return i < 0 ? 0 : kinds[u][i];
  }
}
