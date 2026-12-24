/*
 * Clique.java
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
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.Copyable;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.UsesQueueVariable;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;

/**
 * Clique of an undirected graph (MiniZinc's {@code clique} of the JaCoP library): the nodes whose
 * Boolean {@code c[i]} is 1 are pairwise adjacent. Once {@code c[i] = 1} every node not adjacent to
 * i is left out, which is the propagation of the pairwise decomposition {@code not(c[i] /\ c[j])}
 * for each non-adjacent pair, with memory linear in the graph rather than quadratic in its nodes.
 * For lazy clause generation a node left out is explained by the node that left it out.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class Clique extends Constraint
    implements UsesQueueVariable, SatisfiedPresent, Copyable<Clique>, Explainable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  private final int[] from;
  private final int[] to;
  private final IntVar[] c;
  private final int base;
  private final int n;

  // the neighbours of each node, in increasing order, from 0
  private final int[][] neighbours;

  // the positions of each variable in c
  private final Map<Var, int[]> positions = new IdentityHashMap<>();

  private final int[] pending;
  private final boolean[] isPending;
  private int pendingSize;
  private final boolean[] adjacent;

  // the two selected nodes of the last failure
  private int failFirst = -1;
  private int failSecond = -1;

  /**
   * It constructs a clique constraint.
   *
   * @param from the first end of each edge, a node number from base.
   * @param to the second end of each edge, a node number from base.
   * @param c the Boolean of each node; c[i] is node base + i.
   * @param base the number of the first node.
   */
  public Clique(int[] from, int[] to, IntVar[] c, int base) {
    checkInputForNullness("c", c);
    checkInputForNullness("from", from);
    checkInputForNullness("to", to);
    if (from.length != to.length) {
      throw new IllegalArgumentException("Clique: the edges need two ends each");
    }
    for (IntVar x : c) {
      if (x.min() < 0 || x.max() > 1) {
        throw new IllegalArgumentException("Clique needs 0/1 variables, got " + x);
      }
    }
    this.numberId = idNumber.incrementAndGet();
    this.queueIndex = 1;
    this.from = Arrays.copyOf(from, from.length);
    this.to = Arrays.copyOf(to, to.length);
    this.c = Arrays.copyOf(c, c.length);
    this.base = base;
    this.n = c.length;
    MatchGraph g = MatchGraph.ofEdges("Clique", "graph", n, from, to, base, false);
    neighbours = g.neighbours;
    for (int i = 0; i < n; i++) {
      int[] p = positions.get(c[i]);
      int[] q = p == null ? new int[1] : Arrays.copyOf(p, p.length + 1);
      q[q.length - 1] = i;
      positions.put(c[i], q);
    }
    pending = new int[n];
    isPending = new boolean[n];
    adjacent = new boolean[n];
    setScope(this.c);
  }

  /**
   * It constructs a clique constraint on nodes numbered from 0.
   *
   * @param from the first end of each edge.
   * @param to the second end of each edge.
   * @param c the Boolean of each node.
   */
  public Clique(int[] from, int[] to, IntVar[] c) {
    this(from, to, c, 0);
  }

  @Override
  public void queueVariable(int level, Var v) {
    int[] p = positions.get(v);
    if (p != null && ((IntVar) v).min() == 1) {
      for (int i : p) {
        if (!isPending[i]) {
          isPending[i] = true;
          pending[pendingSize++] = i;
        }
      }
    }
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.GROUND;
  }

  @Override
  public void consistency(Store store) {
    failFirst = -1;
    failSecond = -1;
    while (pendingSize > 0) {
      int i = pending[--pendingSize];
      isPending[i] = false;
      if (c[i].min() == 1) {
        leaveOut(store, i);
      }
    }
  }

  // leaves out the nodes not adjacent to the selected node i
  private void leaveOut(Store store, int i) {
    for (int v : neighbours[i]) {
      adjacent[v] = true;
    }
    try {
      for (int j = 0; j < n; j++) {
        if (j == i || adjacent[j]) {
          continue;
        }
        IntVar x = c[j];
        if (x.min() == 1) {
          failFirst = i;
          failSecond = j;
          throw Store.failException;
        }
        if (x.max() == 1) {
          x.domain.in(store.level, x, 0, 0);
        }
      }
    } finally {
      for (int v : neighbours[i]) {
        adjacent[v] = false;
      }
    }
  }

  private boolean adjacent(int i, int j) {
    return Arrays.binarySearch(neighbours[i], j) >= 0;
  }

  @Override
  public boolean satisfied() {
    for (int i = 0; i < n; i++) {
      if (c[i].min() == 1) {
        for (int j = i + 1; j < n; j++) {
          if (c[j].max() == 1 && !adjacent(i, j)) {
            return false;
          }
        }
      } else if (c[i].max() == 1) {
        // an open node is satisfied only when it is adjacent to every node that may be selected
        for (int j = 0; j < n; j++) {
          if (j != i && c[j].max() == 1 && !adjacent(i, j)) {
            return false;
          }
        }
      }
    }
    return true;
  }

  // --- explanations for lazy clause generation

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    if (trail.kind(entry) != AtomicTrail.LE || trail.value(entry) != 0) {
      return false;
    }
    IntVar x = trail.variable(entry);
    int[] p = positions.get(x);
    if (p == null) {
      return false;
    }
    for (int j : p) {
      for (int i = 0; i < n; i++) {
        if (i != j && c[i] != x && !adjacent(i, j) && trail.minBefore(c[i], entry) == 1) {
          trail.addLowerBound(c[i], entry, out);
          return true;
        }
      }
    }
    return false;
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    int i = failFirst;
    int j = failSecond;
    failFirst = -1;
    failSecond = -1;
    if (i < 0) {
      return false;
    }
    int now = trail.size();
    if (trail.minBefore(c[i], now) != 1 || trail.minBefore(c[j], now) != 1) {
      return false;
    }
    trail.addLowerBound(c[i], now, out);
    trail.addLowerBound(c[j], now, out);
    return true;
  }

  @Override
  public Clique copy(VarMap map) {
    return new Clique(from, to, map.get(c), base);
  }

  @Override
  public String toString() {
    StringBuilder result = new StringBuilder(id()).append(" : Clique([");
    for (int e = 0; e < from.length; e++) {
      result.append(e == 0 ? "" : ", ").append(from[e]).append("-").append(to[e]);
    }
    return result
        .append("], ")
        .append(Arrays.asList(c))
        .append(", base ")
        .append(base)
        .append(")")
        .toString();
  }
}
