/*
 * InducedSubgraphMatch.java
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
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;

/**
 * The adjacency part of an induced subgraph isomorphism: {@code match[i]} is the node of a target
 * graph that node i of a source graph maps to, and every two distinct source nodes i and j are in
 * the same relation as their images (adjacent or not, and for directed graphs in which direction),
 * so the source graph is isomorphic to the subgraph the images induce. That the images are distinct
 * and that a node maps to a node of the same type is left to the {@link
 * org.jacop.constraints.Alldistinct} and the domains {@link GraphMatch} posts with it.
 *
 * <p>It propagates by forward checking, as in the subgraph isomorphism models of Zampelli, Deville
 * and Solnon (Solving subgraph isomorphism problems with constraint programming, Constraints 15(3),
 * 2010): once {@code match[i] = a}, the image of a neighbour j of i of kind k is limited to the
 * neighbours of a of kind k, and the image of a node j that is not adjacent to i is not a neighbour
 * of a. For lazy clause generation a removal is explained by {@code match[i] = a} and the earlier
 * removals of the other values that the rule allows.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public final class InducedSubgraphMatch extends Constraint
    implements UsesQueueVariable, SatisfiedPresent, Copyable<InducedSubgraphMatch>, Explainable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  // a bound atom of a wider range than this is not explained value by value
  private static final int EXPLAINED_RANGE = 1 << 16;

  private final MatchGraph source;
  private final MatchGraph target;
  private final IntVar[] match;
  private final int base;

  // the positions of each variable in match
  private final Map<Var, int[]> positions = new IdentityHashMap<>();

  // the values of target nodes of kind k seen from node a, made when first needed
  private final IntDomain[][] allowed;

  // source nodes whose variable was reported ground and not handled yet
  private final int[] pending;
  private final boolean[] isPending;
  private int pendingSize;

  // scratch: the kind of each source node seen from the node being handled
  private final int[] row;
  private final int[] worklist;

  // the source nodes whose forward check emptied a domain
  private int failSource = -1;
  private int failNode = -1;

  /**
   * It constructs the constraint.
   *
   * @param source the source graph, whose node i is {@code match[i]}.
   * @param target the target graph, whose node a is the value {@code base + a}.
   * @param match the image of each source node.
   * @param base the value of the first target node.
   */
  InducedSubgraphMatch(MatchGraph source, MatchGraph target, IntVar[] match, int base) {
    checkInputForNullness("match", match);
    if (match.length != source.n) {
      throw new IllegalArgumentException(
          "InducedSubgraphMatch needs one variable for each of the " + source.n + " source nodes");
    }
    this.numberId = idNumber.incrementAndGet();
    this.queueIndex = 1;
    this.source = source;
    this.target = target;
    this.match = Arrays.copyOf(match, match.length);
    this.base = base;
    for (int i = 0; i < match.length; i++) {
      int[] p = positions.get(match[i]);
      int[] q = p == null ? new int[1] : Arrays.copyOf(p, p.length + 1);
      q[q.length - 1] = i;
      positions.put(match[i], q);
    }
    allowed = new IntDomain[target.n][];
    pending = new int[source.n];
    isPending = new boolean[source.n];
    row = new int[source.n];
    worklist = new int[source.n];
    setScope(this.match);
  }

  @Override
  public void queueVariable(int level, Var v) {
    int[] p = positions.get(v);
    if (p != null && ((IntVar) v).singleton()) {
      for (int i : p) {
        push(i);
      }
    }
  }

  private void push(int i) {
    if (!isPending[i]) {
      isPending[i] = true;
      pending[pendingSize++] = i;
    }
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.GROUND;
  }

  @Override
  public void consistency(Store store) {
    failSource = -1;
    failNode = -1;
    // a failure leaves the rest pending, which is only extra work: a node no longer ground is
    // skipped
    while (pendingSize > 0) {
      int i = pending[--pendingSize];
      isPending[i] = false;
      if (match[i].singleton()) {
        forwardCheck(store, i);
      }
    }
  }

  // the forward check of a ground source node and of the nodes it makes ground
  private void forwardCheck(Store store, int first) {
    int top = 0;
    worklist[top++] = first;
    while (top > 0) {
      int i = worklist[--top];
      int a = match[i].value() - base;
      if (a < 0 || a >= target.n) {
        failSource = -1;
        throw Store.failException;
      }
      int[] nb = source.neighbours[i];
      byte[] kd = source.kinds[i];
      for (int t = 0; t < nb.length; t++) {
        row[nb[t]] = kd[t];
      }
      try {
        top = checkRow(store, i, a, top);
      } finally {
        // a failure must not leave the row of i behind for the next call
        for (int v : nb) {
          row[v] = 0;
        }
      }
    }
    failSource = -1;
    failNode = -1;
  }

  // the forward check of every other source node against source node i mapped to target node a;
  // returns the new top of the worklist
  private int checkRow(Store store, int i, int a, int top) {
    for (int j = 0; j < source.n; j++) {
      if (j == i) {
        continue;
      }
      IntVar x = match[j];
      boolean wasGround = x.singleton();
      failSource = i;
      failNode = j;
      if (row[j] == 0) {
        removeNeighbours(store, x, a);
      } else {
        x.domain.in(store.level, x, allowed(a, row[j]));
      }
      if (!wasGround && x.singleton()) {
        worklist[top++] = j;
      }
    }
    return top;
  }

  // the image of a node not adjacent to the node mapped to a is neither a nor a neighbour of a
  private void removeNeighbours(Store store, IntVar x, int a) {
    if (x.domain.contains(base + a)) {
      x.domain.inComplement(store.level, x, base + a);
    }
    for (int b : target.neighbours[a]) {
      if (x.domain.contains(base + b)) {
        x.domain.inComplement(store.level, x, base + b);
      }
    }
  }

  // the values of the target nodes of kind k seen from a
  private IntDomain allowed(int a, int k) {
    IntDomain[] byKind = allowed[a];
    if (byKind == null) {
      byKind = new IntDomain[4];
      allowed[a] = byKind;
    }
    IntDomain d = byKind[k];
    if (d == null) {
      IntervalDomain values = new IntervalDomain();
      int[] nb = target.neighbours[a];
      byte[] kd = target.kinds[a];
      for (int t = 0; t < nb.length; t++) {
        if (kd[t] == k) {
          values.unionAdapt(base + nb[t]);
        }
      }
      d = values;
      byKind[k] = d;
    }
    return d;
  }

  // whether value v of an image is allowed once source node i maps to target node a, for a
  // source node j of kind k seen from i
  private boolean allows(int a, int k, int v) {
    long b = (long) v - base;
    if (b < 0 || b >= target.n || b == a) {
      return false;
    }
    return target.kind(a, (int) b) == k;
  }

  @Override
  public boolean satisfied() {
    for (IntVar x : match) {
      if (!x.singleton()) {
        return false;
      }
    }
    for (int i = 0; i < source.n; i++) {
      for (int j = 0; j < source.n; j++) {
        if (i != j && !allows(match[i].value() - base, source.kind(i, j), match[j].value())) {
          return false;
        }
      }
    }
    return true;
  }

  // --- explanations for lazy clause generation

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    IntVar x = trail.variable(entry);
    int[] p = positions.get(x);
    if (p == null) {
      return false;
    }
    long lo = trail.removedMin(entry);
    long hi = trail.removedMax(entry);
    int mark = out.size();
    for (int j : p) {
      for (int i = 0; i < source.n; i++) {
        IntVar y = match[i];
        if (i == j || y == x) {
          continue;
        }
        int v = trail.minBefore(y, entry);
        if (v != trail.maxBefore(y, entry) || (long) v - base < 0 || (long) v - base >= target.n) {
          continue;
        }
        int a = v - base;
        int k = source.kind(i, j);
        if (allowedOutBefore(trail, x, entry, a, k, lo, hi, out)) {
          trail.addLowerBound(y, entry, out);
          trail.addUpperBound(y, entry, out);
          return true;
        }
        out.truncate(mark);
      }
    }
    return false;
  }

  // whether every value in lo..hi that the rule allows was out of x before the position; adds the
  // entries that removed them
  private boolean allowedOutBefore(
      AtomicTrail trail, IntVar x, int position, int a, int k, long lo, long hi, EntryList out) {
    if (k != 0) {
      int[] nb = target.neighbours[a];
      byte[] kd = target.kinds[a];
      for (int t = 0; t < nb.length; t++) {
        int v = base + nb[t];
        if (kd[t] == k && v >= lo && v <= hi && !trail.excludedBefore(x, v, position, out)) {
          return false;
        }
      }
      return true;
    }
    long from = Math.max(lo, base);
    long to = Math.min(hi, (long) base + target.n - 1);
    if (to - from > EXPLAINED_RANGE) {
      return false;
    }
    for (long v = from; v <= to; v++) {
      if (allows(a, 0, (int) v) && !trail.excludedBefore(x, (int) v, position, out)) {
        return false;
      }
    }
    return true;
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    int i = failSource;
    int j = failNode;
    failSource = -1;
    failNode = -1;
    if (i < 0 || j < 0) {
      return false;
    }
    int now = trail.size();
    IntVar y = match[i];
    IntVar x = match[j];
    int v = trail.minBefore(y, now);
    if (x == y || v != trail.maxBefore(y, now)) {
      return false;
    }
    trail.addLowerBound(y, now, out);
    trail.addUpperBound(y, now, out);
    trail.atomsBefore(x, now, out);
    return true;
  }

  @Override
  public InducedSubgraphMatch copy(VarMap map) {
    return new InducedSubgraphMatch(source, target, map.get(match), base);
  }

  @Override
  public String toString() {
    return id() + " : InducedSubgraphMatch(" + Arrays.asList(match) + ", base " + base + ")";
  }
}
