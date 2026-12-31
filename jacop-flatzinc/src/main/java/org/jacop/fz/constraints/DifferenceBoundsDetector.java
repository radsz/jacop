/*
 * DifferenceBoundsDetector.java
 * <p>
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

package org.jacop.fz.constraints;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import org.jacop.core.FailException;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.fz.ASTConstElem;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.ModelTimeOut;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;

/**
 * It tightens the bounds of the variables of the difference constraints x - y &lt;= c of a model
 * (int_lin_le and int_lin_eq on [k, -k], int_le, int_lt, int_eq and the equalities of declarations,
 * int_plus with a constant) to their shortest-path bounds, before any constraint is posted, and
 * finds a negative cycle among them. Bounds propagation reaches the same bounds, but on a cycle of
 * negative weight it only moves them by the weight of the cycle each time round, so with wide
 * domains it may run for hours before the model fails (2009 prop_stress: a cycle of weight -1
 * through 80,000 constraints over 0..160000). Bellman-Ford with a queue (SPFA) finds the cycle
 * after at most as many rounds as there are variables, and in the other models it computes the
 * bounds propagation would compute anyway.
 *
 * <p>Some constraints over three variables imply difference constraints whose constant is a bound
 * of the third variable at set-up: x - y &lt;= c - min(s * z) for a row s x - s y + t z &lt;= c of
 * unit coefficients and int_plus over variables, m - x &gt;= 0 for int_max and int_min, y - x &gt;=
 * 0 for int_abs, and z - x &gt;= 0 for int_times over x &gt;= 0 and y &gt;= 1. Bounds propagation
 * creeps round their cycles too, while the third variable keeps its bounds: {@code z = x + y, z <
 * x} over 0..4 * 10^8 with y &gt;= 0 took 22 s to fail.
 *
 * <p>The globals jacop_maximum and jacop_minimum give m - x &gt;= 0 for every x of their list as
 * well, and jacop_lex_less_int and jacop_lex_lesseq_int give x[0] &lt;= y[0]: {@code m = max([y,
 * z]), m < y} over &plusmn;5 * 10^8 crept round a cycle of weight -1 a value at a time.
 *
 * <p>The work is bounded; the bounds found when the budget runs out are still sound, so they are
 * kept. Setting the system property {@code org.jacop.fz.differenceBounds} to false turns it off.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class DifferenceBoundsDetector implements ParserTreeConstants {

  /** The most edge relaxations of each of the two passes (property jacop.fz.differenceBudget). */
  static final long BUDGET = Long.getLong("jacop.fz.differenceBudget", 200_000_000L);

  private final Support support;

  private final Map<IntVar, Integer> index = new IdentityHashMap<>();
  private final List<IntVar> vars = new ArrayList<>();

  // edge k: x[from[k]] - x[to[k]] <= weight[k]
  private int[] from = new int[16];
  private int[] to = new int[16];
  private long[] weight = new long[16];
  private int edges;

  /**
   * It creates a detector reading variables through the given support.
   *
   * @param support the support of the FlatZinc front end.
   */
  public DifferenceBoundsDetector(Support support) {
    this.support = support;
  }

  /**
   * It tells if the detection is on.
   *
   * @return false if the system property org.jacop.fz.differenceBounds is false.
   */
  public static boolean enabled() {
    return !"false".equalsIgnoreCase(System.getProperty("org.jacop.fz.differenceBounds"));
  }

  /**
   * It reads the difference constraints of the model and tightens the bounds of their variables.
   *
   * <p>When it tightens a bound, it leaves the store at a fixpoint: the bounds set here wake the
   * constraints posted before (the tables of LinearIndexElementDetector), and a detector after it
   * that reads bounds twice (ZeroSumDetector) would otherwise read them before and after that
   * propagation.
   *
   * @param astTree the root of the parsed model.
   * @throws FailException when the difference constraints have no solution in the domains, or the
   *     constraints posted so far fail with the bounds.
   */
  public void detect(SimpleNode astTree) {
    support.forEachConstraint(astTree, this::collect);
    collectDeclaredEqualities();
    if (edges == 0) {
      return;
    }
    int n = vars.size();
    long[] upper = new long[n];
    long[] lower = new long[n];
    for (int i = 0; i < n; i++) {
      upper[i] = vars.get(i).max();
      lower[i] = vars.get(i).min();
    }
    // upper bounds: x[u] <= x[v] + c; lower bounds: x[v] >= x[u] - c, the same edges reversed
    boolean upperChanged = shortestPaths(upper, from, to, 1);
    boolean lowerChanged = shortestPaths(lower, to, from, -1);
    if (!upperChanged && !lowerChanged) {
      return;
    }
    Store store = support.store;
    for (int i = 0; i < n; i++) {
      IntVar x = vars.get(i);
      if (lower[i] > upper[i]) {
        throw Store.failException;
      }
      if (lower[i] > x.min() || upper[i] < x.max()) {
        x.domain.in(store.level, x, (int) lower[i], (int) upper[i]);
      }
    }
    propagate(store);
  }

  // the constraints the bounds set above woke run to a fixpoint
  private void propagate(Store store) {
    try {
      support.propagateUntilTimeOut(
          () -> {
            if (!store.consistency()) {
              throw Store.failException;
            }
          });
    } catch (FailException e) {
      if (store.isInterrupted()) {
        // a stopped thread of a portfolio fails at once: no proof of unsatisfiability
        throw new ModelTimeOut();
      }
      throw e;
    }
  }

  /**
   * Relaxes d[head[k]] by sign * (sign * d[tail[k]] + weight[k]) in SPFA order. With sign 1 it
   * lowers upper bounds; with sign -1, on the reversed edges, it raises lower bounds.
   *
   * @return whether a bound changed
   * @throws FailException on a cycle of negative weight
   */
  private boolean shortestPaths(long[] d, int[] head, int[] tail, int sign) {
    return new ShortestPaths(d, head, tail, sign).run();
  }

  /** The state of one pass of {@link #shortestPaths}. */
  private final class ShortestPaths {
    private final long[] d;
    private final int[] head;
    private final int sign;
    private final int n;
    // the edges leaving node v are out[start[v]] .. out[start[v + 1] - 1]
    private final int[] start;
    private final int[] out;
    // number of edges of the path that gave d[i]: more than n means a cycle of negative weight
    private final int[] length;
    // the node whose bound gave d[i], or -1: a cycle of these has negative weight (Tarjan), and it
    // shows up long before a path gets n edges
    private final int[] parent;
    private final boolean[] queued;
    private final ArrayDeque<Integer> queue = new ArrayDeque<>();
    private boolean changed;

    ShortestPaths(long[] d, int[] head, int[] tail, int sign) {
      this.d = d;
      this.head = head;
      this.sign = sign;
      this.n = d.length;
      start = new int[n + 1];
      for (int k = 0; k < edges; k++) {
        start[tail[k] + 1]++;
      }
      for (int i = 0; i < n; i++) {
        start[i + 1] += start[i];
      }
      out = new int[edges];
      int[] fill = start.clone();
      for (int k = 0; k < edges; k++) {
        out[fill[tail[k]]++] = k;
      }
      length = new int[n];
      parent = new int[n];
      Arrays.fill(parent, -1);
      queued = new boolean[n];
    }

    boolean run() {
      for (int v : initialOrder()) {
        queue.add(v);
        queued[v] = true;
      }
      long work = 0;
      int polls = 0;
      while (!queue.isEmpty()) {
        int v = queue.poll();
        queued[v] = false;
        relaxEdgesOf(v);
        work += start[v + 1] - start[v];
        if (++polls % n == 0 && hasCycle(parent)) {
          throw Store.failException;
        }
        if (work > BUDGET || (polls & 0xFFFF) == 0 && support.options.timeOutPassed()) {
          // every bound found so far follows from the constraints
          return changed;
        }
      }
      return changed;
    }

    private void relaxEdgesOf(int v) {
      for (int e = start[v]; e < start[v + 1]; e++) {
        int k = out[e];
        int u = head[k];
        // sign 1: d[u] <= d[v] + w; sign -1: d[u] >= d[v] - w
        long bound = d[v] + sign * weight[k];
        if (sign * bound < sign * d[u]) {
          d[u] = bound;
          changed = true;
          length[u] = length[v] + 1;
          parent[u] = v;
          if (length[u] > n) {
            throw Store.failException;
          }
          if (!queued[u]) {
            queued[u] = true;
            queue.add(u);
          }
        }
      }
    }

    /**
     * The nodes in a topological order of the edges (Kahn), then the nodes on or after a cycle in
     * their index order. Taken in this order, a node is first relaxed after every node before it on
     * an acyclic path, so a chain of n edges takes n relaxations instead of n^2 / 2 (100,000 int_lt
     * in a row hit the budget, and the propagation of the rest was quadratic too).
     */
    private int[] initialOrder() {
      int[] inDegree = new int[n];
      for (int e = 0; e < out.length; e++) {
        inDegree[head[out[e]]]++;
      }
      int[] order = new int[n];
      int size = 0;
      for (int i = 0; i < n; i++) {
        if (inDegree[i] == 0) {
          order[size++] = i;
        }
      }
      for (int next = 0; next < size; next++) {
        int v = order[next];
        for (int e = start[v]; e < start[v + 1]; e++) {
          int u = head[out[e]];
          if (--inDegree[u] == 0) {
            order[size++] = u;
          }
        }
      }
      for (int i = 0; i < n && size < n; i++) {
        if (inDegree[i] > 0) {
          order[size++] = i;
        }
      }
      return order;
    }
  }

  // whether the parent pointers make a cycle, in O(n)
  static boolean hasCycle(int[] parent) {
    int n = parent.length;
    // 0: not seen, 1: on the current walk, 2: done
    byte[] state = new byte[n];
    for (int i = 0; i < n; i++) {
      int v = i;
      while (v >= 0 && state[v] == 0) {
        state[v] = 1;
        v = parent[v];
      }
      if (v >= 0 && state[v] == 1) {
        return true;
      }
      for (v = i; v >= 0 && state[v] == 1; v = parent[v]) {
        state[v] = 2;
      }
    }
    return false;
  }

  private void collect(ASTConstElem node) {
    switch (node.getName()) {
      case "int_lin_le" -> linear(node, false);
      case "int_lin_eq" -> linear(node, true);
      case "int_eq" -> equality(variable(node, 0), variable(node, 1));
      case "int_le" -> edge(variable(node, 0), variable(node, 1), 0);
      case "int_lt" -> edge(variable(node, 0), variable(node, 1), -1);
      case "int_plus" -> plus(variable(node, 0), variable(node, 1), variable(node, 2));
      case "int_max" -> {
        // m >= x and m >= y
        edge(variable(node, 0), variable(node, 2), 0);
        edge(variable(node, 1), variable(node, 2), 0);
      }
      case "int_min" -> {
        // m <= x and m <= y
        edge(variable(node, 2), variable(node, 0), 0);
        edge(variable(node, 2), variable(node, 1), 0);
      }
      case "jacop_maximum" -> extremum(node, true);
      case "jacop_minimum" -> extremum(node, false);
      case "jacop_lex_less_int", "jacop_lex_lesseq_int" -> lexFirst(node);
      // |x| >= x
      case "int_abs" -> edge(variable(node, 0), variable(node, 1), 0);
      case "int_times" -> {
        times(variable(node, 0), variable(node, 1), variable(node, 2));
        times(variable(node, 1), variable(node, 0), variable(node, 2));
      }
      default -> {
        // not a difference constraint
      }
    }
  }

  // x = y of a declaration var ..: x = y, whose equality is no constraint item of the model
  private void collectDeclaredEqualities() {
    for (IntVar[] pair : support.dictionary.declaredEqualities()) {
      equality(pair[0], pair[1]);
    }
  }

  // x = y: x - y <= 0 and y - x <= 0
  private void equality(IntVar x, IntVar y) {
    edge(x, y, 0);
    edge(y, x, 0);
  }

  // m >= x for every x of the list of a maximum, m <= x for a minimum, as for int_max and int_min
  private void extremum(ASTConstElem node, boolean maximum) {
    IntVar m = variable(node, 0);
    for (IntVar x : support.getVarArray((SimpleNode) node.jjtGetChild(1))) {
      if (maximum) {
        edge(x, m, 0);
      } else {
        edge(m, x, 0);
      }
    }
  }

  // x[0] <= y[0] for x lexicographically below y, when neither is empty
  private void lexFirst(ASTConstElem node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    if (x.length > 0 && y.length > 0) {
      edge(x[0], y[0], 0);
    }
  }

  // k * x[0] - k * x[1] <= c (or = c), or a row of three unit coefficients
  private void linear(ASTConstElem node, boolean equation) {
    int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    if (a == null || a.length < 2 || a.length > 3) {
      return;
    }
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    if (x.length != a.length) {
      return;
    }
    long c = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    if (a.length == 3) {
      unitRow(a, x, c, equation);
      return;
    }
    if (a[0] != -a[1] || a[0] == 0 || a[0] == Integer.MIN_VALUE) {
      return;
    }
    long k = Math.abs(a[0]);
    IntVar plus = a[0] > 0 ? x[0] : x[1];
    IntVar minus = a[0] > 0 ? x[1] : x[0];
    // plus - minus <= floor(c / k)
    edge(plus, minus, Math.floorDiv(c, k));
    if (equation && c % k == 0) {
      edge(minus, plus, -c / k);
    }
  }

  // a[0] x[0] + a[1] x[1] + a[2] x[2] <= c (or = c) with unit coefficients
  private void unitRow(int[] a, IntVar[] x, long c, boolean equation) {
    for (int k : a) {
      if (k != 1 && k != -1) {
        return;
      }
    }
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 3; j++) {
        if (a[i] == 1 && a[j] == -1) {
          opposite(x[i], x[j], x[3 - i - j], a[3 - i - j], c, equation);
        }
      }
    }
  }

  // u - v + s z <= c (or = c): u - v <= c - min(s z), and v - u <= max(s z) - c for an equation
  private void opposite(IntVar u, IntVar v, IntVar z, int s, long c, boolean equation) {
    long min = s == 1 ? z.min() : -(long) z.max();
    long max = s == 1 ? z.max() : -(long) z.min();
    edge(u, v, c - min);
    if (equation) {
      edge(v, u, max - c);
    }
  }

  // x + y = z: x - z = -y and y - z = -x, between minus the bounds of the other one
  private void plus(IntVar x, IntVar y, IntVar z) {
    edge(x, z, -(long) y.min());
    edge(z, x, y.max());
    edge(y, z, -(long) x.min());
    edge(z, y, x.max());
  }

  // x * y = z with y >= 1: z - x = x (y - 1) has the sign of x
  private void times(IntVar x, IntVar y, IntVar z) {
    if (y.min() < 1) {
      return;
    }
    if (x.min() >= 0) {
      edge(x, z, 0);
    } else if (x.max() <= 0) {
      edge(z, x, 0);
    }
  }

  private IntVar variable(ASTConstElem node, int i) {
    return support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(i));
  }

  // x - y <= c
  private void edge(IntVar x, IntVar y, long c) {
    if (x == y) {
      if (c < 0) {
        throw Store.failException;
      }
      return;
    }
    if (edges == from.length) {
      from = Arrays.copyOf(from, 2 * edges);
      to = Arrays.copyOf(to, 2 * edges);
      weight = Arrays.copyOf(weight, 2 * edges);
    }
    from[edges] = node(x);
    to[edges] = node(y);
    weight[edges] = c;
    edges++;
  }

  private int node(IntVar x) {
    return index.computeIfAbsent(
        x,
        v -> {
          vars.add(v);
          return vars.size() - 1;
        });
  }
}
