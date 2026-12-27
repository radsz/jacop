/*
 * CostNetworkBound.java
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

package org.jacop.constraints.cfn;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.Copyable;
import org.jacop.api.Stateful;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.core.AffineView;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;
import org.jacop.search.free.FreeSearch;

/**
 * A lower bound of the objective from a cost function network that the objective is at least: the
 * unary and binary cost functions a model's objective sums, as in weighted constraint satisfaction
 * (radio link frequency assignment, satellite photograph selection, protein design), with the hard
 * binary constraints between their variables.
 *
 * <p>At the first propagation the network is reparametrised over the root domains ({@link
 * CostNetwork#solve}): the result is a constant c<sub>0</sub>, unary costs u<sub>i</sub> and binary
 * costs f<sub>ij</sub> &ge; 0 with the same cost as the network for every assignment. During search
 * each variable x<sub>j</sub> contributes the least, over its domain, of u<sub>j</sub> plus the
 * binary costs towards its fixed neighbours (an edge between two fixed variables counts once), and
 * the objective is kept at least c<sub>0</sub> plus the contributions: node consistency of the
 * reparametrised network with forward checking of its binary costs (M. C. Cooper, S. de Givry, M.
 * Sanchez, T. Schiex, M. Zytnicki and T. Werner, Soft arc consistency revisited, Artificial
 * Intelligence 174 (2010) 449-478; T. Schiex, Arc consistency for soft constraints, CP 2000). A
 * value whose cost lifts the bound past the objective's other bound is removed. Virtual arc
 * consistency maintained during search, as toulbar2 does, is the subject of H. Montalbano, S. de
 * Givry and G. Katsirelos (arXiv 2509.17706, 2025). The costs are scaled integers, so the bound is
 * exact.
 *
 * <p>The reason of a bound is the objective's other bound, for a removal, and for each variable
 * whose contribution it needs the removals of its values that cost less, with the values of the
 * fixed neighbours when their binary costs are needed, lifted: a variable whose contribution the
 * slack covers is left out. The cheaper values outside a variable's bounds are cited by the weakest
 * bound atom that excludes them all (for a fixed variable, the nearest cheaper value on each side
 * decides), and a neighbour is cited once, so a reason holds each atom about once.
 *
 * <p>Propagation is incremental: only the contributions of the variables the store reports as
 * changed (or whose changes backtracking undoes) and of the neighbours of variables that got fixed
 * or freed are computed again.
 *
 * <p>The sweeps of the reparametrisation stop after {@code org.jacop.cfn.rootMs} milliseconds
 * (2,000) or {@code org.jacop.cfn.sweeps} sweeps (1,000), or when they stop raising the bound;
 * under the virtual clock the milliseconds count {@code jacop.virtualClock.cfnWorkPerMs} (125,000)
 * costs of the binary functions that the sweeps update. {@code org.jacop.cfn.dump=file} writes the
 * network before the sweeps in the wcsp format of toulbar2.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class CostNetworkBound extends Constraint
    implements Explainable, Copyable<CostNetworkBound>, Stateful {

  static final long ROOT_MS = Long.getLong("org.jacop.cfn.rootMs", 2000L);

  static final boolean PRUNE =
      Boolean.parseBoolean(System.getProperty("org.jacop.cfn.prune", "true"));

  static final int SWEEPS = Integer.getInteger("org.jacop.cfn.sweeps", 1000);

  /**
   * The costs of the binary functions that the sweeps update that count as one millisecond under
   * the virtual clock ({@link FreeSearch#VIRTUAL_CLOCK}, system property {@code
   * jacop.virtualClock.cfnWorkPerMs}).
   */
  static final long VIRTUAL_WORK_PER_MS =
      Math.max(1, Long.getLong("jacop.virtualClock.cfnWorkPerMs", 125_000L));

  static final AtomicInteger idNumber = new AtomicInteger(0);

  private static final long HARD = CostNetwork.HARD;

  private final IntVar objective;

  private final boolean maximize;

  private final IntVar[] x;

  private final int[][] values;

  // the network, until it is reparametrised
  private CostNetwork network;

  /** The reparametrised network, shared by copies. */
  private static final class Reparam {
    long scale;
    long c0;
    long[][] u;
    // value indexes of each variable by increasing unary cost
    int[][] order;
    // the binary functions left: ends and residual costs, and the functions of each variable
    int[] ei;
    int[] ej;
    long[][] ef;
    int[][] adj;
    // the variables with costs: not all unary costs equal, or a binary function
    int[] relevant;
    // values removed before the reparametrisation, which it assumes absent: variable, value
    int[][] assumed;
  }

  private Reparam r;

  /** The bound of the reparametrised network over the root domains, or Long.MIN_VALUE. */
  public long rootBound = Long.MIN_VALUE;

  /** The bound before the sweeps (after the functional merge), or Long.MIN_VALUE. */
  public long startBound = Long.MIN_VALUE;

  /** The sweeps made at the root. */
  public int sweeps;

  /** The variables merged into others at the root. */
  public int merged;

  /** The time of the reparametrisation, in seconds. */
  public double seconds;

  /** The values removed by the bound. */
  public long prunings;

  private final EntryList scratch = new EntryList();

  /**
   * Creates the bound.
   *
   * @param objective the objective
   * @param maximize whether the objective is maximised; the network is then a lower bound of minus
   *     the objective
   * @param x the variables of the network, distinct and without the objective
   * @param network the network over the values of x, a lower bound of the objective (or of minus
   *     the objective when maximised) for every solution
   */
  public CostNetworkBound(IntVar objective, boolean maximize, IntVar[] x, CostNetwork network) {
    if (x.length != network.size()) {
      throw new IllegalArgumentException("a network of another size");
    }
    Set<IntVar> distinct = Collections.newSetFromMap(new IdentityHashMap<>());
    distinct.add(objective);
    for (IntVar v : x) {
      if (!distinct.add(v)) {
        throw new IllegalArgumentException(
            "variable " + v.id() + " repeated in x or the objective in x");
      }
    }
    this.numberId = idNumber.incrementAndGet();
    this.objective = objective;
    this.maximize = maximize;
    this.x = x.clone();
    this.values = network.values;
    this.network = network;
    this.queueIndex = 3;
    IntVar[] scope = Arrays.copyOf(this.x, this.x.length + 1);
    scope[this.x.length] = objective;
    setScope(scope);
  }

  // a copy that shares the reparametrisation
  private CostNetworkBound(CostNetworkBound o, IntVar objective, IntVar[] x) {
    this.numberId = idNumber.incrementAndGet();
    this.objective = objective;
    this.maximize = o.maximize;
    this.x = x;
    this.values = o.values;
    this.r = o.r;
    this.rootBound = o.rootBound;
    this.startBound = o.startBound;
    this.sweeps = o.sweeps;
    this.merged = o.merged;
    this.queueIndex = 3;
    IntVar[] scope = Arrays.copyOf(this.x, this.x.length + 1);
    scope[this.x.length] = objective;
    setScope(scope);
  }

  /**
   * Tells whether the objective is maximised.
   *
   * @return true when the network bounds minus the objective
   */
  public boolean maximize() {
    return maximize;
  }

  /**
   * Returns the objective.
   *
   * @return the objective the network bounds
   */
  public IntVar objective() {
    return objective;
  }

  /**
   * Reparametrises the network over the current domains, as the first propagation does, so that
   * {@link #rootBound} can be read before the constraint is imposed.
   *
   * @param store the store of the variables
   */
  public void prepare(Store store) {
    if (r == null) {
      reparametrise();
    }
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.ANY;
  }

  /**
   * Returns the bound the network gives over the current domains, in units of the objective.
   *
   * @return the lower bound of the objective (of minus the objective when maximised), or
   *     Long.MIN_VALUE before the first propagation
   */
  public long currentBound() {
    if (r == null) {
      return Long.MIN_VALUE;
    }
    long s = r.c0;
    for (int j : r.relevant) {
      s = CostNetwork.add(s, contribution(now, j, null));
    }
    return s == HARD ? Long.MAX_VALUE : Math.ceilDiv(s, r.scale);
  }

  // whether v is in the root domain of t (level 0), which the first propagation may be above: a
  // value that only decisions removed is back after a backtrack, so the reparametrisation must not
  // take it as absent. A view reads the root domain of its base
  private boolean inRoot(IntVar t, long v) {
    if (t instanceof AffineView view) {
      long u = v - view.offset();
      return u % view.factor() == 0 && inRoot(view.base(), u / view.factor());
    }
    return v >= Integer.MIN_VALUE && v <= Integer.MAX_VALUE && rootDomain(t).contains((int) v);
  }

  // the variable whose root domain inRoot read last, and that domain: the reparametrisation asks
  // for the values of one variable after another, and a domain changed in place rebuilds its root
  // domain from the domain trail at every call
  private IntVar lastRootVariable;
  private IntDomain lastRootDomain;

  private IntDomain rootDomain(IntVar t) {
    if (t != lastRootVariable) {
      lastRootVariable = t;
      lastRootDomain = t.domain.domainAtLevel(0);
    }
    return lastRootDomain;
  }

  private synchronized void reparametrise() {
    if (r != null) {
      return;
    }
    long start = System.nanoTime();
    CostNetwork net = network;
    List<int[]> removed = new ArrayList<>();
    for (int i = 0; i < x.length; i++) {
      for (int a = 0; a < values[i].length; a++) {
        if (!inRoot(x[i], values[i][a])) {
          net.unary[i][a] = HARD;
          removed.add(new int[] {i, values[i][a]});
        }
      }
    }
    String dump = System.getProperty("org.jacop.cfn.dump");
    if (dump != null) {
      try (java.io.PrintWriter w =
          new java.io.PrintWriter(dump, java.nio.charset.StandardCharsets.UTF_8)) {
        net.writeWcsp(w);
      } catch (java.io.IOException e) {
        throw new java.io.UncheckedIOException(e);
      }
    }
    Reparam p = new Reparam();
    CostNetwork.Solution s;
    try {
      // under the virtual clock the time of the sweeps counts their work, so that they make the
      // same sweeps whatever the load of the machine
      s =
          FreeSearch.VIRTUAL_CLOCK
              ? net.solve(Long.MAX_VALUE, SWEEPS, ROOT_MS * VIRTUAL_WORK_PER_MS)
              : net.solve(start + ROOT_MS * 1_000_000L, SWEEPS);
    } catch (ArithmeticException e) {
      // costs too large to scale: no bound
      s = null;
    }
    network = null;
    if (s == null) {
      p.scale = 1;
      p.c0 = Long.MIN_VALUE / 4;
      p.u = new long[x.length][];
      for (int i = 0; i < x.length; i++) {
        p.u[i] = new long[values[i].length];
      }
      p.ei = new int[0];
      p.ej = new int[0];
      p.ef = new long[0][];
    } else {
      p.scale = s.scale;
      p.c0 = s.constant;
      p.u = s.unary;
      p.ei = s.edgeFirst;
      p.ej = s.edgeSecond;
      p.ef = s.edgeCost;
      sweeps = s.sweeps;
      merged = s.mergedCount();
      startBound = s.trace[0] == HARD ? Long.MAX_VALUE : Math.ceilDiv(s.trace[0], p.scale);
    }
    p.assumed = removed.toArray(new int[0][]);
    int[] degree = new int[x.length];
    for (int e = 0; e < p.ei.length; e++) {
      degree[p.ei[e]]++;
      degree[p.ej[e]]++;
    }
    p.adj = new int[x.length][];
    for (int i = 0; i < x.length; i++) {
      p.adj[i] = new int[degree[i]];
      degree[i] = 0;
    }
    for (int e = 0; e < p.ei.length; e++) {
      p.adj[p.ei[e]][degree[p.ei[e]]++] = e;
      p.adj[p.ej[e]][degree[p.ej[e]]++] = e;
    }
    p.order = new int[x.length][];
    List<Integer> rel = new ArrayList<>();
    for (int i = 0; i < x.length; i++) {
      long[] ui = p.u[i];
      Integer[] o = new Integer[ui.length];
      for (int a = 0; a < o.length; a++) {
        o[a] = a;
      }
      Arrays.sort(o, (a, b) -> Long.compare(ui[a], ui[b]));
      p.order[i] = new int[o.length];
      for (int a = 0; a < o.length; a++) {
        p.order[i][a] = o[a];
      }
      boolean constant = o.length > 0 && ui[o[0]] == ui[o[o.length - 1]] && ui[o[0]] != HARD;
      if (constant) {
        // the same cost for every value: part of c0
        p.c0 = CostNetwork.add(p.c0, ui[o[0]]);
        Arrays.fill(ui, 0);
      }
      if (!constant || p.adj[i].length > 0) {
        rel.add(i);
      }
    }
    p.relevant = rel.stream().mapToInt(Integer::intValue).toArray();
    r = p;
    seconds = (System.nanoTime() - start) / 1e9;
    rootBound = currentBound();
  }

  // ---- the domains the bound is computed over: the store's now, or the trail's before a position

  private interface View {
    boolean fixed(int i);

    int value(int i);

    boolean allowed(int i, int v);
  }

  private final View now =
      new View() {
        @Override
        public boolean fixed(int i) {
          return x[i].singleton();
        }

        @Override
        public int value(int i) {
          return x[i].value();
        }

        @Override
        public boolean allowed(int i, int v) {
          return x[i].domain.contains(v);
        }
      };

  private final class Before implements View {
    final AtomicTrail trail;
    final int position;
    // where the atoms of each fixed neighbour were added to the reason (or -1) and what they were
    int[] citedAt;
    int[] citedFirst;
    int[] citedLast;

    // whether the atoms of neighbour n are still in the list where they were added
    boolean cited(int n, EntryList out) {
      if (citedAt == null) {
        return false;
      }
      int p = citedAt[n];
      if (p < 0) {
        return false;
      }
      if (citedFirst[n] < 0) {
        // the root bounds: nothing to cite
        return true;
      }
      return p < out.size()
          && out.get(p) == citedFirst[n]
          && (citedLast[n] == citedFirst[n]
              || p + 1 < out.size() && out.get(p + 1) == citedLast[n]);
    }

    void cite(int n, int p, EntryList out) {
      if (citedAt == null) {
        citedAt = new int[x.length];
        citedFirst = new int[x.length];
        citedLast = new int[x.length];
        Arrays.fill(citedAt, -1);
      }
      citedAt[n] = p;
      int q = out.size();
      citedFirst[n] = q > p ? out.get(p) : -1;
      citedLast[n] = q > p ? out.get(q - 1) : -1;
    }

    Before(AtomicTrail trail, int position) {
      this.trail = trail;
      this.position = position;
    }

    // the bounds of each variable before the position, read once: 0 not read, 1 read
    private byte[] read;
    private int[] lo;
    private int[] hi;

    private void read(int i) {
      if (read == null) {
        read = new byte[x.length];
        lo = new int[x.length];
        hi = new int[x.length];
      }
      if (read[i] == 0) {
        lo[i] = trail.minBefore(x[i], position);
        hi[i] = trail.maxBefore(x[i], position);
        read[i] = 1;
      }
    }

    @Override
    public boolean fixed(int i) {
      read(i);
      return lo[i] == hi[i];
    }

    @Override
    public int value(int i) {
      read(i);
      return lo[i];
    }

    @Override
    public boolean allowed(int i, int v) {
      if (!trail.rootDomain(x[i]).contains(v)) {
        return false;
      }
      int mark = scratch.size();
      boolean out = trail.excludedBefore(x[i], v, position, scratch);
      scratch.truncate(mark);
      return !out;
    }
  }

  // whether edge e counts towards variable j: its other end is fixed, and j is not, or comes after
  private boolean receives(View view, int j, int e) {
    int k = r.ei[e] == j ? r.ej[e] : r.ei[e];
    return view.fixed(k) && (!view.fixed(j) || k < j);
  }

  // the cost of value a of j with the binary costs towards the edges it receives
  private long cost(View view, int j, int a) {
    return costAt(j, a, prepare(view, j));
  }

  // the binary functions j receives in a view, read once for all its values: the cost of value a
  // of j towards the k-th is recvCost[k][recvBase[k] + a * recvStride[k]]
  private long[][] recvCost = new long[0][];
  private int[] recvBase = new int[0];
  private int[] recvStride = new int[0];

  // reads the functions j receives; returns their number, or -1 when a neighbour has a value
  // outside the network (every value of j is then forbidden)
  private int prepare(View view, int j) {
    int[] adj = r.adj[j];
    if (recvCost.length < adj.length) {
      recvCost = new long[adj.length][];
      recvBase = new int[adj.length];
      recvStride = new int[adj.length];
    }
    int n = 0;
    int dj = values[j].length;
    for (int e : adj) {
      if (receives(view, j, e)) {
        boolean first = r.ei[e] == j;
        int k = first ? r.ej[e] : r.ei[e];
        int b = Arrays.binarySearch(values[k], view.value(k));
        if (b < 0) {
          return -1;
        }
        recvCost[n] = r.ef[e];
        if (first) {
          recvBase[n] = b;
          recvStride[n] = values[k].length;
        } else {
          recvBase[n] = b * dj;
          recvStride[n] = 1;
        }
        n++;
      }
    }
    return n;
  }

  // the cost of value a of j with the n functions read by prepare (n = -1: forbidden)
  private long costAt(int j, int a, int n) {
    long c = r.u[j][a];
    if (c == HARD || n < 0) {
      return HARD;
    }
    for (int k = 0; k < n; k++) {
      c = CostNetwork.add(c, recvCost[k][recvBase[k] + a * recvStride[k]]);
      if (c == HARD) {
        return HARD;
      }
    }
    return c;
  }

  // the least cost of j over the allowed values; with unaryOnly[0] set, without binary costs
  private long contribution(View view, int j, boolean[] unaryOnly) {
    boolean plain = unaryOnly != null && unaryOnly[0];
    if (view.fixed(j)) {
      int a = Arrays.binarySearch(values[j], view.value(j));
      if (a < 0) {
        return HARD;
      }
      return plain ? r.u[j][a] : cost(view, j, a);
    }
    boolean edges = false;
    int n = 0;
    if (!plain) {
      n = prepare(view, j);
      edges = n != 0;
    }
    long best = HARD;
    int[] vs = values[j];
    for (int a : r.order[j]) {
      long ua = r.u[j][a];
      if (ua == HARD || ua >= best) {
        break;
      }
      if (view.allowed(j, vs[a])) {
        long c = edges ? costAt(j, a, n) : ua;
        best = Math.min(best, c);
        if (!edges) {
          break;
        }
      }
    }
    return best;
  }

  // the least and the most finite cost of each variable's values, over the domains of the last
  // propagation of its contribution
  private long[] cacheLeast;
  private long[] cacheMost;

  private static final long NOT_FIXED = Long.MIN_VALUE;

  // the least and the most finite cost of the values of j in its domain
  private void evaluate(int j) {
    IntVar xj = x[j];
    long least = HARD;
    long most = Long.MIN_VALUE;
    long[] uj = r.u[j];
    int[] vs = values[j];
    boolean edges = r.adj[j].length > 0;
    int n = edges ? prepare(now, j) : 0;
    for (int a : r.order[j]) {
      if (uj[a] == HARD) {
        break;
      }
      if (xj.domain.contains(vs[a])) {
        long c = edges ? costAt(j, a, n) : uj[a];
        least = Math.min(least, c);
        if (c != HARD) {
          most = Math.max(most, c);
        }
      }
    }
    cacheLeast[j] = least;
    cacheMost[j] = most;
  }

  // ---- incremental propagation: the variables whose contribution may have changed, from the
  // changes the store reports and the changes the backtracking undoes

  private IdentityHashMap<Var, Integer> indexOf;
  private boolean[] isRelevant;
  private boolean[] dirty;
  private int[] dirtyList;
  private int dirtyCount;
  // the value of each variable when its neighbours were last told, or NOT_FIXED
  private long[] fixedSig;
  // the variables changed at each level, to tell them again when the level is removed
  private int[] changedVar = new int[64];
  private int[] changedLevel = new int[64];
  private int changedSize;
  private int[] pushedLevel;
  private boolean evaluatedAll;
  // the level of the evaluation of all contributions: the changes made before the first
  // propagation are not recorded, so removing that level evaluates them all again
  private int evaluatedLevel;

  private void touch(int j) {
    if (!dirty[j]) {
      dirty[j] = true;
      dirtyList[dirtyCount++] = j;
    }
  }

  @Override
  public void queueVariable(int level, Var variable) {
    if (indexOf == null) {
      return;
    }
    Integer at = indexOf.get(variable);
    if (at == null) {
      return;
    }
    int j = at;
    touch(j);
    if (pushedLevel[j] != level) {
      pushedLevel[j] = level;
      if (changedSize == changedVar.length) {
        changedVar = Arrays.copyOf(changedVar, 2 * changedSize);
        changedLevel = Arrays.copyOf(changedLevel, 2 * changedSize);
      }
      changedVar[changedSize] = j;
      changedLevel[changedSize++] = level;
    }
  }

  @Override
  public void removeLevel(int level) {
    if (level <= evaluatedLevel) {
      evaluatedAll = false;
    }
    while (changedSize > 0 && changedLevel[changedSize - 1] >= level) {
      int j = changedVar[--changedSize];
      pushedLevel[j] = -1;
      if (indexOf != null) {
        touch(j);
      }
    }
  }

  @Override
  public boolean isStateful() {
    return true;
  }

  private void initIncremental() {
    indexOf = new IdentityHashMap<>();
    for (int j = 0; j < x.length; j++) {
      indexOf.put(x[j], j);
    }
    cacheLeast = new long[x.length];
    cacheMost = new long[x.length];
    isRelevant = new boolean[x.length];
    for (int j : r.relevant) {
      isRelevant[j] = true;
    }
    dirty = new boolean[x.length];
    dirtyList = new int[x.length];
    fixedSig = new long[x.length];
    pushedLevel = new int[x.length];
    Arrays.fill(pushedLevel, -1);
  }

  // brings the contributions up to date with the current domains
  private void refresh() {
    if (!evaluatedAll) {
      for (int j = 0; j < x.length; j++) {
        fixedSig[j] = x[j].singleton() ? x[j].value() : NOT_FIXED;
      }
      Arrays.fill(dirty, false);
      dirtyCount = 0;
      for (int j : r.relevant) {
        evaluate(j);
      }
      evaluatedAll = true;
      return;
    }
    // a variable fixed or freed changes the costs its neighbours receive
    int told = dirtyCount;
    for (int q = 0; q < told; q++) {
      int j = dirtyList[q];
      long sig = x[j].singleton() ? x[j].value() : NOT_FIXED;
      if (sig != fixedSig[j]) {
        fixedSig[j] = sig;
        for (int e : r.adj[j]) {
          touch(r.ei[e] == j ? r.ej[e] : r.ei[e]);
        }
      }
    }
    for (int q = 0; q < dirtyCount; q++) {
      int j = dirtyList[q];
      dirty[j] = false;
      if (isRelevant[j]) {
        evaluate(j);
      }
    }
    dirtyCount = 0;
  }

  @Override
  public void impose(Store store) {
    // imposed again after a removal: the variables fixed while it was detached were not told
    evaluatedAll = false;
    super.impose(store);
  }

  @Override
  public void consistency(Store store) {
    if (r == null) {
      reparametrise();
    }
    if (indexOf == null) {
      initIncremental();
    }
    if (!evaluatedAll) {
      evaluatedLevel = store.level;
    }
    // fixing a variable with binary costs changes the costs of its neighbours: again until none is
    while (bound(store)) {
      // again
    }
  }

  // one pass of the bound and its removals; true when a variable with binary costs got fixed
  private boolean bound(Store store) {
    int[] rel = r.relevant;
    long s = r.c0;
    refresh();
    for (int j : rel) {
      s = CostNetwork.add(s, cacheLeast[j]);
    }
    if (s == HARD) {
      throw Store.failException;
    }
    long scale = r.scale;
    long lb = Math.ceilDiv(s, scale);
    if (maximize) {
      if (lb > -(long) objective.min()) {
        throw Store.failException;
      }
      // an upper bound above the int range is no bound (the cast would wrap it to a negative one)
      if (-lb < Integer.MAX_VALUE) {
        objective.domain.inMax(store.level, objective, (int) -lb);
      }
    } else {
      if (lb > objective.max()) {
        throw Store.failException;
      }
      if (lb > Integer.MIN_VALUE) {
        objective.domain.inMin(store.level, objective, (int) Math.min(lb, Integer.MAX_VALUE));
      }
    }
    long top = maximize ? -(long) objective.min() : objective.max();
    long slack = top * scale - s;
    boolean again = false;
    for (int j : rel) {
      IntVar xj = x[j];
      if (!PRUNE || xj.singleton() || cacheMost[j] - cacheLeast[j] <= slack) {
        continue;
      }
      // a value costing more than the least by the slack lifts the bound past the objective
      long over = cacheLeast[j] + slack;
      long[] uj = r.u[j];
      int[] o = r.order[j];
      int[] vs = values[j];
      boolean edges = r.adj[j].length > 0;
      int n = edges ? prepare(now, j) : 0;
      for (int p = o.length - 1; p >= 0; p--) {
        int a = o[p];
        if (uj[a] == HARD || !xj.domain.contains(vs[a])) {
          continue;
        }
        long ca = edges ? costAt(j, a, n) : uj[a];
        if (ca != HARD && ca > over) {
          prunings++;
          xj.domain.inComplement(store.level, xj, vs[a]);
        } else if (!edges && uj[a] <= over) {
          // without binary costs the values are sorted by cost: the cheaper ones stay
          break;
        }
      }
      again |= edges && xj.singleton();
    }
    return again;
  }

  // ---- explanations

  // the least unary cost of j over its root domain
  private long leastRoot(AtomicTrail trail, int j) {
    IntDomain root = trail.rootDomain(x[j]);
    for (int a : r.order[j]) {
      if (r.u[j][a] == HARD || root.contains(values[j][a])) {
        return r.u[j][a];
      }
    }
    return HARD;
  }

  // the values of the fixed neighbours whose binary costs j receives
  private void addNeighbours(Before view, int j, EntryList out) {
    for (int e : r.adj[j]) {
      if (receives(view, j, e)) {
        int n = r.ei[e] == j ? r.ej[e] : r.ei[e];
        IntVar k = x[n];
        if (view.cited(n, out)) {
          // a neighbour of several variables is cited once
          continue;
        }
        int p = out.size();
        view.trail.addLowerBound(k, view.position, out);
        view.trail.addUpperBound(k, view.position, out);
        view.cite(n, p, out);
      }
    }
  }

  // the removals of the values of j cheaper than level, by unary cost alone or with edges
  private boolean addCheaper(Before view, int j, long level, boolean edges, EntryList out) {
    IntVar xj = x[j];
    AtomicTrail trail = view.trail;
    IntDomain root = trail.rootDomain(xj);
    int[] vs = values[j];
    // the values below the lower bound are excluded by one bound atom, the weakest that serves, and
    // likewise above the upper bound; only the values between need their own atoms
    int lo = trail.minBefore(xj, view.position);
    int hi = trail.maxBefore(xj, view.position);
    int n = edges ? prepare(view, j) : 0;
    long below = Long.MIN_VALUE;
    long above = Long.MAX_VALUE;
    if (lo == hi) {
      // fixed: only the nearest cheaper values on either side matter
      int at = Arrays.binarySearch(vs, lo);
      int from = at >= 0 ? at : -at - 1;
      for (int a = (at >= 0 ? at : from) - 1; a >= 0; a--) {
        if (r.u[j][a] < level && root.contains(vs[a]) && (!edges || costAt(j, a, n) < level)) {
          below = vs[a];
          break;
        }
      }
      for (int a = at >= 0 ? at + 1 : from; a < vs.length; a++) {
        if (r.u[j][a] < level && root.contains(vs[a]) && (!edges || costAt(j, a, n) < level)) {
          above = vs[a];
          break;
        }
      }
      if (at >= 0 && r.u[j][at] < level && (!edges || costAt(j, at, n) < level)) {
        // the value itself is cheaper than the level: not a reason
        return false;
      }
      return addOutside(view, xj, below, above, out);
    }
    for (int a : r.order[j]) {
      long ua = r.u[j][a];
      if (ua >= level) {
        break;
      }
      int w = vs[a];
      if (!root.contains(w) || (edges && costAt(j, a, n) >= level)) {
        continue;
      }
      if (w < lo) {
        below = Math.max(below, w);
      } else if (w > hi) {
        above = Math.min(above, w);
      } else if (!trail.excludedBefore(xj, w, view.position, out)) {
        return false;
      }
    }
    return addOutside(view, xj, below, above, out);
  }

  // the weakest bound atoms that exclude the values up to below and from above
  private boolean addOutside(Before view, IntVar xj, long below, long above, EntryList out) {
    if (below != Long.MIN_VALUE) {
      view.trail.addBoundReaching(xj, view.position, true, below + 1, out);
    }
    if (above != Long.MAX_VALUE) {
      view.trail.addBoundReaching(xj, view.position, false, above - 1, out);
    }
    return true;
  }

  // the exclusions of the values the reparametrisation assumed absent
  private boolean addAssumed(Before view, EntryList out) {
    for (int[] a : r.assumed) {
      IntVar v = x[a[0]];
      if (view.trail.rootDomain(v).contains(a[1])
          && !view.trail.excludedBefore(v, a[1], view.position, out)) {
        return false;
      }
    }
    return true;
  }

  /**
   * Adds the atoms that make c0 + the contributions of the variables other than skip at least need
   * just before the view's position, lifted.
   */
  private boolean reason(Before view, long need, int skip, EntryList out) {
    int start = out.size();
    int[] rel = r.relevant;
    int n = rel.length;
    long[] full = new long[n];
    long[] plain = new long[n];
    long[] base = new long[n];
    boolean[] unaryOnly = {true};
    long s = r.c0;
    for (int k = 0; k < n; k++) {
      int j = rel[k];
      if (j == skip) {
        continue;
      }
      full[k] = contribution(view, j, null);
      plain[k] = contribution(view, j, unaryOnly);
      base[k] = leastRoot(view.trail, j);
      if (base[k] == HARD) {
        return false;
      }
      if (full[k] == HARD) {
        // no value of j is left with its fixed neighbours: that alone exceeds any need
        out.truncate(start);
        addNeighbours(view, j, out);
        return addCheaper(view, j, HARD, true, out) && addAssumed(view, out);
      }
      s += full[k];
    }
    long slack = s - need;
    if (slack < 0) {
      return false;
    }
    if (!addAssumed(view, out)) {
      return false;
    }
    // the variables that gained least first: they are left out while the slack covers them
    Integer[] by = new Integer[n];
    for (int k = 0; k < n; k++) {
      by[k] = k;
    }
    Arrays.sort(by, (p, q) -> Long.compare(full[p] - base[p], full[q] - base[q]));
    for (int k : by) {
      int j = rel[k];
      if (j == skip) {
        continue;
      }
      long gain = full[k] - base[k];
      if (gain <= slack) {
        slack -= gain;
        continue;
      }
      long level = full[k] - slack;
      slack = 0;
      if (level <= plain[k]) {
        if (!addCheaper(view, j, level, false, out)) {
          return false;
        }
      } else {
        addNeighbours(view, j, out);
        if (!addCheaper(view, j, level, true, out)) {
          return false;
        }
      }
    }
    return true;
  }

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    if (r == null) {
      return false;
    }
    IntVar v = trail.variable(entry);
    int kind = trail.kind(entry);
    Before view = new Before(trail, entry);
    long scale = r.scale;
    if (v == objective) {
      if (maximize ? kind != AtomicTrail.LE : kind != AtomicTrail.GE) {
        return false;
      }
      long bound = maximize ? -(long) trail.value(entry) : trail.value(entry);
      return reason(view, (bound - 1) * scale + 1, -1, out);
    }
    int j = -1;
    for (int k = 0; k < x.length; k++) {
      if (x[k] == v) {
        j = k;
        break;
      }
    }
    if (j < 0) {
      return false;
    }
    // the values the atom removes that were in the domain before it: each passes the bound
    int lo = trail.removedMin(entry);
    int hi = trail.removedMax(entry);
    if ((long) hi - lo >= 100_000) {
      return false;
    }
    IntDomain root = trail.rootDomain(v);
    int start = out.size();
    long cheapPlain = HARD;
    long cheapFull = HARD;
    // long: w <= hi never ends for hi = Integer.MAX_VALUE
    for (long value = lo; value <= hi; value++) {
      int w = (int) value;
      if (!root.contains(w)) {
        continue;
      }
      int a = Arrays.binarySearch(values[j], w);
      if (trail.excludedBefore(v, w, entry, out)) {
        continue;
      }
      if (a < 0 || r.u[j][a] == HARD) {
        // a value this constraint did not remove
        return false;
      }
      cheapPlain = Math.min(cheapPlain, r.u[j][a]);
      cheapFull = Math.min(cheapFull, cost(view, j, a));
    }
    if (cheapPlain == HARD) {
      return true;
    }
    long top =
        maximize ? -(long) trail.minBefore(objective, entry) : trail.maxBefore(objective, entry);
    addObjectiveBound(trail, entry, top, out);
    int mark = out.size();
    if (reason(view, top * scale + 1 - cheapPlain, j, out)) {
      return true;
    }
    out.truncate(mark);
    if (cheapFull == HARD) {
      out.truncate(start);
      return false;
    }
    addNeighbours(view, j, out);
    return reason(view, top * scale + 1 - cheapFull, j, out);
  }

  private void addObjectiveBound(AtomicTrail trail, int position, long top, EntryList out) {
    if (maximize) {
      if (trail.rootDomain(objective).min() < -top) {
        trail.addBoundReaching(objective, position, true, -top, out);
      }
    } else if (trail.rootDomain(objective).max() > top) {
      trail.addBoundReaching(objective, position, false, top, out);
    }
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    if (r == null) {
      return false;
    }
    int position = trail.size();
    long top =
        maximize
            ? -(long) trail.minBefore(objective, position)
            : trail.maxBefore(objective, position);
    addObjectiveBound(trail, position, top, out);
    return reason(new Before(trail, position), top * r.scale + 1, -1, out);
  }

  @Override
  public CostNetworkBound copy(VarMap map) {
    if (r == null) {
      reparametrise();
    }
    return new CostNetworkBound(this, map.get(objective), map.get(x));
  }

  @Override
  public String toString() {
    return id()
        + " : CostNetworkBound("
        + objective
        + (maximize ? ", max" : ", min")
        + ", variables "
        + x.length
        + ")";
  }
}
