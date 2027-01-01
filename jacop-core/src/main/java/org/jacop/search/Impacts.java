/*
 * Impacts.java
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

package org.jacop.search;

import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.Map;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * The impacts of Impact-Based Search (P. Refalo, "Impact-Based Search Strategies for Constraint
 * Programming", CP 2004, LNCS 3258, pp. 557-571): the estimate of the search space is the product P
 * of the domain sizes of the search variables, and the impact of a decision x = a is the share of P
 * it removes, I(x = a) = 1 - P<sub>after</sub> / P<sub>before</sub>, 1 for a decision whose
 * propagation fails. The impact of each value is the average of the impacts observed so far
 * (Section 4.1), and the estimate of the search tree under a variable is the sum of 1 - I(x = a)
 * over the values left in its domain (Section 4.2); the variable with the smallest estimate, the
 * greatest impact, is chosen first. Before search the impacts are initialised by probing (Section
 * 4.3): each value of a small domain, and the parts of a larger domain split s times in halves (at
 * most 2<sup>s</sup> parts), are tried once at the root, and the impact of a part is shared by its
 * values as 1 - (1 - I(x &isin; D<sup>w</sup>)) / |D<sup>w</sup>|. An initial impact is replaced by
 * the first impact observed in search. Ties between variables of equivalent estimates are broken at
 * random ({@link ImpactRandomTie}, Section 5.3), after node impacts (Section 4.4) when they are on
 * ({@link #setNodeImpacts}, system property {@code org.jacop.search.impact.nodeImpacts}): the
 * values of the variables of the tie are tried at the node, each value of a domain of at most
 * 2<sup>6</sup> values and the parts of a larger one ({@code org.jacop.search.impact.nodeSplit}),
 * and their impacts observed.
 *
 * <p>JaCoP adaptations: the product is over the search variables (as in Choco's implementation),
 * computed as a sum of logarithms; the impacts of a variable with a domain wider than the bucket
 * limit (system property {@code org.jacop.search.impact.buckets}, 256, lowered on models with many
 * variables so that all tables hold at most 2 million entries) are kept per range of values
 * (bucket), whose values share the average; the sums over the domain are read from a Fenwick tree
 * per variable, in O(log b) per interval of the domain. A decision on a range (x &le; c, x &gt; c
 * of split search) is observed as the probe of a part, its impact shared by its values. Probing
 * stops after the time of {@link #setProbeBudget} (system property {@code
 * org.jacop.search.impact.probeMillis}, 1000 ms); the variables it did not reach start with the
 * impact of a decision that propagates nothing, 1 - 1/|D|. Probing changes nothing: it records no
 * change for lazy clause generation, counts no failure for weighted-degree or activity heuristics,
 * and removes no value that failed.
 *
 * <p>The decisions are observed by {@link ImpactSelect}, which wraps the selection that branches;
 * {@link ImpactBased} orders the variables by these impacts and {@link IndomainImpact} picks the
 * value with the smallest impact.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class Impacts extends ImpactsBase {

  /** The largest number of buckets of a variable. */
  static final int MAX_BUCKETS = Integer.getInteger("org.jacop.search.impact.buckets", 256);

  /** The largest number of buckets over all variables. */
  static final long MAX_TOTAL_BUCKETS = 2_000_000L;

  /** The number of times a domain is split in halves for probing (Section 4.3: s). */
  static final int SPLIT = Integer.getInteger("org.jacop.search.impact.split", 4);

  /**
   * Whether ties between variables of equivalent impact are broken by node impacts (Section 4.4):
   * the system property {@code org.jacop.search.impact.nodeImpacts}.
   */
  static final boolean NODE_IMPACTS =
      Boolean.parseBoolean(System.getProperty("org.jacop.search.impact.nodeImpacts", "false"));

  /**
   * The estimates within this share above the smallest are a tie for node impacts: the system
   * property {@code org.jacop.search.impact.nodeTie}.
   */
  static final double NODE_TIE =
      Double.parseDouble(System.getProperty("org.jacop.search.impact.nodeTie", "0.05"));

  /** The most variables of a tie whose node impacts are computed at a node. */
  static final int NODE_TIES = Integer.getInteger("org.jacop.search.impact.nodeTies", 16);

  /**
   * The splits of a domain for node impacts: each value of a domain of at most 2^s values is tried,
   * a larger one in at most 2^s parts.
   */
  static final int NODE_SPLIT = Integer.getInteger("org.jacop.search.impact.nodeSplit", 6);

  private static final double[] LOG = new double[4097];

  static {
    for (int i = 1; i < LOG.length; i++) {
      LOG[i] = StrictMath.log(i);
    }
  }

  final IntVar[] vars;
  private final Map<IntVar, Integer> positions = new IdentityHashMap<>();

  // per variable: the first value of the first bucket, the width of a bucket, the buckets
  private final int[] base;
  private final int[] width;
  private final int[] buckets;
  private final int[] top;

  // per variable and bucket: the average impact of its values, the impacts observed (0 while the
  // average is the initial one), and the Fenwick tree of width * (1 - average)
  private final double[][] average;
  private final int[][] observed;
  private final double[][] tree;

  private boolean nodeImpacts = NODE_IMPACTS;

  // the estimates and the variables of a tie, reused at every node
  private double[] estimates = new double[0];
  private int[] tied = new int[0];

  /**
   * Creates the impacts of the given search variables; a variable repeated keeps its first
   * position.
   *
   * @param vars the search variables.
   */
  public Impacts(IntVar[] vars) {
    this.vars = vars.clone();
    int n = this.vars.length;
    base = new int[n];
    width = new int[n];
    buckets = new int[n];
    top = new int[n];
    average = new double[n][];
    observed = new int[n][];
    tree = new double[n][];
    long limit = Math.max(2L, Math.min(MAX_BUCKETS, MAX_TOTAL_BUCKETS / Math.max(1, n)));
    for (int i = 0; i < n; i++) {
      IntVar x = this.vars[i];
      positions.putIfAbsent(x, i);
      long span = (long) x.max() - x.min() + 1;
      int b = (int) Math.min(span, limit);
      int w = (int) ((span + b - 1) / b);
      b = (int) ((span + w - 1) / w);
      base[i] = x.min();
      top[i] = x.max();
      width[i] = w;
      buckets[i] = b;
      average[i] = new double[b];
      observed[i] = new int[b];
      tree[i] = new double[b + 1];
      double initial = 1.0d - 1.0d / Math.max(1, x.getSize());
      for (int k = 0; k < b; k++) {
        average[i][k] = initial;
      }
      rebuild(i);
    }
  }

  /**
   * Sets the time probing may take before search; 0 for no probing.
   *
   * @param millis the time in milliseconds.
   * @return this.
   */
  @Override
  public Impacts setProbeBudget(long millis) {
    super.setProbeBudget(millis);
    return this;
  }

  /**
   * Sets whether ties between variables of equivalent impact are broken by node impacts (Section
   * 4.4); by default the system property {@code org.jacop.search.impact.nodeImpacts}, false.
   *
   * @param on whether node impacts are computed.
   * @return this.
   */
  public Impacts setNodeImpacts(boolean on) {
    nodeImpacts = on;
    return this;
  }

  /**
   * Returns the position of a search variable, -1 for another variable.
   *
   * @param x the variable.
   * @return its position.
   */
  @Override
  public int position(Var x) {
    Integer i = positions.get(x);
    return i == null ? -1 : i;
  }

  /**
   * Returns log P, the logarithm of the product of the domain sizes of the search variables.
   *
   * @return log P.
   */
  @Override
  public double logSize() {
    double s = 0.0d;
    for (IntVar x : vars) {
      int d = x.getSize();
      s += d < LOG.length ? LOG[d] : StrictMath.log(d);
    }
    return s;
  }

  /**
   * Returns the estimate of the search tree under a search variable, relative to the current P: the
   * sum of 1 - I(x = a) over the values a of its domain (Section 4.2). The smaller, the greater the
   * impact of the variable.
   *
   * @param x the variable.
   * @return the estimate, or the domain size for a variable that is not a search variable.
   */
  public double estimate(IntVar x) {
    int i = position(x);
    if (i < 0) {
      return x.getSize();
    }
    IntDomain d = x.domain;
    int intervals = d.noIntervals();
    double s = 0.0d;
    for (int k = 0; k < intervals; k++) {
      s += rangeSum(i, d.leftElement(k), d.rightElement(k));
    }
    return s;
  }

  /**
   * Returns the average impact of a value of a search variable, I(x = a).
   *
   * @param x the variable.
   * @param a the value.
   * @return its impact, between 0 and 1; 0 for a variable that is not a search variable.
   */
  public double impact(IntVar x, int a) {
    int i = position(x);
    if (i < 0) {
      return 0.0d;
    }
    return average[i][bucket(i, a)];
  }

  /**
   * Records the impact observed for the decision that the search variable at position i takes a
   * value of [lo, hi], which held count values of its domain.
   *
   * @param i the position of the variable.
   * @param lo the smallest value of the decision.
   * @param hi the largest value of the decision.
   * @param count the number of values of the domain in [lo, hi] when the decision was taken.
   * @param impact the impact of the decision, 1 - P_after / P_before.
   */
  void observe(int i, int lo, int hi, int count, double impact) {
    observations++;
    double perValue = 1.0d - (1.0d - impact) / Math.max(1, count);
    int from = bucket(i, lo);
    int to = bucket(i, hi);
    for (int k = from; k <= to; k++) {
      int n = observed[i][k];
      // the initial impact of probing is replaced by the first one observed
      double a = n == 0 ? perValue : (average[i][k] * n + perValue) / (n + 1);
      observed[i][k] = n + 1;
      set(i, k, a);
    }
  }

  /** Sets the initial impact of the values in [lo, hi] of the variable at position i. */
  private void initial(int i, int lo, int hi, int count, double impact) {
    double perValue = 1.0d - (1.0d - impact) / Math.max(1, count);
    int from = bucket(i, lo);
    int to = bucket(i, hi);
    for (int k = from; k <= to; k++) {
      if (observed[i][k] == 0) {
        set(i, k, perValue);
      }
    }
  }

  /**
   * Returns the number of values of a domain within [lo, hi].
   *
   * @param d the domain.
   * @param lo the smallest value.
   * @param hi the largest value.
   * @return the number of values.
   */
  static int count(IntDomain d, int lo, int hi) {
    if (lo <= d.min() && hi >= d.max()) {
      return d.getSize();
    }
    int c = 0;
    int intervals = d.noIntervals();
    for (int k = 0; k < intervals; k++) {
      int l = Math.max(lo, d.leftElement(k));
      int r = Math.min(hi, d.rightElement(k));
      if (l <= r) {
        c += r - l + 1;
      }
    }
    return c;
  }

  @Override
  void probeAll(Store store, long deadline) {
    double before = logSize();
    for (int i = 0; i < vars.length && System.nanoTime() < deadline && probes < probeLimit; i++) {
      IntVar x = vars[i];
      if (x.singleton() || positions.get(x) != i) {
        continue;
      }
      probedVariables++;
      if (!probeParts(store, i, x.min(), x.max(), SPLIT, before, deadline, false)) {
        break;
      }
    }
  }

  /**
   * Breaks a tie between the variables of equivalent impact by node impacts (Section 4.4): when
   * several unassigned variables have about the smallest estimate (within {@code
   * org.jacop.search.impact.nodeTie}, 5 % above it), the values of each (at most {@code
   * org.jacop.search.impact.nodeTies} of them, chosen at random) are tried at this node and their
   * impacts observed, so that the estimates compared next are those of this node. A value that
   * fails gets impact 1; it is not removed (the weak singleton arc consistency of the paper), since
   * a heuristic changes no domain.
   *
   * @param store the store of the variables.
   */
  void nodeImpacts(Store store) {
    if (!nodeImpacts || vars.length < 2) {
      return;
    }
    if (estimates.length < vars.length) {
      estimates = new double[vars.length];
      tied = new int[vars.length];
    }
    double best = Double.POSITIVE_INFINITY;
    for (int i = 0; i < vars.length; i++) {
      IntVar x = vars[i];
      if (x.singleton() || positions.get(x) != i) {
        estimates[i] = Double.NaN;
        continue;
      }
      estimates[i] = estimate(x);
      best = Math.min(best, estimates[i]);
    }
    int ties = 0;
    for (int i = 0; i < vars.length; i++) {
      double e = estimates[i];
      if (!Double.isNaN(e) && (e <= best * (1.0d + NODE_TIE) || equivalent(e, best))) {
        tied[ties++] = i;
      }
    }
    if (ties < 2) {
      return;
    }
    nodeImpactNodes++;
    // a random subset of a large tie
    int n = Math.min(ties, NODE_TIES);
    for (int k = 0; k < n; k++) {
      int j = k + Store.getRandom().nextInt(ties - k);
      int t = tied[k];
      tied[k] = tied[j];
      tied[j] = t;
    }
    int[] chosen = Arrays.copyOf(tied, n);
    quietly(
        store,
        () -> {
          double before = logSize();
          for (int i : chosen) {
            IntVar x = vars[i];
            probeParts(store, i, x.min(), x.max(), NODE_SPLIT, before, Long.MAX_VALUE, true);
          }
        });
  }

  /**
   * Probes the values of [lo, hi] of the variable at position i: each value when they are at most
   * 2^splits, else the two halves of the range with one split less, so that a variable takes at
   * most 2^s probes. Returns false when the time ran out.
   */
  private boolean probeParts(
      Store store,
      int i,
      int lo,
      int hi,
      int splits,
      double before,
      long deadline,
      boolean observe) {
    IntVar x = vars[i];
    int c = count(x.domain, lo, hi);
    if (c == 0) {
      return true;
    }
    if (c <= 1 << splits) {
      IntDomain d = x.domain;
      for (int k = 0; k < d.noIntervals(); k++) {
        long l = Math.max(lo, d.leftElement(k));
        long r = Math.min(hi, d.rightElement(k));
        for (long a = l; a <= r; a++) {
          if (!probe(store, i, (int) a, (int) a, 1, before, deadline, observe)) {
            return false;
          }
        }
      }
      return true;
    }
    if (splits == 0) {
      return probe(store, i, lo, hi, c, before, deadline, observe);
    }
    int mid = (int) (((long) lo + hi) >> 1);
    return probeParts(store, i, lo, mid, splits - 1, before, deadline, observe)
        && probeParts(store, i, mid + 1, hi, splits - 1, before, deadline, observe);
  }

  /**
   * Tries x in [lo, hi] at a new level and records its impact, as an initial impact or as an
   * observed one; false when the time ran out.
   */
  private boolean probe(
      Store store,
      int i,
      int lo,
      int hi,
      int count,
      double before,
      long deadline,
      boolean observe) {
    if (System.nanoTime() >= deadline || probes >= probeLimit) {
      return false;
    }
    IntVar x = vars[i];
    if (count == x.getSize()) {
      return true;
    }
    double after = probe(store, () -> x.domain.in(store.level, x, lo, hi));
    double impact = impactOf(before, after);
    if (observe) {
      observe(i, lo, hi, count, impact);
    } else {
      initial(i, lo, hi, count, impact);
    }
    return true;
  }

  private int bucket(int i, int a) {
    long k = ((long) a - base[i]) / width[i];
    if (k < 0) {
      return 0;
    }
    return (int) Math.min(k, buckets[i] - 1L);
  }

  /** The sum of 1 - I(x = a) over the values a of [lo, hi]. */
  private double rangeSum(int i, int lo, int hi) {
    int from = bucket(i, lo);
    int to = bucket(i, hi);
    int w = width[i];
    if (w == 1) {
      return prefix(i, to + 1) - prefix(i, from);
    }
    if (from == to) {
      return (hi - lo + 1) * (1.0d - average[i][from]);
    }
    // the partial buckets at both ends, the whole ones between
    long firstEnd = base[i] + (from + 1L) * w - 1;
    long lastStart = base[i] + (long) to * w;
    double s = (firstEnd - lo + 1) * (1.0d - average[i][from]);
    s += (hi - lastStart + 1) * (1.0d - average[i][to]);
    if (to > from + 1) {
      s += prefix(i, to) - prefix(i, from + 1);
    }
    return s;
  }

  private void set(int i, int k, double a) {
    double old = average[i][k];
    average[i][k] = a;
    double delta = bucketWidth(i, k) * (old - a);
    double[] t = tree[i];
    for (int p = k + 1; p < t.length; p += p & -p) {
      t[p] += delta;
    }
  }

  private void rebuild(int i) {
    double[] t = tree[i];
    Arrays.fill(t, 0.0d);
    for (int k = 0; k < buckets[i]; k++) {
      t[k + 1] += bucketWidth(i, k) * (1.0d - average[i][k]);
      int parent = (k + 1) + ((k + 1) & -(k + 1));
      if (parent < t.length) {
        t[parent] += t[k + 1];
      }
    }
  }

  /** The number of integers of bucket k, the last one possibly shorter. */
  private long bucketWidth(int i, int k) {
    long start = (long) base[i] + (long) k * width[i];
    long end = Math.min(start + width[i] - 1, (long) top[i]);
    return Math.max(1, end - start + 1);
  }

  /** The sum of the first k buckets of the Fenwick tree. */
  private double prefix(int i, int k) {
    double s = 0.0d;
    double[] t = tree[i];
    for (int p = k; p > 0; p -= p & -p) {
      s += t[p];
    }
    return s;
  }

  @Override
  public String toString() {
    return "Impacts("
        + vars.length
        + " variables, "
        + probes
        + " probes, "
        + observations
        + " observations)";
  }
}
