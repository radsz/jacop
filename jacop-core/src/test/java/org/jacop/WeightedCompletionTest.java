/*
 * WeightedCompletionTest.java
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

package org.jacop;

import static org.assertj.core.api.Assertions.assertThatThrownBy;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.stream.IntStream;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.WeightedCompletion;
import org.jacop.constraints.cumulative.CumulativeUnary;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.ExplanationChecker;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMin;
import org.jacop.search.Search;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.SimpleSelect;
import org.jacop.search.SmallestMin;
import org.junit.jupiter.api.Test;

/**
 * Checks of {@link WeightedCompletion}: the pruning at the root against a reference that solves the
 * mean busy time relaxation in exact arithmetic for every start of every task, and optima of random
 * single machine problems against the weighted sum alone. Solution sets of the constraint alone are
 * compared with a brute-force enumeration in {@link GlobalConstraintBruteForceTest}.
 */
class WeightedCompletionTest {

  // -Dweightedcompletion.instances=20000 for a longer run
  private static final int INSTANCES = Integer.getInteger("weightedcompletion.instances", 1000);

  @Test
  void parallelReasonCitesTheHoleALatestStartSkipped() {
    // x1 at 0 fills the capacity 2 in [0, 1), so x2 completes at 2 at the earliest and the others
    // cost 6: wp <= 10 gives x3 <= 3, and the hole x3 != 3 moves the maximum to 2 (LcgFuzzTest)
    Store store = new Store();
    IntVar x3 = new IntVar(store, "x3", -1, 4);
    IntVar x2 = new IntVar(store, "x2", -1, 4);
    IntVar x1 = new IntVar(store, "x1", -1, 4);
    IntVar wp = new IntVar(store, "wp", 0, 30);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(
        new WeightedCompletion(
            new IntVar[] {x3, x2, x1},
            new int[] {1, 1, 1},
            new int[] {1, 2, 2},
            new int[] {1, 2, 2},
            2,
            wp));
    store.setLevel(store.level + 1);
    x1.domain.in(store.level, x1, 0, 0);
    x2.domain.inMin(store.level, x2, 0);
    x3.domain.inComplement(store.level, x3, 3);
    wp.domain.inMax(store.level, wp, 10);
    assertTrue(store.consistency());
    assertEquals(2, x3.max());
    assertEquals(3, checkOwnReasons(trail));
    trail.detach();
  }

  @Test
  void parallelReasonsImplyTheirAtomsOnDomainsWithHoles() {
    Random rnd = new Random(11);
    int checked = 0;
    for (int instance = 0; instance < 400; instance++) {
      Store store = new Store();
      int n = 2 + rnd.nextInt(3);
      IntVar[] s = new IntVar[n];
      int[] d = new int[n];
      int[] r = new int[n];
      int[] w = new int[n];
      for (int i = 0; i < n; i++) {
        s[i] = new IntVar(store, "s" + i, -1, 5);
        d[i] = rnd.nextInt(3);
        r[i] = rnd.nextInt(3);
        w[i] = rnd.nextInt(3);
      }
      IntVar cost = new IntVar(store, "cost", 0, 40);
      AtomicTrail trail = new AtomicTrail(store);
      store.impose(new WeightedCompletion(s, d, r, w, 2 + rnd.nextInt(2), cost));
      boolean consistent = store.consistency();
      for (int step = 0; consistent && step < 8; step++) {
        store.setLevel(store.level + 1);
        IntVar x = rnd.nextInt(4) == 0 ? cost : s[rnd.nextInt(n)];
        int v = x.min() + rnd.nextInt(x.max() - x.min() + 1);
        try {
          switch (rnd.nextInt(4)) {
            case 0, 1 -> x.domain.inComplement(store.level, x, v);
            case 2 -> x.domain.inMin(store.level, x, v);
            default -> x.domain.inMax(store.level, x, v);
          }
          consistent = store.consistency();
        } catch (FailException _) {
          consistent = false;
        }
      }
      checked += checkOwnReasons(trail);
      trail.detach();
    }
    assertTrue(checked > 100, "reasons checked: " + checked);
  }

  /**
   * Larger parallel resources with release dates, where the prefix rows raise the bound and the
   * reasons are weakened towards the root minima: every weakened reason must still imply its atom.
   */
  @Test
  void parallelWeakenedReasonsImplyTheirAtoms() {
    Random rnd = new Random(23);
    int checked = 0;
    for (int instance = 0; instance < 150; instance++) {
      Store store = new Store();
      int n = 4 + rnd.nextInt(3);
      IntVar[] s = new IntVar[n];
      int[] d = new int[n];
      int[] r = new int[n];
      int[] w = new int[n];
      for (int i = 0; i < n; i++) {
        s[i] = new IntVar(store, "s" + i, rnd.nextInt(4), 9);
        d[i] = 1 + rnd.nextInt(3);
        r[i] = 1 + rnd.nextInt(2);
        w[i] = rnd.nextInt(4);
      }
      IntVar cost = new IntVar(store, "cost", 0, 150);
      AtomicTrail trail = new AtomicTrail(store);
      store.impose(new WeightedCompletion(s, d, r, w, 2 + rnd.nextInt(2), cost));
      boolean consistent = store.consistency();
      for (int step = 0; consistent && step < 10; step++) {
        store.setLevel(store.level + 1);
        IntVar x = rnd.nextInt(3) == 0 ? cost : s[rnd.nextInt(n)];
        int v = x.min() + rnd.nextInt(x.max() - x.min() + 1);
        try {
          switch (rnd.nextInt(3)) {
            case 0 -> x.domain.inMin(store.level, x, v);
            case 1 -> x.domain.inMax(store.level, x, Math.max(v, (x.min() + x.max()) / 2));
            default -> x.domain.in(store.level, x, v, v);
          }
          consistent = store.consistency();
        } catch (FailException _) {
          consistent = false;
        }
      }
      checked += checkOwnReasons(trail);
      trail.detach();
    }
    assertTrue(checked > 100, "reasons checked: " + checked);
  }

  @Test
  void parallelBoundAtLargeStartsIsExact() {
    // both tasks fit side by side on the capacity 3, so the optimum is 2 * (137286366 + 3) +
    // (156029660 + 1); the fluid bound recomputed the energy of a piece from its rounded times,
    // which at 1.4e8 cost about 7 in the moment, and raised the cost to 430602401
    Store store = new Store();
    IntVar s0 = new IntVar(store, "s0", 137286366, 137286369);
    IntVar s1 = new IntVar(store, "s1", 156029660, 156029664);
    IntVar cost = new IntVar(store, "cost", 0, 500000000);
    store.impose(
        new WeightedCompletion(
            new IntVar[] {s0, s1}, new int[] {3, 1}, new int[] {1, 1}, new int[] {2, 1}, 3, cost));
    assertTrue(store.consistency());
    assertEquals(430602399, cost.min());
  }

  /**
   * Solution counts of the constraint alone on a parallel resource with starts of 10^8 and more,
   * where the fluid bound rounds its times, against brute force.
   */
  @Test
  void parallelSolutionsAtLargeStartsMatchBruteForce() {
    Random rnd = new Random(5);
    int compared = 0;
    for (int instance = 0; instance < 1500; instance++) {
      int n = 2 + rnd.nextInt(3);
      int cap = 2 + rnd.nextInt(3);
      int[] d = new int[n];
      int[] r = new int[n];
      int[] w = new int[n];
      int[] lo = new int[n];
      int[] hi = new int[n];
      long some = 0;
      for (int i = 0; i < n; i++) {
        d[i] = rnd.nextInt(4);
        r[i] = rnd.nextInt(cap + 1);
        w[i] = rnd.nextInt(5) == 0 ? 0 : 1 + rnd.nextInt(2);
        lo[i] = (rnd.nextBoolean() ? 100_000_000 : -200_000_000) + rnd.nextInt(100_000_000);
        hi[i] = lo[i] + rnd.nextInt(5);
        some += (long) w[i] * (lo[i] + rnd.nextInt(hi[i] - lo[i] + 1) + d[i]);
      }
      if (some - 50 < IntDomain.MIN_INT || some + 50 > IntDomain.MAX_INT) {
        continue;
      }
      int[] costs = {(int) some - rnd.nextInt(50), (int) some + rnd.nextInt(50)};
      long expected = bruteForceCount(cap, d, r, w, lo, hi, costs);
      String description =
          String.format(
              "instance %d cap=%d d=%s r=%s w=%s lo=%s hi=%s cost=%s",
              instance,
              cap,
              Arrays.toString(d),
              Arrays.toString(r),
              Arrays.toString(w),
              Arrays.toString(lo),
              Arrays.toString(hi),
              Arrays.toString(costs));
      assertEquals(expected, countSolutions(cap, d, r, w, lo, hi, costs), description);
      compared += expected > 0 ? 1 : 0;
    }
    assertTrue(compared > 500, "satisfiable instances: " + compared);
  }

  @Test
  void parallelBoundWithCancellingPartsIsExact() {
    // the fixed task adds 2 * 79548985 * 315764589 to the bound and the shift by the release of s1
    // takes out 79548985 * 315764588, both above 2^53: rounded apart before they cancel, the bound
    // rose to 318195942 over the optimum 79548985 * (315764589 - 315764588 + 3) = 318195940
    Store store = new Store();
    IntVar s0 = new IntVar(store, "s0", 315764588, 315764588);
    IntVar s1 = new IntVar(store, "s1", -315764588, -315764587);
    IntVar cost = new IntVar(store, "cost", 318195935, 520000000);
    store.impose(
        new WeightedCompletion(
            new IntVar[] {s0, s1},
            new int[] {1, 3},
            new int[] {1, 2},
            new int[] {79548985, 79548985},
            2,
            cost));
    assertTrue(store.consistency());
    assertEquals(318195940, cost.min());
  }

  @Test
  void parallelBoundWithTimesOfBothSignsKeepsItsStrength() {
    // a fixed task at -1e8 and a free one at 1e8: the bound is exact, w * (-1e8 + 1) + w * (1e8 +
    // 1); a tolerance taken from the size of the parts lowered it by 100 units of the cost (by
    // 20000
    // with the weights 1e6)
    for (int w : new int[] {10_000, 1_000_000}) {
      Store store = new Store();
      IntVar s0 = new IntVar(store, "s0", -100_000_000, -100_000_000);
      IntVar s1 = new IntVar(store, "s1", 100_000_000, 100_000_003);
      IntVar cost = new IntVar(store, "cost", 0, w == 10_000 ? 35_000 : 500_000_000);
      store.impose(
          new WeightedCompletion(
              new IntVar[] {s0, s1},
              new int[] {1, 1},
              new int[] {1, 2},
              new int[] {w, w},
              2,
              cost));
      assertTrue(store.consistency());
      assertEquals(2 * w, cost.min(), "w = " + w);
      if (w == 10_000) {
        assertEquals(100_000_001, s1.max());
      }
    }
  }

  /**
   * Solution counts with pairs of tasks of one large weight at about X and -X, where the parts of
   * the bound are far larger than the bound, against brute force.
   */
  @Test
  void parallelSolutionsWithCancellingTimesMatchBruteForce() {
    Random rnd = new Random(17);
    int compared = 0;
    for (int instance = 0; instance < 1500; instance++) {
      int cap = 2 + rnd.nextInt(3);
      int x = new int[] {500_000_000, 400_000_000, 300_000_000, 123_456_789}[rnd.nextInt(4)];
      int weight = 10_000_000 + rnd.nextInt(90_000_000);
      int[] d = {rnd.nextInt(4), rnd.nextInt(4)};
      int[] r = {rnd.nextInt(cap + 1), rnd.nextInt(cap + 1)};
      int[] w = {weight, weight};
      int[] lo = {x + rnd.nextInt(4), -x + rnd.nextInt(4)};
      int[] hi = {lo[0] + rnd.nextInt(3), lo[1] + rnd.nextInt(3)};
      long some = 0;
      for (int i = 0; i < 2; i++) {
        some += (long) w[i] * (lo[i] + rnd.nextInt(hi[i] - lo[i] + 1) + d[i]);
      }
      if (some - 50 < IntDomain.MIN_INT || some + 50 > IntDomain.MAX_INT) {
        continue;
      }
      int[] costs = {(int) some - rnd.nextInt(50), (int) some + rnd.nextInt(50)};
      long expected = bruteForceCount(cap, d, r, w, lo, hi, costs);
      String description =
          String.format(
              "instance %d cap=%d d=%s r=%s w=%s lo=%s hi=%s cost=%s",
              instance,
              cap,
              Arrays.toString(d),
              Arrays.toString(r),
              Arrays.toString(w),
              Arrays.toString(lo),
              Arrays.toString(hi),
              Arrays.toString(costs));
      assertEquals(expected, countSolutions(cap, d, r, w, lo, hi, costs), description);
      compared += expected > 0 ? 1 : 0;
    }
    assertTrue(compared > 300, "satisfiable instances: " + compared);
  }

  @Test
  void parallelBoundWithLargeWeightsAndDurationsKeepsTheSolutions() {
    // w * d of a task overflowed the int range (50624 * 46556) in the bound of the other tasks,
    // so the latest starts and the cost bound came out too tight and no solution was left
    int[] d = {46556, 30015, 56061};
    int[] r = {1, 1, 1};
    int[] w = {50624, 63221, 84695};
    int[] lo = {-46558, -30016, -56060};
    int[] hi = {-46558, -30014, -56059};
    int[] costs = {4881, 4953};
    long expected = bruteForceCount(4, d, r, w, lo, hi, costs);
    assertEquals(179, expected);
    assertEquals(expected, countSolutions(4, d, r, w, lo, hi, costs));
  }

  @Test
  void parallelBoundBeyondTheLongRangeKeepsTheSolutions() {
    // twice the constant part of the bound (the fixed tasks at -530000001 with weight 1.8e9)
    // wrapped
    // around the long range without notice, and the constraint failed on a model with solutions
    Store store = new Store();
    IntVar[] s = bigTasks(store, -530000001);
    IntVar cost = new IntVar(store, "cost", -5, 5);
    store.impose(new WeightedCompletion(s, ones(10), ones(10), weights(1_800_000_000), 6, cost));
    assertTrue(store.consistency());
    store.setLevel(store.level + 1);
    for (int i = 5; i < 10; i++) {
      s[i].domain.in(store.level, s[i], 529999999, 529999999);
    }
    assertTrue(store.consistency());
    assertTrue(cost.dom().contains(0));
  }

  @Test
  void parallelBoundBeyondTheLongRangeStillChecksAFixedSchedule() {
    // the same tasks with the fixed ones 1 later: sum w * (s + d) = 9e9 is above the cost
    Store store = new Store();
    IntVar[] s = bigTasks(store, -530000000);
    IntVar cost = new IntVar(store, "cost", -5, 5);
    store.impose(new WeightedCompletion(s, ones(10), ones(10), weights(1_800_000_000), 6, cost));
    assertTrue(store.consistency());
    store.setLevel(store.level + 1);
    for (int i = 5; i < 10; i++) {
      s[i].domain.in(store.level, s[i], 529999999, 529999999);
    }
    assertFalse(store.consistency());
  }

  // five tasks fixed at fixed and five free in 0..529999999
  private static IntVar[] bigTasks(Store store, int fixed) {
    IntVar[] s = new IntVar[10];
    for (int i = 0; i < 10; i++) {
      s[i] =
          i < 5
              ? new IntVar(store, "s" + i, fixed, fixed)
              : new IntVar(store, "s" + i, 0, 529999999);
    }
    return s;
  }

  private static int[] ones(int count) {
    int[] one = new int[count];
    Arrays.fill(one, 1);
    return one;
  }

  private static int[] weights(int weight) {
    int[] w = new int[10];
    Arrays.fill(w, weight);
    return w;
  }

  // the solutions of the constraint alone with the starts in lo..hi and the cost in costs[0..1]
  private static long countSolutions(
      int cap, int[] d, int[] r, int[] w, int[] lo, int[] hi, int[] costs) {
    int n = d.length;
    Store store = new Store();
    IntVar[] all = new IntVar[n + 1];
    for (int i = 0; i < n; i++) {
      all[i] = new IntVar(store, "s" + i, lo[i], hi[i]);
    }
    all[n] = new IntVar(store, "cost", costs[0], costs[1]);
    store.impose(new WeightedCompletion(Arrays.copyOf(all, n), d, r, w, cap, all[n]));
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    boolean found =
        store.consistency()
            && search.labeling(store, new SimpleSelect<>(all, null, new IndomainMin<>()));
    return found ? search.getSolutionListener().solutionsNo() : 0;
  }

  /**
   * The reasons of the parallel bound at starts of 10^8 and more: every reason must imply its atom
   * (the bound of the reason is computed with the same arithmetic as the pruning), checked by brute
   * force over the root domains.
   */
  @Test
  void parallelReasonsAtLargeStartsImplyTheirAtoms() {
    Random rnd = new Random(29);
    int checked = 0;
    for (int instance = 0; instance < 300; instance++) {
      Store store = new Store();
      int n = 2 + rnd.nextInt(3);
      IntVar[] s = new IntVar[n];
      int[] d = new int[n];
      int[] r = new int[n];
      int[] w = new int[n];
      long some = 0;
      for (int i = 0; i < n; i++) {
        int lo = 100_000_000 + rnd.nextInt(100_000_000);
        s[i] = new IntVar(store, "s" + i, lo, lo + rnd.nextInt(6));
        d[i] = rnd.nextInt(4);
        r[i] = rnd.nextInt(4);
        w[i] = rnd.nextInt(3);
        some += (long) w[i] * (lo + d[i]);
      }
      if (some + 60 > IntDomain.MAX_INT) {
        continue;
      }
      IntVar cost = new IntVar(store, "cost", (int) some, (int) some + 30);
      AtomicTrail trail = new AtomicTrail(store);
      int cap = 2 + rnd.nextInt(2);
      WeightedCompletion wc = new WeightedCompletion(s, d, r, w, cap, cost);
      store.impose(wc);
      dive(store, rnd, s, cost);
      for (int e = 0; e < trail.size(); e++) {
        if (trail.reason(e) == wc) {
          EntryList reason = new EntryList();
          assertTrue(trail.explain(e, reason));
          int[] tuple = counterexample(trail, e, reason, s, cost, new int[][] {d, r, w, {cap}});
          String atom = trail.atomString(e);
          assertNull(tuple, () -> atom + " has a solution " + Arrays.toString(tuple));
          checked++;
        }
      }
      trail.detach();
    }
    assertTrue(checked > 50, "reasons checked: " + checked);
  }

  // up to 8 random decisions on the starts and the cost, each followed by propagation
  private static void dive(Store store, Random rnd, IntVar[] s, IntVar cost) {
    boolean consistent = store.consistency();
    for (int step = 0; consistent && step < 8; step++) {
      store.setLevel(store.level + 1);
      // a decision has no reason
      store.currentConstraint = null;
      IntVar x = rnd.nextInt(3) == 0 ? cost : s[rnd.nextInt(s.length)];
      int v = x.min() + rnd.nextInt(x.max() - x.min() + 1);
      try {
        switch (rnd.nextInt(3)) {
          case 0 -> x.domain.inMin(store.level, x, v);
          case 1 -> x.domain.inMax(store.level, x, v);
          default -> x.domain.inComplement(store.level, x, v);
        }
        consistent = store.consistency();
      } catch (FailException _) {
        consistent = false;
      }
    }
  }

  /**
   * A solution of the tasks (durations, uses, weights and capacity in tasks) in the root domains
   * that satisfies the atoms of the reason (as the solver may cite them, lifted or as an excluded
   * value) and not the atom of entry, or null.
   */
  private static int[] counterexample(
      AtomicTrail trail, int entry, EntryList reason, IntVar[] s, IntVar cost, int[][] tasks) {
    int n = s.length;
    int[][] allowed = new int[n + 1][];
    for (int i = 0; i <= n; i++) {
      IntVar x = i < n ? s[i] : cost;
      IntDomain root = trail.rootDomain(x);
      allowed[i] =
          IntStream.rangeClosed(root.min(), root.max())
              .filter(v -> root.contains(v) && allowedBy(trail, entry, reason, x, v))
              .toArray();
      if (allowed[i].length == 0) {
        return null;
      }
    }
    return firstSolution(allowed, tasks[0], tasks[1], tasks[2], tasks[3][0]);
  }

  // the first starts in allowed[0..n-1] that fit the capacity with a cost in allowed[n], or null
  private static int[] firstSolution(int[][] allowed, int[] d, int[] r, int[] w, int cap) {
    int n = d.length;
    long costMax = allowed[n][allowed[n].length - 1];
    int[] at = new int[n];
    int[] start = new int[n];
    while (true) {
      long sum = 0;
      for (int i = 0; i < n; i++) {
        start[i] = allowed[i][at[i]];
        sum += (long) w[i] * ((long) start[i] + d[i]);
      }
      if (sum <= costMax && fits(cap, d, r, start)) {
        return start;
      }
      int i = 0;
      while (i < n && at[i] == allowed[i].length - 1) {
        at[i++] = 0;
      }
      if (i == n) {
        return null;
      }
      at[i]++;
    }
  }

  // whether x = v satisfies the atoms of the reason on x and, when entry is on x, not entry's atom
  private static boolean allowedBy(
      AtomicTrail trail, int entry, EntryList reason, IntVar x, int v) {
    if (trail.variable(entry) == x && holds(trail, entry, v, 0)) {
      return false;
    }
    for (int k = 0; k < reason.size(); k++) {
      int atom = reason.get(k);
      if (trail.variable(atom) != x) {
        continue;
      }
      boolean ok =
          reason.hasExcludedValue(k)
              ? v != reason.excludedValue(k)
              : holds(trail, atom, v, reason.slack(k));
      if (!ok) {
        return false;
      }
    }
    return true;
  }

  // whether x = v satisfies the atom of entry weakened by slack
  private static boolean holds(AtomicTrail trail, int entry, int v, int slack) {
    int value = trail.value(entry);
    return switch (trail.kind(entry)) {
      case AtomicTrail.GE -> v >= value - slack;
      case AtomicTrail.LE -> v <= value + slack;
      default -> v != value;
    };
  }

  // the solutions (starts and cost) of the tasks on a resource of capacity cap with the cost in
  // costs[0]..costs[1] at least sum(i) w[i] * (s[i] + d[i])
  private static long bruteForceCount(
      int cap, int[] d, int[] r, int[] w, int[] lo, int[] hi, int[] costs) {
    int costMin = costs[0];
    int costMax = costs[1];
    int n = d.length;
    int[] s = lo.clone();
    long count = 0;
    while (true) {
      long sum = 0;
      for (int i = 0; i < n; i++) {
        sum += (long) w[i] * ((long) s[i] + d[i]);
      }
      if (sum <= costMax && fits(cap, d, r, s)) {
        count += costMax - Math.max(costMin, sum) + 1;
      }
      int i = 0;
      while (i < n && s[i] == hi[i]) {
        s[i] = lo[i];
        i++;
      }
      if (i == n) {
        return count;
      }
      s[i]++;
    }
  }

  // whether the load at the start of every task is within the capacity
  private static boolean fits(int cap, int[] d, int[] r, int[] s) {
    for (int i = 0; i < d.length; i++) {
      if (d[i] > 0 && r[i] > cap) {
        return false;
      }
      long load = 0;
      for (int j = 0; j < d.length; j++) {
        if (d[i] > 0 && d[j] > 0 && s[j] <= s[i] && s[i] < (long) s[j] + d[j]) {
          load += r[j];
        }
      }
      if (load > cap) {
        return false;
      }
    }
    return true;
  }

  // checks the own reason of every atom WeightedCompletion propagated, by search in a copy
  private static int checkOwnReasons(AtomicTrail trail) {
    ExplanationChecker checker = new ExplanationChecker(trail);
    int checked = 0;
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) instanceof WeightedCompletion) {
        EntryList reason = new EntryList();
        assertTrue(trail.explain(e, reason));
        assertNull(checker.checkReason(e, reason));
        checked++;
      }
    }
    return checked;
  }

  @Test
  void boundOfTwoTasks() {
    // a (d 2, w 1) and b (d 1, w 3) released at 0: b first, cost 3 * 1 + 1 * 3 = 6
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 10);
    IntVar b = new IntVar(store, "b", 0, 10);
    IntVar c = new IntVar(store, "c", 0, 100);
    store.impose(
        new WeightedCompletion(new IntVar[] {a, b}, new int[] {2, 1}, new int[] {1, 3}, c));
    assertTrue(store.consistency());
    assertEquals(6, c.min());
  }

  @Test
  void startsAboveTheCostAreRemoved() {
    // with cost at most 6 only b = 0, a = 1 remains
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 10);
    IntVar b = new IntVar(store, "b", 0, 10);
    IntVar c = new IntVar(store, "c", 0, 6);
    store.impose(
        new WeightedCompletion(new IntVar[] {a, b}, new int[] {2, 1}, new int[] {1, 3}, c));
    assertTrue(store.consistency());
    assertEquals(1, a.value());
    assertEquals(0, b.value());
  }

  @Test
  void overlappingFixedTasksFail() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 0);
    IntVar b = new IntVar(store, "b", 1, 1);
    IntVar c = new IntVar(store, "c", 0, 100);
    store.impose(
        new WeightedCompletion(new IntVar[] {a, b}, new int[] {2, 1}, new int[] {1, 1}, c));
    assertFalse(store.consistency());
  }

  @Test
  void argumentsAreChecked() {
    Store store = new Store();
    IntVar[] s = {new IntVar(store, 0, 3)};
    IntVar c = new IntVar(store, 0, 9);
    assertThatThrownBy(() -> new WeightedCompletion(s, new int[] {1, 2}, new int[] {1}, c))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new WeightedCompletion(s, new int[] {-1}, new int[] {1}, c))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new WeightedCompletion(s, new int[] {1}, new int[] {-1}, c))
        .isInstanceOf(IllegalArgumentException.class);
  }

  /** Starts after the root propagation equal the exact fixpoint of the relaxation. */
  @Test
  void rootPruningMatchesExactReference() {
    Random random = new Random(7);
    for (int instance = 0; instance < INSTANCES; instance++) {
      int n = 1 + random.nextInt(6);
      int[] d = new int[n];
      int[] w = new int[n];
      int[][] dom = new int[n][];
      for (int i = 0; i < n; i++) {
        d[i] = random.nextInt(5);
        w[i] = random.nextInt(6);
        dom[i] = randomDomain(random, random.nextInt(8), 4 + random.nextInt(14));
      }
      int costMax = random.nextInt(4) == 0 ? 10000 : random.nextInt(25 * n * n + 1);

      Store store = new Store();
      IntVar[] s = new IntVar[n];
      for (int i = 0; i < n; i++) {
        s[i] = new IntVar(store, "s" + i, domainOf(dom[i]));
      }
      IntVar c = new IntVar(store, "c", 0, costMax);
      store.impose(new WeightedCompletion(s, d, w, c));
      boolean consistent = store.consistency();

      Reference ref = new Reference(d, w, dom, costMax);
      boolean expected = ref.fixpoint();
      String description =
          "instance "
              + instance
              + " d="
              + Arrays.toString(d)
              + " w="
              + Arrays.toString(w)
              + " domains="
              + Arrays.deepToString(dom)
              + " cost<="
              + costMax;
      assertEquals(expected, consistent, description);
      if (expected) {
        for (int i = 0; i < n; i++) {
          assertEquals(
              Arrays.toString(ref.domains.get(i).stream().mapToInt(Integer::intValue).toArray()),
              Arrays.toString(values(s[i])),
              description + " s" + i);
        }
        // a task whose starts cannot exceed the maximum of the cost is not swept, so its smallest
        // bound may be missing from the minimum of the cost
        assertTrue(c.min() <= ref.costMin, description + " cost " + c.min());
        assertTrue(
            c.min() >= Math.ceilDiv(ref.scaledBound(-1, 0), ref.scale), description + " cost");
      }
    }
  }

  /** Optima of random single machine problems with and without the constraint agree. */
  @Test
  void optimaMatchTheWeightedSum() {
    Random random = new Random(11);
    int count = Math.max(20, INSTANCES / 10);
    for (int instance = 0; instance < count; instance++) {
      int n = 2 + random.nextInt(5);
      int[] d = new int[n];
      int[] w = new int[n];
      int[] r = new int[n];
      for (int i = 0; i < n; i++) {
        d[i] = 1 + random.nextInt(5);
        w[i] = random.nextInt(6);
        r[i] = random.nextInt(3 * n);
      }
      int with = optimum(d, w, r, true);
      int without = optimum(d, w, r, false);
      assertEquals(
          without,
          with,
          "d=" + Arrays.toString(d) + " w=" + Arrays.toString(w) + " r=" + Arrays.toString(r));
    }
  }

  private static int optimum(int[] d, int[] w, int[] r, boolean global) {
    int n = d.length;
    Store store = new Store();
    IntVar[] s = new IntVar[n];
    IntVar[] dv = new IntVar[n];
    IntVar[] one = new IntVar[n];
    int horizon = 0;
    for (int i = 0; i < n; i++) {
      horizon = Math.max(horizon, r[i]);
    }
    for (int i = 0; i < n; i++) {
      horizon += d[i];
    }
    int[] coefficients = new int[n + 1];
    IntVar[] terms = new IntVar[n + 1];
    int constant = 0;
    for (int i = 0; i < n; i++) {
      s[i] = new IntVar(store, "s" + i, r[i], horizon);
      dv[i] = new IntVar(store, d[i], d[i]);
      one[i] = new IntVar(store, 1, 1);
      terms[i] = s[i];
      coefficients[i] = w[i];
      constant += w[i] * d[i];
    }
    IntVar cost = new IntVar(store, "cost", 0, 1000000);
    terms[n] = cost;
    coefficients[n] = -1;
    store.impose(new LinearInt(terms, coefficients, "==", -constant));
    store.impose(new CumulativeUnary(s, dv, one, new IntVar(store, 1, 1)));
    if (global) {
      store.impose(new WeightedCompletion(s, d, w, cost));
    }
    Search<IntVar> search = new DepthFirstSearch<>();
    SelectChoicePoint<IntVar> select =
        new SimpleSelect<>(s, new SmallestMin<>(), new IndomainMin<>());
    search.setPrintInfo(false);
    assertTrue(search.labeling(store, select, cost));
    return cost.value();
  }

  private static int[] randomDomain(Random random, int lo, int width) {
    List<Integer> values = new ArrayList<>();
    for (int v = lo; v <= lo + width; v++) {
      if (random.nextInt(5) != 0) {
        values.add(v);
      }
    }
    if (values.isEmpty()) {
      values.add(lo);
    }
    // a third of the tasks are fixed
    if (random.nextInt(3) == 0) {
      return new int[] {values.get(random.nextInt(values.size()))};
    }
    return values.stream().mapToInt(Integer::intValue).toArray();
  }

  private static IntDomain domainOf(int[] values) {
    IntervalDomain domain = new IntervalDomain();
    for (int v : values) {
      domain.unionAdapt(v, v);
    }
    return domain;
  }

  private static int[] values(IntVar v) {
    List<Integer> list = new ArrayList<>();
    for (int x = v.min(); x <= v.max(); x++) {
      if (v.domain.contains(x)) {
        list.add(x);
      }
    }
    return list.stream().mapToInt(Integer::intValue).toArray();
  }

  /**
   * The pruning of the constraint, computed in exact arithmetic with one unit of time at a time:
   * all bounds are scaled by 2 * L, L the least common multiple of the durations.
   */
  private static final class Reference {
    final int n;
    final int[] d;
    final int[] w;
    final List<List<Integer>> domains = new ArrayList<>();
    final long scale;
    long costMin = 0;
    final long costMax;

    Reference(int[] d, int[] w, int[][] dom, int costMax) {
      this.n = d.length;
      this.d = d;
      this.w = w;
      this.costMax = costMax;
      long l = 1;
      for (int p : d) {
        if (p > 0) {
          l = l / gcd(l, p) * p;
        }
      }
      this.scale = 2 * l;
      for (int[] values : dom) {
        List<Integer> list = new ArrayList<>();
        for (int v : values) {
          list.add(v);
        }
        domains.add(list);
      }
    }

    static long gcd(long a, long b) {
      return b == 0 ? a : gcd(b, a % b);
    }

    boolean fixed(int i) {
      return domains.get(i).size() == 1;
    }

    int min(int i) {
      return domains.get(i).get(0);
    }

    int max(int i) {
      return domains.get(i).get(domains.get(i).size() - 1);
    }

    /** It returns false on failure. */
    boolean fixpoint() {
      boolean changed = true;
      while (changed) {
        changed = false;
        for (int i = 0; i < n; i++) {
          for (int j = i + 1; j < n; j++) {
            if (fixed(i) && fixed(j) && overlap(i, min(i), j, min(j))) {
              return false;
            }
          }
        }
        long bound = scaledBound(-1, 0);
        long best = bound;
        for (int i = 0; i < n; i++) {
          if (fixed(i)) {
            continue;
          }
          if (d[i] == 0) {
            if (w[i] > 0) {
              long others = bound - scale * w[i] * min(i);
              List<Integer> kept = new ArrayList<>();
              for (int t : domains.get(i)) {
                if (others + scale * w[i] * t <= costMax * scale) {
                  kept.add(t);
                }
              }
              if (kept.isEmpty()) {
                return false;
              }
              changed |= kept.size() != domains.get(i).size();
              domains.set(i, kept);
            }
            continue;
          }
          List<Integer> kept = new ArrayList<>();
          long least = Long.MAX_VALUE;
          for (int t = min(i); t <= max(i); t++) {
            boolean clash = false;
            for (int j = 0; j < n; j++) {
              if (j != i && fixed(j) && overlap(i, t, j, min(j))) {
                clash = true;
              }
            }
            if (clash) {
              continue;
            }
            long g = scaledBound(i, t);
            if (g > costMax * scale) {
              continue;
            }
            least = Math.min(least, g);
            if (domains.get(i).contains(t)) {
              kept.add(t);
            }
          }
          if (kept.isEmpty()) {
            return false;
          }
          changed |= kept.size() != domains.get(i).size();
          domains.set(i, kept);
          best = Math.max(best, least);
        }
        long lower = Math.ceilDiv(best, scale);
        if (lower > costMax) {
          return false;
        }
        costMin = Math.max(costMin, lower);
      }
      return true;
    }

    boolean overlap(int i, int ti, int j, int tj) {
      return d[i] > 0 && d[j] > 0 && ti < tj + d[j] && tj < ti + d[i];
    }

    /** The bound with task i at t (none for i &lt; 0), times scale. */
    long scaledBound(int i, int t) {
      long total = 0;
      int horizon = 0;
      List<Integer> free = new ArrayList<>();
      boolean[] busy = new boolean[200];
      for (int j = 0; j < n; j++) {
        if (j == i) {
          total += scale * w[j] * (t + d[j]);
          for (int u = t; u < t + d[j]; u++) {
            busy[u] = true;
          }
        } else if (fixed(j)) {
          total += scale * w[j] * (min(j) + d[j]);
          for (int u = min(j); u < min(j) + d[j]; u++) {
            busy[u] = true;
          }
        } else if (d[j] == 0) {
          total += scale * w[j] * min(j);
        } else {
          free.add(j);
          horizon = Math.max(horizon, min(j));
        }
      }
      int[] remaining = new int[n];
      for (int j : free) {
        remaining[j] = d[j];
      }
      int left = free.size();
      for (int u = 0; left > 0; u++) {
        if (busy[u]) {
          continue;
        }
        int pick = -1;
        for (int j : free) {
          if (remaining[j] > 0
              && min(j) <= u
              && (pick < 0 || (long) w[j] * d[pick] > (long) w[pick] * d[j])) {
            pick = j;
          }
        }
        if (pick < 0) {
          continue;
        }
        // (w / d) * (u + 1/2) times 2 * L
        total += (long) w[pick] * (scale / 2 / d[pick]) * (2L * u + 1);
        if (--remaining[pick] == 0) {
          left--;
        }
      }
      // w * d / 2 times 2 * L
      for (int j : free) {
        total += (long) w[j] * d[j] * (scale / 2);
      }
      return total;
    }
  }
}
