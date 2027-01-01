/*
 * SgmpcsSearchTest.java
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
 * along with this program.  If not, see http://www.gnu.org/licenses/.
 */

package org.jacop.search.sgmpcs;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.time.Duration;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.SumInt;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.cumulative.Cumulative;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.junit.jupiter.api.Test;

/** Solution-guided multi-point constructive search against brute force on small models. */
class SgmpcsSearchTest {

  /**
   * When no search improves on the best elite solution, that solution is the result, also without
   * printing.
   */
  @Test
  void bestEliteSolutionIsReportedWithoutPrinting() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {1, 1, -1}, "==", 0));
    SgmpcsSearch search = new SgmpcsSearch(store, new IntVar[] {x, y}, cost);
    search.setPrintInfo(false);
    search.setTimeOut(5);
    search.search();
    assertNotNull(search.lastSolution());
    assertArrayEquals(new int[] {0, 0}, search.lastSolution());
    assertEquals(0, search.lastCost());
  }

  /**
   * A problem with fewer solutions than elite solutions keeps all of them as elite, and one without
   * solution is reported as such.
   */
  @Test
  void fewerSolutionsThanEliteSize() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", -20, 20);
    store.impose(new LinearInt(new IntVar[] {x, y}, new int[] {1, 1}, "==", 3));
    store.impose(new LinearInt(new IntVar[] {x, y}, new int[] {1, -1}, ">=", 2));
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {1, 2, -1}, "==", 0));
    // the only solution is (3,0) with cost 3
    SgmpcsSearch search = new SgmpcsSearch(store, new IntVar[] {x, y}, cost);
    search.setPrintInfo(false);
    search.setTimeOut(5);
    assertTrue(search.search());
    assertArrayEquals(new int[] {3, 0}, search.lastSolution());
    assertEquals(3, search.lastCost());

    Store empty = new Store();
    IntVar a = new IntVar(empty, "a", 0, 3);
    IntVar b = new IntVar(empty, "b", 0, 3);
    IntVar c = new IntVar(empty, "c", 0, 20);
    empty.impose(new LinearInt(new IntVar[] {a, b, c}, new int[] {1, 1, -1}, "==", 0));
    empty.impose(new LinearInt(new IntVar[] {a, b}, new int[] {1, 1}, ">=", 7));
    SgmpcsSearch none = new SgmpcsSearch(empty, new IntVar[] {a, b}, c);
    none.setPrintInfo(false);
    none.setTimeOut(5);
    assertFalse(none.search());
    assertNull(none.lastSolution());
  }

  /** Elite solutions given by the caller hold the cost after the values of the variables. */
  @Test
  void givenEliteSolutionsReadTheCostAfterTheVariables() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {1, 1, -1}, "==", -5));
    SgmpcsSearch search = new SgmpcsSearch(store, new IntVar[] {x, y}, cost);
    search.setPrintInfo(false);
    search.setTimeOut(5);
    search.setEliteSolutions(new int[][] {{3, 3, 11}, {2, 3, 10}, {3, 2, 10}, {1, 3, 9}});
    assertTrue(search.search());
    assertArrayEquals(new int[] {0, 0}, search.lastSolution());
    assertEquals(5, search.lastCost());
  }

  /** The time-out covers the initial search for elite solutions. */
  @Test
  void timeOutStopsTheInitialSearch() {
    // 13 pigeons in 12 holes: plain depth-first search needs minutes to show there is no solution
    Store store = new Store();
    IntVar[] x = new IntVar[13];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, x.length - 2);
    }
    for (int i = 0; i < x.length; i++) {
      for (int j = i + 1; j < x.length; j++) {
        store.impose(new XneqY(x[i], x[j]));
      }
    }
    IntVar cost = new IntVar(store, "cost", 0, 1000);
    store.impose(new SumInt(x, "==", cost));
    SgmpcsSearch search = new SgmpcsSearch(store, x, cost);
    search.setPrintInfo(false);
    search.setTimeOut(1);
    assertFalse(assertTimeoutPreemptively(Duration.ofSeconds(20), search::search));
    assertNull(search.lastSolution());
  }

  /**
   * Random small models (linear, alldistinct, element, cumulative) against brute force: the search
   * returns a solution exactly when one exists, the solution holds, its cost is the reported one
   * and, when the search stopped before its time-out, the optimum.
   */
  @Test
  void optimumMatchesBruteForce() {
    int trials = Integer.getInteger("sgmpcs.trials", 200);
    for (int t = 0; t < trials; t++) {
      Random r = new Random(1000 + t);
      Store.getRandom().setSeed(t);
      int n = 3 + r.nextInt(3);
      int d = 3 + r.nextInt(3);
      int[][] dom = new int[n][];
      for (int i = 0; i < n; i++) {
        dom[i] = r.ints(0, d).distinct().limit(1 + r.nextInt(d)).sorted().toArray();
      }
      int[] w = r.ints(n, -2, 5).toArray();
      int[][] table = new int[n][];
      for (int i = 0; i < n; i++) {
        table[i] = r.nextBoolean() ? r.ints(d, -3, 4).toArray() : null;
      }
      int[][] rows = new int[r.nextInt(3)][];
      int[] rhs = new int[rows.length];
      for (int c = 0; c < rows.length; c++) {
        rows[c] = r.ints(n, -2, 3).toArray();
        rhs[c] = r.nextInt(6);
      }
      boolean distinct = r.nextInt(3) == 0;
      int[] dur = r.nextInt(3) == 0 ? r.ints(n, 1, 3).toArray() : null;
      int[] res = r.ints(n, 1, 3).toArray();
      int limit = 2 + r.nextInt(2);

      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i);
        for (int v : dom[i]) {
          x[i].addDom(v, v);
        }
      }
      IntVar cost = new IntVar(store, "cost", -1000, 1000);
      List<IntVar> terms = new ArrayList<>(List.of(x));
      List<Integer> weights = new ArrayList<>();
      for (int i = 0; i < n; i++) {
        weights.add(w[i]);
      }
      for (int i = 0; i < n; i++) {
        if (table[i] != null) {
          IntVar e = new IntVar(store, "e" + i, -3, 3);
          store.impose(new ElementInteger(x[i], table[i], e, -1));
          terms.add(e);
          weights.add(1);
        }
      }
      terms.add(cost);
      weights.add(-1);
      store.impose(
          new LinearInt(
              terms.toArray(new IntVar[0]),
              weights.stream().mapToInt(Integer::intValue).toArray(),
              "==",
              0));
      for (int c = 0; c < rows.length; c++) {
        store.impose(new LinearInt(x, rows[c], "<=", rhs[c]));
      }
      if (distinct) {
        store.impose(new Alldistinct(x));
      }
      if (dur != null) {
        IntVar[] durations = new IntVar[n];
        IntVar[] resources = new IntVar[n];
        for (int i = 0; i < n; i++) {
          durations[i] = new IntVar(store, dur[i], dur[i]);
          resources[i] = new IntVar(store, res[i], res[i]);
        }
        store.impose(new Cumulative(x, durations, resources, new IntVar(store, limit, limit)));
      }

      int best = Integer.MAX_VALUE;
      int[] tuple = new int[n];
      int[] index = new int[n];
      while (true) {
        for (int i = 0; i < n; i++) {
          tuple[i] = dom[i][index[i]];
        }
        if (holds(tuple, rows, rhs, distinct, dur, res, limit)) {
          best = Math.min(best, cost(tuple, w, table));
        }
        int i = 0;
        while (i < n && ++index[i] == dom[i].length) {
          index[i++] = 0;
        }
        if (i == n) {
          break;
        }
      }

      IntVar[] vars = x;
      int costAt = -1;
      if (r.nextBoolean()) {
        costAt = r.nextInt(n + 1);
        List<IntVar> withCost = new ArrayList<>(List.of(x));
        withCost.add(costAt, cost);
        vars = withCost.toArray(new IntVar[0]);
      }
      SgmpcsSearch search = new SgmpcsSearch(store, vars, cost);
      search.setPrintInfo(false);
      search.setTimeOut(5);
      search.setEliteSize(1 + r.nextInt(5));
      search.setInitialSolutionsSize(1 + r.nextInt(20));
      search.setFailStrategy(r.nextBoolean() ? SgmpcsSearch.LUBY : SgmpcsSearch.POLY);
      long start = System.currentTimeMillis();
      boolean found = search.search();
      boolean timedOut = System.currentTimeMillis() - start >= 4000;
      String where = "trial " + t;
      if (best == Integer.MAX_VALUE) {
        assertFalse(found, where);
        continue;
      }
      assertTrue(found, where);
      int[] solution = search.lastSolution();
      assertEquals(vars.length, solution.length, where);
      int[] values = new int[n];
      for (int i = 0, j = 0; i < vars.length; i++) {
        if (i == costAt) {
          assertEquals(search.lastCost(), solution[i], where);
        } else {
          values[j++] = solution[i];
        }
      }
      for (int i = 0; i < n; i++) {
        assertTrue(Arrays.binarySearch(dom[i], values[i]) >= 0, where);
      }
      assertTrue(holds(values, rows, rhs, distinct, dur, res, limit), where);
      assertEquals(cost(values, w, table), search.lastCost(), where);
      if (!timedOut) {
        assertEquals(best, search.lastCost(), where);
      }
    }
  }

  /** The search leaves the store as it found it: its cost bounds are gone afterwards. */
  @Test
  void storeIsLeftAsFound() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {1, 1, -1}, "==", 0));
    int constraints = cost.sizeConstraints();
    SgmpcsSearch search = new SgmpcsSearch(store, new IntVar[] {x, y}, cost);
    search.setPrintInfo(false);
    search.setTimeOut(5);
    search.setEliteSolutions(new int[][] {{3, 3, 6}, {2, 3, 5}, {3, 2, 5}, {1, 3, 4}});
    assertTrue(search.search());
    assertEquals(0, search.lastCost());
    assertEquals(0, store.level);
    assertEquals(constraints, cost.sizeConstraints());
    assertTrue(store.consistency());
    assertEquals(0, cost.min());
    assertEquals(6, cost.max());
  }

  private static int cost(int[] x, int[] w, int[][] table) {
    int c = 0;
    for (int i = 0; i < x.length; i++) {
      c += w[i] * x[i] + (table[i] == null ? 0 : table[i][x[i]]);
    }
    return c;
  }

  private static boolean holds(
      int[] x, int[][] rows, int[] rhs, boolean distinct, int[] dur, int[] res, int limit) {
    for (int c = 0; c < rows.length; c++) {
      int s = 0;
      for (int i = 0; i < x.length; i++) {
        s += rows[c][i] * x[i];
      }
      if (s > rhs[c]) {
        return false;
      }
    }
    for (int i = 0; i < x.length; i++) {
      for (int j = i + 1; j < x.length; j++) {
        if (distinct && x[i] == x[j]) {
          return false;
        }
      }
    }
    if (dur != null) {
      for (int time = 0; time < 10; time++) {
        int load = 0;
        for (int i = 0; i < x.length; i++) {
          if (x[i] <= time && time < x[i] + dur[i]) {
            load += res[i];
          }
        }
        if (load > limit) {
          return false;
        }
      }
    }
    return true;
  }

  /** The time-out of an improvement search is in milliseconds, as its interface documents. */
  @Test
  void improvementSearchTimeOutIsInMilliseconds() {
    // 13 pigeons in 12 holes: plain depth-first search needs minutes to show there is no solution
    Store store = new Store();
    IntVar[] x = new IntVar[13];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, x.length - 2);
    }
    for (int i = 0; i < x.length; i++) {
      for (int j = i + 1; j < x.length; j++) {
        store.impose(new XneqY(x[i], x[j]));
      }
    }
    IntVar cost = new IntVar(store, "cost", 0, 1000);
    store.impose(new SumInt(x, "==", cost));
    SimpleImprovementSearch<IntVar> search = new SimpleImprovementSearch<>(store, x, cost);
    search.setPrintInfo(false);
    search.setTimeOut(200);
    assertFalse(
        assertTimeoutPreemptively(
            Duration.ofSeconds(20), () -> search.searchFromEmptySolution(Integer.MAX_VALUE)));
  }

  /**
   * An improvement search used on its own, without a time-out set, has no time-out: it set a
   * time-out of 0 ms, so it stopped at once and returned false for a model with solutions.
   */
  @Test
  void improvementSearchWithoutTimeOutHasNone() {
    Store store = new Store();
    IntVar[] x = new IntVar[30];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, x.length - 1);
    }
    for (int i = 0; i < x.length; i++) {
      for (int j = i + 1; j < x.length; j++) {
        store.impose(new XneqY(x[i], x[j]));
      }
    }
    IntVar cost = new IntVar(store, "cost", 0, 1000);
    store.impose(new SumInt(x, "==", cost));
    SimpleImprovementSearch<IntVar> search = new SimpleImprovementSearch<>(store, x, cost);
    search.setPrintInfo(false);
    assertTrue(search.searchFromEmptySolution(1000));
    int[] elite = search.getSolution().clone();
    assertTrue(search.searchFromEliteSolution(elite, 1000));
  }
}
