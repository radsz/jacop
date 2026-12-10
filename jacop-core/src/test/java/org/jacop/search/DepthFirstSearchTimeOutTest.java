/*
 * DepthFirstSearchTimeOutTest.java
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

import static org.assertj.core.api.Assertions.assertThat;

import java.util.Random;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.XltY;
import org.jacop.constraints.XneqY;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.junit.jupiter.api.Test;

class DepthFirstSearchTimeOutTest {

  @Test
  void childSearchTimingOutAtStartRestoresTheStoreLevel() {
    // A child search whose time-out had passed when it started returned after raising the store
    // level without removing it. The master search then tried to remove its own level, which was
    // no longer the most recent one, and threw IllegalStateException. Fz2jacop hit this with -t.
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 1, 3), new IntVar(store, "x1", 1, 3)};
    IntVar[] y = {new IntVar(store, "y0", 1, 3), new IntVar(store, "y1", 1, 3)};
    store.impose(new XneqY(x[0], x[1]));
    store.impose(new XneqY(y[0], y[1]));

    assertMasterTimesOutWithChild(store, x, y, 0, -1);
  }

  @Test
  void childSearchTimingOutMakesTheMasterSearchIncomplete() {
    // The master search labels x, which has a single value, and hands the 2^24 assignments of y
    // to the child search. None is a solution (an even sum cannot be 25), so the child times out.
    // The master had no node left to check its own time-out, so it ended with no solution and no
    // time-out, and Fz2jacop printed =====UNSATISFIABLE===== (hakank's farmer_and_cows).
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 0);
    IntVar[] y = new IntVar[24];
    int[] weights = new int[y.length + 1];
    IntVar[] all = new IntVar[y.length + 1];
    for (int i = 0; i < y.length; i++) {
      y[i] = new IntVar(store, "y" + i, 0, 1);
      weights[i] = 2;
      all[i] = y[i];
    }
    weights[y.length] = 1;
    all[y.length] = x;
    store.impose(new LinearInt(all, weights, "==", 25));

    assertMasterTimesOutWithChild(store, new IntVar[] {x}, y, 200, 200);
  }

  @Test
  void childSearchTimingOutAfterASolutionKeepsTheMastersPartOfIt() {
    // All solutions: the master labels x, the child labels y. Under x = 1 the child has a single
    // solution; under x = 2 it enumerates 2^24 solutions and times out among them. The master
    // recorded its own part of a solution only when the child returned without a time-out, so the
    // last solution paired x = 1 with the child's y0 = 2. Assigning it at the end of labeling threw
    // FailException, and Fz2jacop printed =====UNSATISFIABLE===== after the solutions it had
    // printed (KidneyExchange-4-041_c23 with -a --default-search input -t).
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 2);
    IntVar[] y = new IntVar[25];
    y[0] = new IntVar(store, "y0", 1, 2);
    store.impose(new XeqY(x, y[0]));
    for (int i = 1; i < y.length; i++) {
      y[i] = new IntVar(store, "y" + i, 0, 1);
      store.impose(new XltY(y[i], x));
    }

    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    master.setPrintInfo(false);
    child.setPrintInfo(false);
    master.getSolutionListener().searchAll(true);
    child.getSolutionListener().searchAll(true);
    child.setSelectChoicePoint(new SimpleSelect<>(y, null, new IndomainMin<>()));
    child.setTimeOutMilliseconds(200);
    master.addChildSearch(child);
    int level = store.level;

    boolean result =
        master.labeling(store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()));

    assertThat(result).isTrue();
    assertThat(master.timeOutOccured).isTrue();
    assertThat(x.value()).isEqualTo(2);
    assertThat(y[0].value()).isEqualTo(2);
    assertThat(store.level).isEqualTo(level);
  }

  /** Labels x with a master search and y with its child search, which times out. */
  private static void assertMasterTimesOutWithChild(
      Store store, IntVar[] x, IntVar[] y, long masterTimeOut, long childTimeOut) {
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    master.setPrintInfo(false);
    child.setPrintInfo(false);
    child.setSelectChoicePoint(new SimpleSelect<>(y, null, new IndomainMin<>()));
    if (masterTimeOut != 0) {
      master.setTimeOutMilliseconds(masterTimeOut);
    }
    child.setTimeOutMilliseconds(childTimeOut);
    master.addChildSearch(child);
    int level = store.level;

    boolean result = master.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));

    assertThat(result).isFalse();
    assertThat(child.timeOutOccured).isTrue();
    assertThat(master.timeOutOccured).isTrue();
    assertThat(store.level).isEqualTo(level);
  }

  @Test
  void longPropagationStopsAtTheTimeOut() {
    // x < y and y < x lower the maximum of one variable by 1 per propagator call, so proving the
    // failure takes 2 * 10^8 calls. The time-out was checked between search nodes only, so the
    // search ran far past it (hakank's ages, where float bounds converge as slowly) and then
    // reported the failure as a complete search.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 100_000_000);
    IntVar y = new IntVar(store, "y", 0, 100_000_000);
    store.impose(new XltY(x, y));
    store.impose(new XltY(y, x));

    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setTimeOutMilliseconds(100);
    int level = store.level;
    long start = System.currentTimeMillis();

    boolean result =
        search.labeling(store, new SimpleSelect<>(new IntVar[] {x, y}, null, new IndomainMin<>()));

    assertThat(result).isFalse();
    assertThat(search.timeOutOccured).isTrue();
    assertThat(System.currentTimeMillis() - start).isLessThan(10_000);
    assertThat(store.level).isEqualTo(level);
    assertThat(store.getConsistencyDeadline()).isZero();
  }

  @Test
  void noGoodsOfATimedOutSearchKeepEverySolution() {
    // The collector passed the exit to its exit listeners in a loop over its exit child
    // listeners, so an exit listener without exit child listeners threw NullPointerException.
    // The no-goods it imposes after a cut search without solutions must keep every solution.
    Random r = new Random(5);
    int cut = 0;
    for (int run = 0; run < 300; run++) {
      Store store = new Store();
      IntVar[] x = new IntVar[4];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 3);
      }
      int[] w = new int[x.length];
      for (int i = 0; i < w.length; i++) {
        w[i] = r.nextInt(3) - 1;
      }
      int rhs = r.nextInt(3);
      store.impose(new LinearInt(x, w, "<=", rhs));
      int i1 = r.nextInt(2);
      int i2 = 2 + r.nextInt(2);
      store.impose(new XneqY(x[i1], x[i2]));
      int expected = 0;
      for (int t = 0; t < 256; t++) {
        int[] v = {t & 3, (t >> 2) & 3, (t >> 4) & 3, (t >> 6) & 3};
        int sum = 0;
        for (int i = 0; i < w.length; i++) {
          sum += w[i] * v[i];
        }
        if (sum <= rhs && v[i1] != v[i2]) {
          expected++;
        }
      }

      NoGoodsCollector<IntVar> collector = new NoGoodsCollector<>();
      int[] exits = {0};
      collector.setChildrenListeners(
          new ExitListener() {
            @Override
            public void executedAtExit(Store s, int solutions) {
              exits[0]++;
            }

            @Override
            public void setChildrenListeners(ExitListener[] children) {}

            @Override
            public void setChildrenListeners(ExitListener child) {}
          });
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.setExitChildListener(collector);
      search.setTimeOutListener(collector);
      search.setExitListener(collector);
      search.setNodesOut(1 + r.nextInt(8));
      boolean found =
          search.labeling(
              store, new SimpleSelect<>(x, null, new IndomainRandom<>(r.nextInt(1000))));
      assertThat(exits[0]).isEqualTo(1);
      if (found || !collector.timeOut) {
        continue;
      }
      cut++;
      DepthFirstSearch<IntVar> all = new DepthFirstSearch<>();
      all.setPrintInfo(false);
      all.getSolutionListener().searchAll(true);
      all.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));
      assertThat(all.getSolutionListener().solutionsNo()).as("run " + run).isEqualTo(expected);
    }
    assertThat(cut).isPositive();
  }

  @Test
  void searchReusedWithANewTimeOutForgetsTheTimeOutOfItsLastLabeling() {
    // A search keeps its time-out flag from one labeling to the next. Given a new time-out after
    // a labeling that timed out, a child search that had timed out returned at once at the first
    // node of the next labeling, so the master found no solution and reported a time-out again,
    // and a master that explored its whole tree still said it had not.
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 1, 3), new IntVar(store, "x1", 1, 3)};
    IntVar[] y = {new IntVar(store, "y0", 1, 3), new IntVar(store, "y1", 1, 3)};
    store.impose(new XneqY(x[0], x[1]));
    store.impose(new XneqY(y[0], y[1]));
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    master.setPrintInfo(false);
    child.setPrintInfo(false);
    master.setAssignSolution(false);
    child.setSelectChoicePoint(new SimpleSelect<>(y, null, new IndomainMin<>()));
    child.setTimeOutMilliseconds(-1);
    master.addChildSearch(child);
    SimpleSelect<IntVar> select = new SimpleSelect<>(x, null, new IndomainMin<>());

    assertThat(master.labeling(store, select)).isFalse();
    assertThat(master.timeOutOccured).isTrue();

    master.setTimeOut(60);
    child.setTimeOut(60);
    assertThat(master.labeling(store, select)).isTrue();
    assertThat(child.timeOutOccured).isFalse();
    assertThat(master.timeOutOccured).isFalse();

    // a search without a child: a complete second labeling is complete
    DepthFirstSearch<IntVar> single = new DepthFirstSearch<>();
    single.setPrintInfo(false);
    single.setAssignSolution(false);
    single.getSolutionListener().searchAll(true);
    single.setTimeOutMilliseconds(-1);
    single.labeling(store, new SimpleSelect<>(y, null, new IndomainMin<>()));
    assertThat(single.timeOutOccured).isTrue();
    single.setTimeOut(60);
    single.labeling(store, new SimpleSelect<>(y, null, new IndomainMin<>()));
    assertThat(single.exploredCompletely()).isTrue();
  }

  @Test
  void exitListenerRunsWhenAChildTimesOutAtEntryOrATopLevelSearchIsStopped() {
    // the exit listener gives back what the initialize listener set (the precision of a float
    // search); it was skipped when a child search timed out at its entry, and when an exception
    // stopped a top-level labeling
    int[] calls = new int[2];
    InitializeListener init =
        new InitializeListener() {
          @Override
          public void executedAtInitialize(Store store) {
            calls[0]++;
          }

          @Override
          public void setChildrenListeners(InitializeListener[] children) {}

          @Override
          public void setChildrenListeners(InitializeListener child) {}
        };
    ExitListener exit =
        new ExitListener() {
          @Override
          public void executedAtExit(Store store, int solutionsNo) {
            calls[1]++;
          }

          @Override
          public void setChildrenListeners(ExitListener[] children) {}

          @Override
          public void setChildrenListeners(ExitListener child) {}
        };
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x", 1, 2)};
    IntVar[] y = {new IntVar(store, "y", 1, 2)};
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    master.setPrintInfo(false);
    child.setPrintInfo(false);
    master.setAssignSolution(false);
    child.setSelectChoicePoint(new SimpleSelect<>(y, null, new IndomainMin<>()));
    child.setTimeOutMilliseconds(-1);
    child.setInitializeListener(init);
    child.setExitListener(exit);
    master.addChildSearch(child);
    assertThat(master.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()))).isFalse();
    assertThat(calls).containsExactly(1, 1);

    Store other = new Store();
    IntVar[] z = {new IntVar(other, "z", 1, 3)};
    DepthFirstSearch<IntVar> top = new DepthFirstSearch<>();
    top.setPrintInfo(false);
    top.setInitializeListener(init);
    top.setExitListener(exit);
    top.setSolutionListener(
        new SimpleSolutionListener<>() {
          @Override
          public boolean executeAfterSolution(
              Search<IntVar> search, SelectChoicePoint<IntVar> select) {
            throw new IllegalStateException("stop");
          }
        });
    try {
      top.labeling(other, new SimpleSelect<>(z, null, new IndomainMin<>()));
    } catch (IllegalStateException e) {
      // the solution listener stops the search
    }
    assertThat(calls).containsExactly(2, 2);
  }

  @Test
  void nestedPrioritySearchRunsItsExitListenerAtTheLimitOfTheEnclosingOne() {
    // the solution limit of a priority search is an exception that passes through a priority
    // search nested in it, which skipped its exit listener
    for (int limit : new int[] {1, 2, 100}) {
      int[] calls = new int[2];
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 3);
      IntVar y = new IntVar(store, "y", 0, 3);
      DepthFirstSearch<IntVar> sx = new DepthFirstSearch<>();
      sx.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {x, y}, null, new IndomainMin<>()));
      sx.setPrintInfo(false);
      @SuppressWarnings("unchecked")
      PrioritySearch<IntVar> inner =
          new PrioritySearch<>(new IntVar[] {x}, null, new DepthFirstSearch[] {sx});
      inner.setPrintInfo(false);
      inner.setInitializeListener(
          new InitializeListener() {
            @Override
            public void executedAtInitialize(Store s) {
              calls[0]++;
            }

            @Override
            public void setChildrenListeners(InitializeListener[] children) {}

            @Override
            public void setChildrenListeners(InitializeListener child) {}
          });
      inner.setExitListener(
          new ExitListener() {
            @Override
            public void executedAtExit(Store s, int solutionsNo) {
              calls[1]++;
            }

            @Override
            public void setChildrenListeners(ExitListener[] children) {}

            @Override
            public void setChildrenListeners(ExitListener child) {}
          });
      @SuppressWarnings("unchecked")
      PrioritySearch<IntVar> outer =
          new PrioritySearch<>(new IntVar[] {y}, null, new DepthFirstSearch[] {inner});
      outer.setPrintInfo(false);
      outer.setSolutionLimit(limit);

      assertThat(outer.labeling(store)).isTrue();
      assertThat(outer.noSolutions()).isEqualTo(Math.min(limit, 16));
      assertThat(calls).as("limit %d", limit).containsExactly(1, 1);
      assertThat(store.level).isZero();
    }
  }
}
