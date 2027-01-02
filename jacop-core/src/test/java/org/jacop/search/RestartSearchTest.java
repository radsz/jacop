/*
 * RestartSearchTest.java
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
 * preservation of specified reasonable legal notices and author attributions
 * in accordance with Section 7 of the GNU Affero General Public License.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.search;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.time.Duration;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.function.Consumer;
import java.util.function.Supplier;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.XltY;
import org.jacop.constraints.XneqY;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.search.restart.Calculator;
import org.jacop.search.restart.ConstantCalculator;
import org.jacop.search.restart.CustomReport;
import org.jacop.search.restart.GeometricCalculator;
import org.jacop.search.restart.LinearCalculator;
import org.jacop.search.restart.LubyCalculator;
import org.jacop.search.restart.RestartHook;
import org.jacop.search.restart.RestartSearch;
import org.junit.jupiter.api.Test;

/**
 * Tests of {@link RestartSearch}: the optimum and the satisfiability it reports on random small
 * instances against a brute-force enumeration, with restart limits small enough that most runs end
 * at their fail limit.
 */
class RestartSearchTest {

  private static final int N = 6;
  private static final int MAX_VALUE = 4;

  /** A random instance: binary constraints between six variables and a weighted-sum cost. */
  private record Instance(int[][] neq, int[][] lt, int[] weights) {

    @Override
    public String toString() {
      return "neq "
          + Arrays.deepToString(neq)
          + ", lt "
          + Arrays.deepToString(lt)
          + ", weights "
          + Arrays.toString(weights);
    }

    static Instance random(Random rnd) {
      List<int[]> neq = new ArrayList<>();
      List<int[]> lt = new ArrayList<>();
      for (int i = 0; i < N; i++) {
        for (int j = i + 1; j < N; j++) {
          int r = rnd.nextInt(10);
          if (r < 5) {
            neq.add(new int[] {i, j});
          } else if (r < 6) {
            lt.add(rnd.nextBoolean() ? new int[] {i, j} : new int[] {j, i});
          }
        }
      }
      int[] weights = new int[N];
      for (int i = 0; i < N; i++) {
        weights[i] = rnd.nextInt(7) - 2;
      }
      return new Instance(neq.toArray(new int[0][]), lt.toArray(new int[0][]), weights);
    }

    boolean satisfied(int[] x) {
      for (int[] c : neq) {
        if (x[c[0]] == x[c[1]]) {
          return false;
        }
      }
      for (int[] c : lt) {
        if (x[c[0]] >= x[c[1]]) {
          return false;
        }
      }
      return true;
    }

    int cost(int[] x) {
      int sum = 0;
      for (int i = 0; i < N; i++) {
        sum += weights[i] * x[i];
      }
      return sum;
    }

    /** The minimum cost over all solutions, or null when there is none. */
    Integer bruteForceOptimum() {
      Integer best = null;
      int[] x = new int[N];
      int total = (int) Math.pow(MAX_VALUE + 1, N);
      for (int k = 0; k < total; k++) {
        int code = k;
        for (int i = 0; i < N; i++) {
          x[i] = code % (MAX_VALUE + 1);
          code /= MAX_VALUE + 1;
        }
        if (satisfied(x) && (best == null || cost(x) < best)) {
          best = cost(x);
        }
      }
      return best;
    }
  }

  /** A model of an instance in a fresh store. */
  private static final class Model {
    final Store store = new Store();
    final IntVar[] x = new IntVar[N];
    final IntVar cost;

    Model(Instance instance) {
      for (int i = 0; i < N; i++) {
        x[i] = new IntVar(store, "x" + i, 0, MAX_VALUE);
      }
      for (int[] c : instance.neq()) {
        store.impose(new XneqY(x[c[0]], x[c[1]]));
      }
      for (int[] c : instance.lt()) {
        store.impose(new XltY(x[c[0]], x[c[1]]));
      }
      cost = new IntVar(store, "cost", -1000, 1000);
      IntVar[] terms = new IntVar[N + 1];
      int[] coefficients = new int[N + 1];
      for (int i = 0; i < N; i++) {
        terms[i] = x[i];
        coefficients[i] = instance.weights()[i];
      }
      terms[N] = cost;
      coefficients[N] = -1;
      store.impose(new LinearInt(terms, coefficients, "==", 0));
    }

    RestartSearch<IntVar> restartSearch(Calculator calculator, boolean optimize) {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      SelectChoicePoint<IntVar> select = new SimpleSelect<>(x, null, new IndomainMin<>());
      return optimize
          ? new RestartSearch<>(store, search, select, calculator, cost)
          : new RestartSearch<>(store, search, select, calculator);
    }
  }

  private static List<Supplier<Calculator>> calculators() {
    // A constant limit is left out: with a limit of a few failures it never completes a proof.
    return List.of(
        () -> new LubyCalculator(1),
        () -> new LinearCalculator(1),
        () -> new GeometricCalculator(1.5, 1));
  }

  @Test
  void neverGrowsHoldsOnlyForLimitsThatStayTheSameForEver() {
    // grows() is false for a while when a geometric limit of a base just above 1 rounds to the same
    // value (1.05 and 10 at the runs 0, 2, 4, 7, 11); a search that grows the limit itself after a
    // run that made no progress must not take such a calculator for a constant one
    GeometricCalculator slow = new GeometricCalculator(1.05, 10);
    for (int run = 0; run < 40; run++) {
      assertFalse(slow.neverGrows(), "run " + run);
      slow.newLimit();
    }
    assertTrue(new ConstantCalculator(5).neverGrows());
    assertTrue(new GeometricCalculator(1.0, 5).neverGrows());
    assertTrue(new GeometricCalculator(2.0, 0).neverGrows());
    assertFalse(new LubyCalculator(1).neverGrows());
    assertTrue(new LubyCalculator(0).neverGrows());
    assertFalse(new LinearCalculator(1).neverGrows());
    assertTrue(new LinearCalculator(0).neverGrows());
  }

  @Test
  void optimumMatchesBruteForceWhenRunsEndAtTheirFailLimit() {
    // RestartSearch stopped after the first run that ended at its fail limit without a better
    // solution, and reported the last solution as the optimum.
    Random rnd = new Random(20261024);
    int improvedAfterARestart = 0;
    for (int k = 0; k < 150; k++) {
      Instance instance = Instance.random(rnd);
      Integer optimum = instance.bruteForceOptimum();
      for (Supplier<Calculator> calculator : calculators()) {
        Model model = new Model(instance);
        if (!model.store.consistency()) {
          assertNull(optimum, "root failure on a satisfiable instance " + instance);
          continue;
        }
        RestartSearch<IntVar> search = model.restartSearch(calculator.get(), true);
        boolean found = search.labeling();
        assertEquals(optimum != null, found, "satisfiability of " + instance);
        if (optimum != null) {
          assertEquals(optimum.intValue(), search.getIntCost(), "optimum of " + instance);
          if (search.restarts() > 0) {
            improvedAfterARestart++;
          }
        }
        assertFalse(search.restartsLimitReached());
      }
    }
    assertTrue(improvedAfterARestart > 100, "too few instances needed a restart");
  }

  @Test
  void satisfiabilityMatchesBruteForce() {
    Random rnd = new Random(7);
    for (int k = 0; k < 150; k++) {
      Instance instance = Instance.random(rnd);
      boolean satisfiable = instance.bruteForceOptimum() != null;
      for (Supplier<Calculator> calculator : calculators()) {
        Model model = new Model(instance);
        if (!model.store.consistency()) {
          assertFalse(satisfiable, "root failure on a satisfiable instance " + instance);
          continue;
        }
        // An unsatisfiable instance used to be reported as solved.
        assertEquals(
            satisfiable,
            model.restartSearch(calculator.get(), false).labeling(),
            "satisfiability of " + instance);
      }
    }
  }

  @Test
  void restartLimitMakesTheSearchIncomplete() {
    Random rnd = new Random(11);
    int limited = 0;
    for (int k = 0; k < 50; k++) {
      Instance instance = Instance.random(rnd);
      Model model = new Model(instance);
      if (!model.store.consistency()) {
        continue;
      }
      RestartSearch<IntVar> search = model.restartSearch(new LubyCalculator(1), true);
      search.setRestartsLimit(1);
      search.labeling();
      if (search.restartsLimitReached()) {
        limited++;
        Integer optimum = instance.bruteForceOptimum();
        assertTrue(optimum != null && search.getIntCost() >= optimum, "cost of " + instance);
      }
    }
    assertTrue(limited > 10, "too few instances reached the restart limit");
  }

  @Test
  void unproductiveRestartsDoNotImposeTheCostBoundAgain() {
    // Every restart that found no better solution imposed the same cost bound again, so the
    // store kept growing with the number of restarts.
    Random rnd = new Random(3);
    int checked = 0;
    for (int k = 0; k < 50; k++) {
      Model model = new Model(Instance.random(rnd));
      if (!model.store.consistency()) {
        continue;
      }
      int before = model.store.numberConstraints();
      int[] solutions = {0};
      RestartSearch<IntVar> search = model.restartSearch(new LubyCalculator(1), true);
      search.addReporter(
          new CustomReport(model.x) {
            @Override
            public void report() {
              solutions[0]++;
            }
          });
      search.labeling();
      if (search.restarts() > solutions[0]) {
        checked++;
        assertTrue(model.store.numberConstraints() - before <= solutions[0]);
      }
    }
    assertTrue(checked > 10, "too few instances had restarts without a better solution");
  }

  /** The number of failures of a search that is not restarted, with the given cost or none. */
  private static long failuresWithoutRestart(Instance instance, boolean optimize) {
    Model model = new Model(instance);
    model.store.consistency();
    long[] failures = {0};
    Calculator unlimited =
        new ConstantCalculator(Integer.MAX_VALUE) {
          @Override
          public void newLimit() {
            failures[0] = getNumberFails();
            super.newLimit();
          }
        };
    model.restartSearch(unlimited, optimize).labeling();
    return failures[0];
  }

  @Test
  void runThatEndsAtExactlyItsFailLimitCompletesTheSearch() {
    // A run that explored its whole tree with as many failures as the fail limit was taken as cut
    // by the limit, so a constant limit restarted the same finished search for ever.
    Random rnd = new Random(31);
    int checked = 0;
    for (int k = 0; k < 100; k++) {
      Instance instance = Instance.random(rnd);
      Integer optimum = instance.bruteForceOptimum();
      for (boolean optimize : new boolean[] {false, true}) {
        Model model = new Model(instance);
        if (!model.store.consistency()) {
          continue;
        }
        long failures = failuresWithoutRestart(instance, optimize);
        if (failures == 0 || (!optimize && optimum != null)) {
          continue;
        }
        RestartSearch<IntVar> search =
            model.restartSearch(new ConstantCalculator((int) failures), optimize);
        search.setRestartsLimit(5);
        boolean found = search.labeling();
        assertFalse(search.restartsLimitReached(), "restarted a finished search of " + instance);
        assertEquals(0, search.restarts(), "restarts of " + instance);
        assertEquals(optimum != null, found, "satisfiability of " + instance);
        if (optimize && optimum != null) {
          assertEquals(optimum.intValue(), search.getIntCost(), "optimum of " + instance);
        }
        checked++;
      }
    }
    assertTrue(checked > 50, "too few instances checked: " + checked);
  }

  @Test
  void runMayHaveAsManyFailuresAsItsLimit() {
    // A limit of zero refused the root node of every run, so the search restarted for ever
    // without exploring anything.
    Calculator calculator = new ConstantCalculator(0);
    assertTrue(calculator.executeAfterConsistency(true));
    assertFalse(calculator.executeAfterConsistency(false));
    assertFalse(calculator.pointsExhausted(), "a failed node is not cut by the limit");
    assertFalse(calculator.executeAfterConsistency(true));
    assertTrue(calculator.pointsExhausted());
    calculator.newLimit();
    assertFalse(calculator.pointsExhausted());
    assertTrue(calculator.executeAfterConsistency(true));
  }

  private static long[] limits(Calculator calculator, int n) {
    long[] limits = new long[n];
    for (int i = 0; i < n; i++) {
      limits[i] = calculator.getFailLimit();
      calculator.newLimit();
    }
    return limits;
  }

  @Test
  void geometricLimitsAreScaleTimesPowersOfTheBase() {
    // The power of the base was rounded down before it was scaled, so restart_geometric(1.5, 100)
    // gave 100, 100, 200, 300, 500 and a base of 1.1 kept the first limit for eight runs.
    assertArrayEquals(
        new long[] {100, 150, 225, 337, 506, 759}, limits(new GeometricCalculator(1.5, 100), 6));
    assertArrayEquals(
        new long[] {10, 11, 12, 13, 14, 16, 17, 19}, limits(new GeometricCalculator(1.1, 10), 8));
    long[] huge = limits(new GeometricCalculator(10, 1000), 40);
    for (int i = 1; i < huge.length; i++) {
      assertTrue(huge[i] >= huge[i - 1], "limits must not overflow: " + Arrays.toString(huge));
    }
    assertArrayEquals(new long[] {3, 3, 6, 3, 3, 6, 12, 3}, limits(new LubyCalculator(3), 8));
    assertArrayEquals(new long[] {2, 4, 6, 8}, limits(new LinearCalculator(2), 4));
    // the restart strategy printed with -d named a linear calculator constant
    assertEquals("linearCalculator(2)", new LinearCalculator(2).toString());
  }

  @Test
  void restartLimitAllowsThatManyRestarts() {
    // A limit of n allowed n + 1 restarts, and a search that proved the optimum in its last allowed
    // run was reported as stopped by the limit.
    Random rnd = new Random(41);
    int checked = 0;
    for (int k = 0; k < 50; k++) {
      Instance instance = Instance.random(rnd);
      Model unlimited = new Model(instance);
      if (!unlimited.store.consistency()) {
        continue;
      }
      RestartSearch<IntVar> reference = unlimited.restartSearch(new LubyCalculator(1), true);
      reference.labeling();
      int restarts = reference.restarts();
      if (restarts < 2) {
        continue;
      }
      checked++;

      Model enough = new Model(instance);
      enough.store.consistency();
      RestartSearch<IntVar> complete = enough.restartSearch(new LubyCalculator(1), true);
      complete.setRestartsLimit(restarts);
      complete.labeling();
      assertFalse(complete.restartsLimitReached(), "limit " + restarts + " on " + instance);
      assertEquals(restarts, complete.restarts());
      assertEquals(reference.getIntCost(), complete.getIntCost());

      Model fewer = new Model(instance);
      fewer.store.consistency();
      RestartSearch<IntVar> limited = fewer.restartSearch(new LubyCalculator(1), true);
      limited.setRestartsLimit(restarts - 1);
      limited.labeling();
      assertTrue(limited.restartsLimitReached(), "limit " + (restarts - 1) + " on " + instance);
      assertEquals(restarts - 1, limited.restarts());
    }
    assertTrue(checked > 10, "too few instances needed two restarts: " + checked);
  }

  @Test
  void relaxAndReconstructOnlyReportsImprovingSolutions() {
    // The bound on the cost was pruned only inside the first relaxed run after it was imposed, so
    // later runs reported solutions worse than the best one found.
    Random rnd = new Random(53);
    int checked = 0;
    Store.setSeed(53);
    for (int k = 0; k < 100; k++) {
      Instance instance = Instance.random(rnd);
      Integer optimum = instance.bruteForceOptimum();
      Model model = new Model(instance);
      if (optimum == null || !model.store.consistency()) {
        continue;
      }
      List<Integer> costs = new ArrayList<>();
      RestartSearch<IntVar> search = model.restartSearch(new LubyCalculator(1), true);
      search.setRelaxAndReconstruct(model.x, 60);
      search.setRestartsLimit(30);
      search.addReporter(
          new CustomReport(model.x) {
            @Override
            public void report() {
              int[] x = Arrays.stream(model.x).mapToInt(IntVar::value).toArray();
              assertTrue(instance.satisfied(x), "solution of " + instance);
              costs.add(model.cost.value());
            }
          });
      assertTrue(search.labeling(), "no solution of " + instance);
      for (int i = 1; i < costs.size(); i++) {
        assertTrue(costs.get(i) < costs.get(i - 1), "costs " + costs + " of " + instance);
      }
      assertEquals(costs.getLast().intValue(), search.getIntCost());
      assertTrue(search.getIntCost() >= optimum);
      if (costs.size() > 2) {
        checked++;
      }
    }
    Store.resetSeed();
    assertTrue(checked > 10, "too few instances improved more than twice: " + checked);
  }

  @Test
  void relaxAndReconstructStopsOnlyWhenTheSearchSpaceIsExhausted() {
    // A relaxed run that explored its whole neighbourhood ended the search as if it had explored
    // the whole search space, and without a cost the search restarted for ever.
    Random rnd = new Random(59);
    int proved = 0;
    Store.setSeed(59);
    for (int k = 0; k < 60; k++) {
      Instance instance = Instance.random(rnd);
      Integer optimum = instance.bruteForceOptimum();
      for (boolean optimize : new boolean[] {false, true}) {
        Model model = new Model(instance);
        if (!model.store.consistency()) {
          continue;
        }
        // growing limits, so that a run that fixes no variable eventually explores everything
        RestartSearch<IntVar> search =
            model.restartSearch(new GeometricCalculator(1.5, 1), optimize);
        search.setRelaxAndReconstruct(model.x, 50);
        search.setRestartsLimit(2000);
        boolean found = search.labeling();
        assertEquals(optimum != null, found, "satisfiability of " + instance);
        assertFalse(search.restartsLimitReached(), "search of " + instance + " did not stop");
        if (optimize && optimum != null) {
          // only a run that fixed no variable can stop the search
          assertEquals(optimum.intValue(), search.getIntCost(), "optimum of " + instance);
          proved++;
        }
      }
    }
    Store.resetSeed();
    assertTrue(proved > 20, "too few optimisation instances: " + proved);
  }

  @Test
  void relaxAndReconstructWithProbabilityZeroFixesNothing() {
    // A variable was fixed when a random number in 0..100 was at most the probability, so a
    // probability of 0 still fixed one variable in 101.
    Random rnd = new Random(61);
    int checked = 0;
    for (int k = 0; k < 100; k++) {
      Instance instance = Instance.random(rnd);
      Model plain = new Model(instance);
      if (instance.bruteForceOptimum() == null || !plain.store.consistency()) {
        continue;
      }
      RestartSearch<IntVar> reference = plain.restartSearch(new LubyCalculator(1), true);
      reference.labeling();
      Model relaxed = new Model(instance);
      relaxed.store.consistency();
      RestartSearch<IntVar> search = relaxed.restartSearch(new LubyCalculator(1), true);
      search.setRelaxAndReconstruct(relaxed.x, 0);
      search.labeling();
      assertEquals(reference.restarts(), search.restarts(), "restarts of " + instance);
      assertEquals(reference.getIntCost(), search.getIntCost(), "cost of " + instance);
      checked += reference.restarts() > 0 ? 1 : 0;
    }
    assertTrue(checked > 20, "too few instances restarted: " + checked);
  }

  /** A hook that runs a scripted action at each run and records the statuses it is given. */
  private static final class ScriptedHook implements RestartHook {
    final List<Integer> statuses = new ArrayList<>();
    final List<Consumer<Store>> script;
    final int completeAfter;
    int solutions;

    ScriptedHook(int completeAfter, List<Consumer<Store>> script) {
      this.completeAfter = completeAfter;
      this.script = script;
    }

    @Override
    public void restart(Store store, int status) {
      int run = statuses.size();
      statuses.add(status);
      if (run < script.size()) {
        script.get(run).accept(store);
      }
    }

    @Override
    public void solution() {
      solutions++;
    }

    @Override
    public boolean completeMarked() {
      return statuses.size() >= completeAfter;
    }
  }

  @Test
  void restartHookSeesStatusOfTheLastRunAndRestrictsRuns() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 9);
    ScriptedHook hook =
        new ScriptedHook(
            Integer.MAX_VALUE,
            List.of(
                // first run: only x = 9 is allowed, a solution
                s -> x.domain.in(s.level, x, 9, 9),
                // the bound x < 9 removes 9, so the hook fails before the search
                s -> x.domain.in(s.level, x, 9, 9)));
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    SelectChoicePoint<IntVar> select =
        new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMax<>());
    RestartSearch<IntVar> rs =
        new RestartSearch<>(store, search, select, new ConstantCalculator(100), x);
    rs.setRestartHook(hook);

    assertTrue(rs.labeling());
    // a run that explores its whole tree under the hook proves nothing; the third run finds the
    // optimum and the bound x < 0 then fails at the root
    assertEquals(List.of(RestartHook.START, RestartHook.SAT, RestartHook.UNSAT), hook.statuses);
    assertEquals(0, rs.getIntCost());
    assertEquals(10, hook.solutions);
    assertTrue(rs.complete());
  }

  @Test
  void restartHookKeepsStartUntilTheFirstSolutionAndCanEndTheSearch() {
    // three pairwise different 0/1 variables: no solution, and runs of one failure never prove it
    Store store = new Store();
    IntVar[] v = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      v[i] = new IntVar(store, "v" + i, 0, 1);
    }
    for (int i = 0; i < 3; i++) {
      for (int j = i + 1; j < 3; j++) {
        store.impose(new XneqY(v[i], v[j]));
      }
    }
    ScriptedHook hook = new ScriptedHook(4, List.of());
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    RestartSearch<IntVar> rs =
        new RestartSearch<>(
            store,
            search,
            new SimpleSelect<>(v, null, new IndomainMin<>()),
            new ConstantCalculator(1),
            v[0]);
    rs.setRestartHook(hook);

    assertFalse(rs.labeling());
    assertEquals(List.of(1, 1, 1, 1), hook.statuses);
    assertTrue(rs.complete());
    assertFalse(rs.restartsLimitReached());
  }

  @Test
  void completionSearchWithItsOwnLimitDoesNotEndTheSearch() {
    // Fz2jacop -a adds a last search that only checks that the variables left out of the search
    // can be completed, and stops at its first solution. RestartSearch took its limit of 1 as the
    // limit of the whole search and stopped after the first run, so the probe run of the linear
    // relaxation (org.jacop.fz.lpProbe) claimed bacp15 optimal at 34 (optimum 29).
    Random rnd = new Random(20261117);
    int improvedAfterARestart = 0;
    for (int k = 0; k < 100; k++) {
      Instance instance = Instance.random(rnd);
      Integer optimum = instance.bruteForceOptimum();
      Model model = new Model(instance);
      // variables outside the cost that every solution can complete
      IntVar[] z = new IntVar[N];
      for (int i = 0; i < N; i++) {
        z[i] = new IntVar(model.store, "z" + i, 0, MAX_VALUE);
        model.store.impose(new XneqY(z[i], model.x[i]));
      }
      if (!model.store.consistency()) {
        assertNull(optimum, "root failure on a satisfiable instance " + instance);
        continue;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      DepthFirstSearch<IntVar> completion = new DepthFirstSearch<>();
      completion.setPrintInfo(false);
      completion.setSelectChoicePoint(new SimpleSelect<>(z, null, new IndomainMin<>()));
      completion.getSolutionListener().searchAll(false);
      completion.getSolutionListener().recordSolutions(false);
      completion.getSolutionListener().setParentSolutionListener(search.getSolutionListener());
      search.addChildSearch(completion);
      SelectChoicePoint<IntVar> select = new SimpleSelect<>(model.x, null, new IndomainMin<>());
      RestartSearch<IntVar> rs =
          new RestartSearch<>(model.store, search, select, new LubyCalculator(1), model.cost);
      boolean found = rs.labeling();
      assertEquals(optimum != null, found, "satisfiability of " + instance);
      if (optimum != null) {
        assertEquals(optimum.intValue(), rs.getIntCost(), "optimum of " + instance);
        if (rs.restarts() > 0) {
          improvedAfterARestart++;
        }
      }
    }
    assertTrue(improvedAfterARestart > 30, "too few instances needed a restart");
  }

  @Test
  void interruptedSearchWithHookOrRelaxAndReconstructStops() {
    // Store.interrupt() (how a portfolio stops a thread) makes every run fail at its root; with a
    // hook or relax and reconstruct no exit condition held and the restarts went on for ever.
    for (boolean hook : new boolean[] {false, true}) {
      Instance instance = Instance.random(new Random(67));
      Model model = new Model(instance);
      RestartSearch<IntVar> search = model.restartSearch(new LubyCalculator(1), true);
      if (hook) {
        search.setRestartHook(new ScriptedHook(Integer.MAX_VALUE, List.of(Store::interrupt)));
      } else {
        search.setRelaxAndReconstruct(model.x, 50);
        search.addReporter(
            new CustomReport(model.x) {
              @Override
              public void report() {
                model.store.interrupt();
              }
            });
      }
      assertTimeoutPreemptively(Duration.ofSeconds(10), () -> search.labeling(), "hook " + hook);
      assertFalse(search.complete(), "hook " + hook);
    }
  }
}
