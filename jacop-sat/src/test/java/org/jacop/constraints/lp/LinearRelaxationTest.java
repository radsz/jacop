/*
 * LinearRelaxationTest.java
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

package org.jacop.constraints.lp;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.offset;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.TreeMap;
import org.jacop.api.VarMap;
import org.jacop.constraints.Alldiff;
import org.jacop.constraints.AlldifferentExceptZero;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.AndBoolSimple;
import org.jacop.constraints.BoolClause;
import org.jacop.constraints.Count;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.ElementIntegerFast;
import org.jacop.constraints.ExtensionalSupportMdd;
import org.jacop.constraints.GCC;
import org.jacop.constraints.Implies;
import org.jacop.constraints.ImpliesNot;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.Linearizations;
import org.jacop.constraints.Reified;
import org.jacop.constraints.Routes;
import org.jacop.constraints.SumBool;
import org.jacop.constraints.TableCliques;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XgteqC;
import org.jacop.constraints.XlteqC;
import org.jacop.constraints.XneqC;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.cumulative.Cumulative;
import org.jacop.constraints.regular.Regular;
import org.jacop.constraints.table.Table;
import org.jacop.core.FailException;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.jasat.cdcl.CdclSolver;
import org.jacop.jasat.lcg.LcgSolver;
import org.jacop.lcg.LinearForm;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMin;
import org.jacop.search.InputOrderSelect;
import org.jacop.search.LpGuidedSelect;
import org.jacop.search.Search;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.SimpleSelect;
import org.jacop.search.SimpleSolutionListener;
import org.jacop.util.fsm.Fsm;
import org.jacop.util.fsm.FsmState;
import org.jacop.util.fsm.FsmTransition;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

/**
 * Tests the linear relaxation propagator against search without it on random small models of linear
 * constraints (with an alldiff now and then): it must keep every solution and the optimum, and
 * under lazy clause generation, with the explanation checker on, it must agree with depth-first
 * search. The number of models is set by {@code lp.test.runs} (default 1500).
 */
class LinearRelaxationTest {

  private static final int RUNS = Integer.getInteger("lp.test.runs", 1500);

  /** A random model; built again from the same seed for each solver. */
  private static final class Model {
    final Store store = new Store();
    final IntVar[] x;
    final List<LinearForm> rows = new ArrayList<>();
    IntVar objective;
    boolean maximize;
    LinearRelaxation.Simplex simplex = LinearRelaxation.Simplex.DENSE;

    Model(long seed) {
      this(seed, true);
    }

    // with linear false the rows are left to the relaxation alone
    Model(long seed, boolean linear) {
      Random rnd = new Random(seed);
      int n = 4 + rnd.nextInt(3);
      x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i, -2 - rnd.nextInt(2), 2 + rnd.nextInt(3));
        if (rnd.nextInt(3) == 0) {
          x[i].domain.subtractAdapt(x[i].min() + 1 + rnd.nextInt(x[i].max() - x[i].min() - 1));
          x[i].refreshBounds();
        }
      }
      String[] relations = {"==", "<=", ">=", "<", ">", "!="};
      int m = 2 + rnd.nextInt(4);
      for (int r = 0; r < m; r++) {
        int k = 2 + rnd.nextInt(n - 1);
        List<IntVar> pool = new ArrayList<>(List.of(x));
        IntVar[] vars = new IntVar[k];
        int[] w = new int[k];
        long[] lw = new long[k];
        for (int i = 0; i < k; i++) {
          vars[i] = pool.remove(rnd.nextInt(pool.size()));
          w[i] = rnd.nextInt(9) - 4;
          if (w[i] == 0) {
            w[i] = 1;
          }
          lw[i] = w[i];
        }
        String rel = relations[rnd.nextInt(relations.length)];
        int c = rnd.nextInt(9) - 4;
        if (linear) {
          store.impose(new LinearInt(vars, w, rel, c));
        }
        int form =
            switch (rel) {
              case "==" -> LinearForm.EQ;
              case "<=", "<" -> LinearForm.LE;
              case ">=", ">" -> LinearForm.GE;
              default -> LinearForm.NE;
            };
        long rhs = rel.equals("<") ? c - 1 : rel.equals(">") ? c + 1 : c;
        rows.add(new LinearForm(vars, lw, rhs, form));
      }
      if (rnd.nextInt(4) == 0) {
        store.impose(new Alldiff(new IntVar[] {x[0], x[1], x[2]}));
      }
      if (rnd.nextBoolean()) {
        objective = new IntVar(store, "obj", -60, 60);
        IntVar[] vars = new IntVar[n + 1];
        int[] w = new int[n + 1];
        long[] lw = new long[n + 1];
        for (int i = 0; i < n; i++) {
          vars[i] = x[i];
          w[i] = rnd.nextInt(7) - 3;
          lw[i] = w[i];
        }
        vars[n] = objective;
        w[n] = -1;
        lw[n] = -1;
        if (linear) {
          store.impose(new LinearInt(vars, w, "==", 0));
        }
        rows.add(new LinearForm(vars, lw, 0, LinearForm.EQ));
        maximize = rnd.nextBoolean();
      }
    }

    LinearRelaxation relaxation() {
      LinearRelaxation r = new LinearRelaxation(rows, objective, maximize, simplex);
      store.impose(r);
      return r;
    }

    // the variable minimized: the objective, or its negation for maximization
    IntVar cost() {
      if (!maximize) {
        return objective;
      }
      IntVar negated = new IntVar(store, "neg", -60, 60);
      store.impose(new LinearInt(new IntVar[] {objective, negated}, new int[] {1, 1}, "==", 0));
      return negated;
    }
  }

  // the number of solutions of x, or 1 and the optimum, by depth-first search; Long.MIN_VALUE as
  // the second entry without a solution
  private static long[] search(Model model) {
    IntVar cost = model.objective == null ? null : model.cost();
    if (!model.store.consistency()) {
      return new long[] {0, Long.MIN_VALUE};
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    SimpleSelect<IntVar> select = new SimpleSelect<>(model.x, null, new IndomainMin<>());
    if (cost == null) {
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      search.labeling(model.store, select);
      int solutions = search.getSolutionListener().solutionsNo();
      return new long[] {solutions, solutions > 0 ? 0 : Long.MIN_VALUE};
    }
    boolean found = search.labeling(model.store, select, cost);
    return new long[] {found ? 1 : 0, found ? search.getCostValue() : Long.MIN_VALUE};
  }

  @ParameterizedTest
  @EnumSource(LinearRelaxation.Simplex.class)
  void keepsSolutionsAndOptima(LinearRelaxation.Simplex simplex) {
    long pruned = 0;
    long failures = 0;
    long cuts = 0;
    for (int run = 0; run < RUNS; run++) {
      long[] expected = search(new Model(run));
      Model model = new Model(run);
      model.simplex = simplex;
      LinearRelaxation r = model.relaxation();
      long[] actual = search(model);
      assertThat(actual).as("seed %d", run).isEqualTo(expected);
      pruned += r.prunings;
      failures += r.failures;
      cuts += r.cuts;
    }
    assertThat(pruned).isPositive();
    assertThat(failures).isPositive();
    assertThat(cuts).isPositive();
  }

  /**
   * Branch and bound in one depth-first search never returns to the level of the first solve, the
   * level of the initial propagation: the root reduced costs are still propagated in search, once
   * per bound of the cost on a branch and again after a backtrack, and keep the optima.
   */
  @ParameterizedTest
  @EnumSource(LinearRelaxation.Simplex.class)
  void propagatesRootReducedCostsInSearch(LinearRelaxation.Simplex simplex) {
    long rootPruned = 0;
    for (int run = 0; run < RUNS; run++) {
      long[] expected = search(new Model(run));
      Model model = new Model(run);
      model.simplex = simplex;
      LinearRelaxation r = model.relaxation();
      long[] actual = search(model);
      assertThat(actual).as("seed %d", run).isEqualTo(expected);
      rootPruned += r.rootPrunings;
    }
    assertThat(rootPruned).isPositive();
  }

  /**
   * The statistics by source ({@code org.jacop.lp.sourceStats}) keep the optima, count the given
   * rows (named by constraint class when the relaxation is built from a store) and the cuts by
   * their separator, and are absent when off.
   */
  @Test
  void reportsRowsBySource() {
    boolean before = LpSources.on;
    LpSources.on = true;
    try {
      java.util.Set<String> seen = new java.util.HashSet<>();
      for (int run = 0; run < RUNS; run++) {
        long[] expected = search(new Model(run));
        Model model = new Model(run);
        LinearRelaxation r = model.relaxation();
        long[] actual = search(model);
        assertThat(actual).as("seed %d", run).isEqualTo(expected);
        String report = r.sourceReport();
        assertThat(report).isNotNull();
        for (String line : report.split("\n")) {
          if (!line.isEmpty()) {
            assertThat(line.split(" ")).as(line).hasSize(12);
            seen.add(line.substring(0, line.indexOf(' ')));
          }
        }
      }
      assertThat(seen).contains("row");
      assertThat(seen).anyMatch(s -> s.equals("gomory") || s.equals("mir"));
    } finally {
      LpSources.on = before;
    }
    assertThat(new Model(0).relaxation().sourceReport()).isNull();
  }

  /**
   * Restarts: each solution found tightens the bound of the cost at the root level, where the
   * relaxation propagates its root reduced costs and solves again with new cut rounds; whatever it
   * deduces there must keep the optimum.
   */
  @ParameterizedTest
  @EnumSource(LinearRelaxation.Simplex.class)
  void keepsTheOptimumOverRestarts(LinearRelaxation.Simplex simplex) {
    boolean was = LinearRelaxation.restartSolvesOn;
    try {
      LinearRelaxation.restartSolvesOn = false;
      assertThat(restarts(simplex)[1]).isPositive();
      LinearRelaxation.restartSolvesOn = true;
      long[] counts = restarts(simplex);
      assertThat(counts[0]).isPositive();
      assertThat(counts[1]).isPositive();
    } finally {
      LinearRelaxation.restartSolvesOn = was;
    }
  }

  /**
   * The cut rounds of the restart solves over the bounds of the root level at that restart
   * (org.jacop.lp.restartBounds) keep the optimum of every model, as depth-first search finds it.
   */
  @ParameterizedTest
  @EnumSource(LinearRelaxation.Simplex.class)
  void keepsTheOptimumWithCutsOverTheRestartBounds(LinearRelaxation.Simplex simplex) {
    boolean was = LinearRelaxation.restartSolvesOn;
    boolean bounds = LinearRelaxation.restartBoundsOn;
    try {
      LinearRelaxation.restartSolvesOn = true;
      LinearRelaxation.restartBoundsOn = true;
      assertThat(restarts(simplex)[0]).isPositive();
    } finally {
      LinearRelaxation.restartSolvesOn = was;
      LinearRelaxation.restartBoundsOn = bounds;
    }
  }

  /**
   * Root re-cuts (org.jacop.lp.rootRecut): the restart solves also run when the bounds of the root
   * level changed without a better bound of the cost, and at the root of a search that starts a
   * level above the first solve (LinearRelaxation.searchRoot); they keep the optimum of every
   * model, as depth-first search finds it.
   */
  @ParameterizedTest
  @EnumSource(LinearRelaxation.Simplex.class)
  void keepsTheOptimumWithRootRecuts(LinearRelaxation.Simplex simplex) {
    boolean was = LinearRelaxation.restartSolvesOn;
    boolean bounds = LinearRelaxation.restartBoundsOn;
    boolean recut = LinearRelaxation.rootRecutOn;
    try {
      LinearRelaxation.restartSolvesOn = true;
      LinearRelaxation.restartBoundsOn = true;
      LinearRelaxation.rootRecutOn = true;
      long solves = 0;
      long recuts = 0;
      for (int run = 0; run < RUNS; run++) {
        for (boolean above : new boolean[] {false, true}) {
          LinearRelaxation r = restarts(run, simplex, above);
          if (r != null) {
            solves += r.restartSolves;
            recuts += r.rootRecuts;
          }
        }
      }
      assertThat(solves).isPositive();
      assertThat(recuts).isPositive();
    } finally {
      LinearRelaxation.restartSolvesOn = was;
      LinearRelaxation.restartBoundsOn = bounds;
      LinearRelaxation.rootRecutOn = recut;
    }
  }

  // solves each model with restarts after each solution; returns the restart solves and the root
  // reduced-cost prunings
  private static long[] restarts(LinearRelaxation.Simplex simplex) {
    long restarts = 0;
    long rootPruned = 0;
    for (int run = 0; run < RUNS; run++) {
      LinearRelaxation r = restarts(run, simplex);
      if (r != null) {
        restarts += r.restartSolves;
        rootPruned += r.rootPrunings;
      }
    }
    return new long[] {restarts, rootPruned};
  }

  // the restarts of one model, checked against depth-first search; its relaxation, or null without
  // an objective
  private static LinearRelaxation restarts(long run, LinearRelaxation.Simplex simplex) {
    return restarts(run, simplex, false);
  }

  // the same; with above, the search starts a level above the first solve, which it gives the
  // relaxation as its root level, as free search does
  private static LinearRelaxation restarts(
      long run, LinearRelaxation.Simplex simplex, boolean above) {
    long[] expected = search(new Model(run));
    Model model = new Model(run);
    if (model.objective == null) {
      return null;
    }
    model.simplex = simplex;
    LinearRelaxation r = model.relaxation();
    IntVar cost = model.cost();
    IntVar[] vars = Arrays.copyOf(model.x, model.x.length + 1);
    vars[model.x.length] = cost;
    long best = Long.MIN_VALUE;
    if (above && model.store.consistency()) {
      model.store.setLevel(model.store.level + 1);
      r.searchRoot(model.store.level);
    }
    while (model.store.consistency()) {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.setAssignSolution(false);
      search.getSolutionListener().recordSolutions(true);
      if (!search.labeling(model.store, new SimpleSelect<>(vars, null, new IndomainMin<>()))) {
        break;
      }
      best = search.getSolution()[model.x.length].valueEnumeration().nextElement();
      if (best == cost.min()) {
        break;
      }
      // a restart: the bound of the cost tightens at the root level
      cost.domain.inMax(model.store.level, cost, (int) best - 1);
    }
    assertThat(new long[] {best == Long.MIN_VALUE ? 0 : 1, best})
        .as("seed %d", run)
        .isEqualTo(expected);
    return r;
  }

  /**
   * The time of the solves so far, which the fixed-first check of free search reads from another
   * thread to give LCG back the LP's share of its window, is 0 before the first solve and the time
   * of the solves between them (steelmillslab bench_19_6: the first solve, with its trial of the
   * extra rows, filled LCG's whole window and LCG gave way).
   */
  @Test
  void solveTimeSoFarCountsTheSolvesDone() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar y = new IntVar(store, "y", 0, 10);
    IntVar obj = new IntVar(store, "obj", 0, 100);
    store.impose(new LinearInt(new IntVar[] {x, y}, new int[] {1, 1}, ">=", 3));
    store.impose(new LinearInt(new IntVar[] {x, y, obj}, new int[] {1, 2, -1}, "==", 0));
    LinearRelaxation lp =
        LinearRelaxation.ofModel(store, obj, false, LinearRelaxation.Simplex.DENSE);
    store.impose(lp);
    assertThat(lp.solveNanosSoFar()).isZero();
    assertThat(store.consistency()).isTrue();
    assertThat(lp.solveNanos).isPositive();
    assertThat(lp.solveNanosSoFar()).isEqualTo(lp.solveNanos);
    assertThat(obj.min()).isEqualTo(3);
  }

  /**
   * A combination at the long minimum keeps its sign when negated: the multiplier -2^40 of a cut
   * with the weight 2^23 gave -2^63, whose negation is itself, so the lower inequality of the root
   * reduced costs held that weight with the wrong sign. At a restart it removed the optimum (-9
   * instead of -12), and under lazy clause generation it was the reason of x5 >= 1 from obj >= 7
   * although x5 = -2, obj = 8 is a solution (seed 94 of the tests rotated by 18).
   */
  @Test
  void aLowerInequalityAtTheLongMinimumIsNotNegated() {
    boolean was = LinearRelaxation.restartSolvesOn;
    try {
      for (boolean on : new boolean[] {false, true}) {
        LinearRelaxation.restartSolvesOn = on;
        restarts(18_000_148L, LinearRelaxation.Simplex.DENSE);
      }
    } finally {
      LinearRelaxation.restartSolvesOn = was;
    }
    lazyClauseGeneration(18_000_148L, new TreeMap<>(), LinearRelaxation.Simplex.DENSE);
  }

  /**
   * Tank allocation (XCSP 2025 TankAllocation1-0000, optimum 1619): each tank holds one cargo or
   * stays empty, each cargo needs tanks of at least its volume, and the objective is the capacity
   * left empty. The LP bound is 1799; the cut rows' slacks have no cost, and the dual simplex used
   * to stall on them (pivots of zero length up to the round's pivot limit), which ended the cut
   * rounds at 1768.5. With the slack costs shifted no round stops at its pivot limit, the bound
   * passes 1730, and the integer certificate gives the objective the bound of the LP.
   */
  @Test
  void cutRoundsOnTankAllocationDoNotStall() {
    int[] capacity = {
      813, 814, 430, 650, 557, 431, 719, 930, 916, 828, 756, 574, 681, 429, 343, 889, 589, 412, 274,
      837, 691, 997, 946, 612, 762
    };
    int[] volume = {1861, 2262, 256, 0, 0, 1046, 0, 717, 603, 807, 717, 555, 1672, 1606, 2979};
    int[][] forbidden = {
      {13},
      {},
      {3, 8, 10, 11, 13},
      {0, 2, 5},
      {9, 13},
      {13},
      {9, 11, 14},
      {0, 4, 12},
      {1, 5, 14},
      {5, 6, 8},
      {0, 4, 7},
      {0, 9, 13},
      {0, 3, 4, 10, 12},
      {2},
      {3, 8, 12},
      {0, 13},
      {0, 6, 8, 10},
      {0, 3, 7, 8, 14},
      {3, 6, 12, 13},
      {5, 9},
      {3, 4, 11},
      {6, 8},
      {1, 3, 5, 9},
      {0, 5, 9, 12},
      {1, 8, 10, 11}
    };
    Store store = new Store();
    int tanks = capacity.length;
    int cargoes = volume.length;
    IntVar[][] holds = new IntVar[tanks][cargoes];
    IntVar[] empty = new IntVar[tanks];
    List<LinearForm> rows = new ArrayList<>();
    int total = Arrays.stream(capacity).sum();
    IntVar free = new IntVar(store, "free", 0, total);
    IntVar[] objective = new IntVar[tanks + 1];
    long[] objectiveWeights = new long[tanks + 1];
    for (int t = 0; t < tanks; t++) {
      List<IntVar> one = new ArrayList<>();
      for (int c = 0; c < cargoes; c++) {
        int cargo = c;
        if (Arrays.stream(forbidden[t]).noneMatch(f -> f == cargo)) {
          holds[t][c] = new IntVar(store, "h" + t + "_" + c, 0, 1);
          one.add(holds[t][c]);
        }
      }
      empty[t] = new IntVar(store, "e" + t, 0, 1);
      one.add(empty[t]);
      long[] ones = new long[one.size()];
      Arrays.fill(ones, 1);
      rows.add(new LinearForm(one.toArray(new IntVar[0]), ones, 1, LinearForm.EQ));
      objective[t] = empty[t];
      objectiveWeights[t] = capacity[t];
    }
    for (int c = 0; c < cargoes; c++) {
      List<IntVar> vs = new ArrayList<>();
      List<Long> ws = new ArrayList<>();
      for (int t = 0; t < tanks; t++) {
        if (holds[t][c] != null) {
          vs.add(holds[t][c]);
          ws.add((long) -capacity[t]);
        }
      }
      rows.add(
          new LinearForm(
              vs.toArray(new IntVar[0]),
              ws.stream().mapToLong(Long::longValue).toArray(),
              -volume[c],
              LinearForm.LE));
    }
    objective[tanks] = free;
    objectiveWeights[tanks] = -1;
    rows.add(new LinearForm(objective, objectiveWeights, 0, LinearForm.EQ));
    LinearRelaxation r = new LinearRelaxation(rows, free, true);
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    String seen =
        "root "
            + r.rootBound
            + " cut "
            + r.cutBound
            + " max "
            + free.max()
            + " cuts "
            + r.cuts
            + " limits "
            + r.cutLimits;
    assertThat(r.rootBound).as(seen).isCloseTo(1799, offset(1e-6));
    assertThat(r.cutLimits).as(seen).isZero();
    assertThat(r.cutBound).as(seen).isLessThan(1730).isGreaterThanOrEqualTo(1619);
    // the integer certificate of the duals gives the objective the bound of the LP
    assertThat((double) free.max()).as(seen).isLessThanOrEqualTo(Math.ceil(r.cutBound - 1e-6));
  }

  @Test
  void gomoryCutsOverTheSlacksKeepTheOptimum() {
    int stronger = 0;
    int weaker = 0;
    for (int run = 0; run < RUNS; run++) {
      Model probe = new Model(run);
      if (probe.objective == null) {
        continue;
      }
      long[] expected = search(probe);
      if (expected[0] == 0) {
        continue;
      }
      double[] bound = new double[2];
      for (int k = 0; k < 2; k++) {
        Model model = new Model(run);
        LinearRelaxation r = new LinearRelaxation(model.rows, model.objective, model.maximize);
        r.setSlackGomory(k == 1);
        model.store.impose(r);
        if (!model.store.consistency()) {
          bound[k] = Double.NaN;
          continue;
        }
        bound[k] = r.cutBound;
        // the optimum of the cost minimized: the objective, or its negation
        double optimum = model.maximize ? -expected[1] : expected[1];
        if (!Double.isNaN(bound[k])) {
          assertThat(model.maximize ? bound[k] : bound[k])
              .as("seed %d slack %b", run, k == 1)
              .satisfies(
                  b ->
                      assertThat(model.maximize ? b >= optimum - 1e-6 : b <= optimum + 1e-6)
                          .as("bound %s optimum %s", b, optimum)
                          .isTrue());
        }
      }
      if (!Double.isNaN(bound[0]) && !Double.isNaN(bound[1])) {
        double gain = probe.maximize ? bound[0] - bound[1] : bound[1] - bound[0];
        stronger += gain > 1e-6 ? 1 : 0;
        weaker += gain < -1e-6 ? 1 : 0;
      }
    }
    assertThat(stronger).as("stronger %d weaker %d", stronger, weaker).isGreaterThan(weaker);
  }

  /**
   * Root cut rounds that leave the bound unchanged (a dual degenerate optimum) no longer end the
   * rounds: the next round goes on from the new basis. The optimum stays, the bound stays below it,
   * the rounds past a stall raise the bound on some models, and a run of stalled rounds that never
   * moves the bound leaves no cut of it behind.
   */
  @Test
  void cutRoundsPastStalledRoundsKeepTheOptimum() {
    int stalled = 0;
    int recovered = 0;
    int stronger = 0;
    int weaker = 0;
    for (int run = 0; run < RUNS; run++) {
      Model probe = new Model(run);
      if (probe.objective == null) {
        continue;
      }
      long[] expected = search(probe);
      double[] bound = new double[2];
      for (int k = 0; k < 2; k++) {
        Model model = new Model(run);
        LinearRelaxation r = new LinearRelaxation(model.rows, model.objective, model.maximize);
        r.setCutStalls(k == 0 ? 0 : 2);
        model.store.impose(r);
        long[] actual = search(model);
        assertThat(actual).as("seed %d stalls %d", run, 2 * k).isEqualTo(expected);
        bound[k] = r.calls == 0 ? Double.NaN : r.cutBound;
        if (Double.isNaN(bound[k])) {
          continue;
        }
        double sign = model.maximize ? -1 : 1;
        if (expected[0] == 1) {
          double optimum = (double) (model.maximize ? -expected[1] : expected[1]);
          assertThat(sign * bound[k]).as("seed %d", run).isLessThanOrEqualTo(sign * optimum + 1e-6);
        }
        if (k == 0) {
          assertThat(r.cutStalls).as("seed %d", run).isZero();
        } else {
          stalled += r.cutStalls > 0 ? 1 : 0;
          recovered += r.cutStallsRecovered > 0 ? 1 : 0;
        }
      }
      if (!Double.isNaN(bound[0]) && !Double.isNaN(bound[1])) {
        double gain = probe.maximize ? bound[0] - bound[1] : bound[1] - bound[0];
        stronger += gain > 1e-6 ? 1 : 0;
        weaker += gain < -1e-6 ? 1 : 0;
      }
    }
    String seen =
        "stalled "
            + stalled
            + " recovered "
            + recovered
            + " stronger "
            + stronger
            + " weaker "
            + weaker;
    System.out.println("cut stalls: " + seen);
    assertThat(stalled).as(seen).isPositive();
    assertThat(stronger).as(seen).isGreaterThanOrEqualTo(weaker);
  }

  /**
   * With the dense tableau at its size cap, the cut rounds move the rows to the sparse simplex of
   * JaLP; the cuts made there keep the optimum, and the move is undone when they do not raise the
   * bound of the integer objective.
   */
  @Test
  void cutsOnJalpAboveTheTableauCapKeepTheOptimum() {
    int moved = 0;
    int back = 0;
    for (int run = 0; run < RUNS / 3; run++) {
      Model probe = new Model(run);
      if (probe.objective == null) {
        continue;
      }
      long[] expected = search(probe);
      Model model = new Model(run);
      LinearRelaxation r = new LinearRelaxation(model.rows, model.objective, model.maximize);
      r.setTableauCap(1);
      model.store.impose(r);
      long[] actual = search(model);
      assertThat(actual).as("seed %d", run).isEqualTo(expected);
      if (r.calls == 0 || Double.isNaN(r.cutBound)) {
        continue;
      }
      // the bound is of the objective: below its optimum when minimizing, above when maximizing
      double sign = model.maximize ? -1 : 1;
      if (expected[0] == 1) {
        double optimum = model.maximize ? -expected[1] : expected[1];
        assertThat(sign * r.cutBound).as("seed %d", run).isLessThanOrEqualTo(sign * optimum + 1e-6);
      }
      if (r.sparseCuts) {
        moved++;
        assertThat(r.cuts).as("seed %d", run).isPositive();
        assertThat(Math.ceil(sign * r.cutBound - 1e-6))
            .as("seed %d", run)
            .isGreaterThan(Math.ceil(sign * r.rootBound - 1e-6));
      } else if (r.cuts == 0 && sign * r.cutBound > sign * r.rootBound + 1e-6) {
        back++;
      }
    }
    assertThat(moved).as("moved %d back %d", moved, back).isPositive();
  }

  /**
   * The cuts from Gomory rows with multipliers at the default scale (2^36) and at the old one
   * (2^20) keep the optimum. On these small models the two scales are about even (300 runs: 4
   * stronger, 4 weaker); the finer scale pays off when cuts with large weights are rows of a later
   * round (hoist, racp in the MiniZinc Challenge), which the benchmarks show.
   */
  @Test
  void finerGomoryMultipliersKeepTheOptimum() {
    int stronger = 0;
    int weaker = 0;
    for (int run = 0; run < RUNS; run++) {
      Model probe = new Model(run);
      if (probe.objective == null) {
        continue;
      }
      long[] expected = search(probe);
      if (expected[0] == 0) {
        continue;
      }
      // the bound is of the objective: below its optimum when minimizing, above when maximizing
      double sign = probe.maximize ? -1 : 1;
      double optimum = probe.maximize ? -expected[1] : expected[1];
      double[] bound = new double[2];
      for (int k = 0; k < 2; k++) {
        Model model = new Model(run);
        LinearRelaxation r = new LinearRelaxation(model.rows, model.objective, model.maximize);
        r.setGomoryScale(k == 0 ? 1L << 20 : 1L << 36);
        model.store.impose(r);
        assertThat(model.store.consistency()).as("seed %d", run).isTrue();
        bound[k] = sign * r.cutBound;
        if (!Double.isNaN(bound[k])) {
          assertThat(bound[k])
              .as("seed %d scale %d", run, k)
              .isLessThanOrEqualTo(sign * optimum + 1e-6);
        }
      }
      if (!Double.isNaN(bound[0]) && !Double.isNaN(bound[1])) {
        stronger += bound[1] > bound[0] + 1e-6 ? 1 : 0;
        weaker += bound[1] < bound[0] - 1e-6 ? 1 : 0;
      }
    }
    assertThat(stronger + weaker).as("stronger %d weaker %d", stronger, weaker).isPositive();
  }

  @Test
  void aloneAcceptsOnlyAssignmentsThatKeepTheRows() {
    for (int run = 0; run < RUNS / 5; run++) {
      Model model = new Model(run, false);
      model.relaxation();
      IntVar[] vars = model.x;
      if (model.objective != null) {
        vars = Arrays.copyOf(model.x, model.x.length + 1);
        vars[model.x.length] = model.objective;
      }
      List<String> broken = new ArrayList<>();
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.setSolutionListener(
          new SimpleSolutionListener<>() {
            @Override
            public boolean executeAfterSolution(
                Search<IntVar> s, SelectChoicePoint<IntVar> select) {
              for (LinearForm f : model.rows) {
                // rows with != and rows over fewer than two variables are left out of the
                // relaxation
                if (f.relation() != LinearForm.NE && nonzeroColumns(f) >= 2 && !holds(f)) {
                  broken.add(f.toString());
                }
              }
              return super.executeAfterSolution(s, select);
            }
          });
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      if (model.store.consistency()) {
        search.labeling(model.store, new SimpleSelect<>(vars, null, new IndomainMin<>()));
      }
      assertThat(broken).as("seed %d", run).isEmpty();
    }
  }

  /**
   * Rows with fewer than two nonzero weights are left out of the relaxation, as its constructors
   * document: the model's own constraints enforce them. Seed rotation drew an objective row whose
   * weights were all 0, so the row was {@code -obj = 0} and the relaxation alone accepted obj = -5.
   */
  @Test
  void leavesOutRowsWithFewerThanTwoNonzeroWeights() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -2, 2);
    IntVar y = new IntVar(store, "y", -2, 2);
    IntVar obj = new IntVar(store, "obj", -5, 5);
    LinearForm unary =
        new LinearForm(new IntVar[] {x, y, obj}, new long[] {0, 0, -1}, 0, LinearForm.EQ);
    LinearForm binary = new LinearForm(new IntVar[] {x, y}, new long[] {1, 1}, 1, LinearForm.GE);
    assertThat(nonzeroColumns(unary)).isEqualTo(1);
    store.impose(new LinearRelaxation(List.of(unary, binary), null, false));
    store.setLevel(1);
    store.impose(new XeqC(obj, -5));
    assertThat(store.consistency()).as("the unary row is left out").isTrue();
    store.removeLevel(1);
    store.setLevel(1);
    store.impose(new XeqC(x, -2));
    store.impose(new XeqC(y, -2));
    assertThat(store.consistency()).as("the binary row is kept").isFalse();
  }

  private static int nonzeroColumns(LinearForm f) {
    Map<IntVar, Long> merged = new HashMap<>();
    for (int k = 0; k < f.vars().length; k++) {
      merged.merge(f.vars()[k], f.weights()[k], Long::sum);
    }
    merged.values().removeIf(w -> w == 0);
    return merged.size();
  }

  private static boolean holds(LinearForm f) {
    long sum = 0;
    for (int k = 0; k < f.vars().length; k++) {
      sum += f.weights()[k] * f.vars()[k].value();
    }
    return switch (f.relation()) {
      case LinearForm.LE -> sum <= f.c();
      case LinearForm.GE -> sum >= f.c();
      default -> sum == f.c();
    };
  }

  /**
   * The relaxation's own pruning fixes every variable to an assignment that breaks a row; the
   * explanation checker, which copies the relaxation alone, found that assignment.
   */
  // seed 14768 under lazy clause generation, with the last row a cut the root found: the duals
  // made a combination with weights near 2^60, whose slack overflowed a long and failed a node with
  // a solution
  @Test
  void keepsASolutionWhenTheSlackOfACombinationOverflows() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -3, 2);
    IntVar x1 = new IntVar(store, "x1", -3, 2);
    IntVar x2 = new IntVar(store, "x2", -2, 4);
    IntVar x3 = new IntVar(store, "x3", -3, 2);
    IntVar x4 = new IntVar(store, "x4", -3, -3);
    x4.addDom(-1, 2);
    IntVar x5 = new IntVar(store, "x5", -3, 1);
    x5.addDom(3, 4);
    IntVar obj = new IntVar(store, "obj", -25, 27);
    List<LinearForm> rows =
        List.of(
            new LinearForm(new IntVar[] {x1, x2, x5, x3}, new long[] {-3, 3, 4, 1}, 1, 1),
            new LinearForm(new IntVar[] {x5, x1, x2, x3}, new long[] {1, 1, 1, 2}, -1, 1),
            new LinearForm(
                new IntVar[] {x0, x1, x2, x3, x4, x5, obj},
                new long[] {0, 1, 1, -1, -3, -3, -1},
                0,
                2),
            new LinearForm(
                new IntVar[] {obj, x2, x4},
                new long[] {39254654638L, -78509047132L, 58881981957L},
                333665612999L,
                0));
    store.impose(new LinearRelaxation(rows, obj, true));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    obj.domain.in(1, obj, -7, -7);
    x2.domain.inMax(1, x2, 0);
    // x = (-3, -3, -2, 2, -3, 3), obj = -7 meets every row
    assertThat(store.consistency()).isTrue();
    assertThat(x2.min()).isLessThanOrEqualTo(-2);
  }

  /**
   * The dense simplex is asked for, but a relaxation of 100 rows or more is solved by the sparse
   * one, and so is one over the dense size cap, which before got no relaxation at all
   * (roster-shifts-bool, physician-scheduling and table-layout of the Challenge had no LP).
   */
  @Test
  void choosesTheSparseSimplexForLargeRelaxations() {
    assertThat(chain(5).simplex()).isEqualTo(LinearRelaxation.Simplex.DENSE);
    assertThat(chain(150).simplex()).isEqualTo(LinearRelaxation.Simplex.SPARSE);
    // 2,000 rows over 2,001 columns: a dense tableau of 8 million entries, over its cap of 4
    LinearRelaxation large = chain(2000);
    assertThat(large).isNotNull();
    assertThat(large.simplex()).isEqualTo(LinearRelaxation.Simplex.SPARSE);
    assertThat(large.rows()).isEqualTo(2000);
  }

  /**
   * The sparse relaxation over the dense cap proves the bound: x_i + x_(i+1) >= 1 sums to 1,000.
   */
  @Test
  void boundsTheObjectiveOverTheDenseCap() {
    Store store = new Store();
    int n = 2000;
    IntVar[] x = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    for (int i = 0; i + 1 < n; i += 2) {
      store.impose(new LinearInt(new IntVar[] {x[i], x[i + 1]}, new int[] {1, 1}, ">=", 1));
    }
    IntVar cost = new IntVar(store, "cost", 0, n);
    IntVar[] all = Arrays.copyOf(x, n + 1);
    all[n] = cost;
    int[] w = new int[n + 1];
    Arrays.fill(w, 1);
    w[n] = -1;
    store.impose(new LinearInt(all, w, "==", 0));
    LinearRelaxation r = LinearRelaxation.of(store, cost, false);
    assertThat(r).isNotNull();
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    assertThat(cost.min()).isEqualTo(n / 2);
  }

  @Test
  void rowSourcesAreDroppedAtImposeWithoutTheirStatistics() throws Exception {
    // The source of each row is read only by the LP source statistics. Kept always, it held a
    // string for each of the 210,000 rows of rcpsp_max psp_ubo500_33.
    Field formSource = LinearRelaxation.class.getDeclaredField("formSource");
    formSource.setAccessible(true);
    boolean previous = LpSources.on;
    try {
      for (boolean on : new boolean[] {false, true}) {
        LpSources.on = on;
        Store store = new Store();
        IntVar x = new IntVar(store, "x", 0, 4);
        IntVar y = new IntVar(store, "y", 0, 4);
        IntVar cost = new IntVar(store, "cost", 0, 8);
        store.impose(new LinearInt(new IntVar[] {x, y}, new int[] {1, 1}, ">=", 3));
        store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {1, 2, -1}, "==", 0));
        LinearRelaxation r = LinearRelaxation.of(store, cost, false);
        assertThat(r).isNotNull();
        assertThat((Map<?, ?>) formSource.get(r)).as("before impose, statistics %b", on).hasSize(2);
        store.impose(r);
        assertThat(store.consistency()).isTrue();
        assertThat((Map<?, ?>) formSource.get(r)).as("statistics %b", on).hasSize(on ? 2 : 0);
        assertThat(cost.min()).isEqualTo(3);
      }
    } finally {
      LpSources.on = previous;
    }
  }

  // shifts that overlap pairwise: the pair rows x_i + x_j <= 1 allow half of each set of shifts
  // that
  // share a time in the LP, the clique rows of those sets 1 (the graph of intervals is perfect, so
  // the bound is the optimum); some pairs are stated over a fixed variable, x_i + x_j - one <= 0,
  // and some over a negated literal, x_i - y <= 0 with y = 1 - x_j
  @Test
  void mergesThePairsOfConflictingShiftsIntoCliques() {
    int[][] shifts = {{0, 4}, {1, 5}, {2, 6}, {3, 8}, {5, 9}, {6, 10}, {7, 12}, {9, 13}, {11, 14}};
    int[] value = {3, 2, 4, 5, 2, 3, 4, 2, 3};
    Store store = new Store();
    int n = shifts.length;
    IntVar[] x = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    IntVar one = new IntVar(store, "one", 1, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    store.impose(new LinearInt(new IntVar[] {x[8], y}, new int[] {1, 1}, "==", 1));
    int pairs = 0;
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        if (shifts[i][0] < shifts[j][1] && shifts[j][0] < shifts[i][1]) {
          IntVar[] row;
          int[] w;
          int side;
          if (j == 8) {
            row = new IntVar[] {x[i], y};
            w = new int[] {1, -1};
            side = 0;
          } else if (pairs % 2 == 0) {
            row = new IntVar[] {x[i], x[j], one};
            w = new int[] {1, 1, -1};
            side = 0;
          } else {
            row = new IntVar[] {x[i], x[j]};
            w = new int[] {1, 1};
            side = 1;
          }
          store.impose(new LinearInt(row, w, "<=", side));
          pairs++;
        }
      }
    }
    IntVar cost = new IntVar(store, "cost", 0, 100);
    IntVar[] all = Arrays.copyOf(x, n + 1);
    all[n] = cost;
    int[] w = Arrays.copyOf(value, n + 1);
    w[n] = -1;
    store.impose(new LinearInt(all, w, "==", 0));
    // the optimum, by enumeration
    int best = 0;
    for (int mask = 0; mask < 1 << n; mask++) {
      boolean ok = true;
      int sum = 0;
      for (int i = 0; i < n && ok; i++) {
        if ((mask >> i & 1) == 1) {
          sum += value[i];
          for (int j = i + 1; j < n; j++) {
            if ((mask >> j & 1) == 1
                && shifts[i][0] < shifts[j][1]
                && shifts[j][0] < shifts[i][1]) {
              ok = false;
            }
          }
        }
      }
      if (ok) {
        best = Math.max(best, sum);
      }
    }
    LinearRelaxation r = LinearRelaxation.of(store, cost, true);
    assertThat(r).isNotNull();
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    assertThat(cost.max()).isEqualTo(best);
  }

  // rows x_i + x_(i+1) <= 3 over a chain of m + 1 variables
  private static LinearRelaxation chain(int m) {
    Store store = new Store();
    IntVar[] x = new IntVar[m + 1];
    for (int i = 0; i <= m; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 2);
    }
    for (int i = 0; i < m; i++) {
      store.impose(new LinearInt(new IntVar[] {x[i], x[i + 1]}, new int[] {1, 1}, "<=", 3));
    }
    return LinearRelaxation.of(store, x[0], true);
  }

  // the rows of Max (m >= x_i) tie the objective to the linear constraint: the root bound is 12 / 3
  @Test
  void readsTheRowsOfConstraintsThatAreNotLinear() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 10);
    }
    IntVar m = new IntVar(store, "m", 0, 10);
    store.impose(new LinearInt(x, new int[] {1, 1, 1}, ">=", 13));
    store.impose(new org.jacop.constraints.Max(x, m));
    LinearRelaxation r = LinearRelaxation.of(store, m, false);
    assertThat(r).isNotNull();
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    assertThat(r.rootBound).isCloseTo(13.0 / 3, org.assertj.core.data.Offset.offset(1e-6));
    // the bound is rounded up by the propagation of the combination
    assertThat(m.min()).isEqualTo(5);
  }

  @Test
  void keepsEverySolutionWithOnlyRowsOfConstraintsThatAreNotLinear() {
    // no linear relation at all: the first solve has no row, and its size was a division by zero
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar c = new IntVar(store, "c", 0, 1);
    store.impose(new org.jacop.constraints.Reified(new org.jacop.constraints.XltC(x, 2), b));
    store.impose(new org.jacop.constraints.Reified(new org.jacop.constraints.XltY(x, y), c));
    LinearRelaxation r = LinearRelaxation.of(store, null, false);
    assertThat(r).isNotNull();
    assertThat(r.rows()).isZero();
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    org.jacop.search.DepthFirstSearch<IntVar> search = new org.jacop.search.DepthFirstSearch<>();
    org.jacop.search.SelectChoicePoint<IntVar> select =
        new org.jacop.search.InputOrderSelect<>(
            store, new IntVar[] {x, y, b, c}, new org.jacop.search.IndomainMin<>());
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.setPrintInfo(false);
    assertThat(search.labeling(store, select)).isTrue();
    // b and c follow from x and y
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(16);
  }

  @Test
  void rejectsAnAssignmentItsOwnPruningFixed() {
    lazyClauseGeneration(5_901_220L, new TreeMap<>(), LinearRelaxation.Simplex.DENSE);
  }

  @ParameterizedTest
  @EnumSource(LinearRelaxation.Simplex.class)
  void agreesWithSearchUnderLazyClauseGeneration(LinearRelaxation.Simplex simplex) {
    Map<String, long[]> statistics = new TreeMap<>();
    long checked = 0;
    for (int run = 0; run < RUNS; run++) {
      checked += lazyClauseGeneration(run, statistics, simplex);
    }
    long[] lp = statistics.get("LinearRelaxation");
    assertThat(lp).isNotNull();
    // reasons and failures explained by the relaxation's own inequalities
    assertThat(lp[0] - lp[1] + lp[3] - lp[4]).isPositive();
    assertThat(checked).isPositive();
  }

  // solves a model under lazy clause generation with the explanation checker on and compares with
  // depth-first search; returns the explanations checked
  private static long lazyClauseGeneration(
      long run, Map<String, long[]> statistics, LinearRelaxation.Simplex simplex) {
    {
      long[] expected = search(new Model(run));
      Model model = new Model(run);
      model.simplex = simplex;
      model.relaxation();
      IntVar cost = model.objective == null ? null : model.cost();
      LcgSolver solver = new LcgSolver(model.store);
      solver.setChecking(true);
      int status = cost == null ? solver.solve() : solver.minimize(cost);
      long checked = solver.checker().checked;
      assertThat(status).as("seed %d", run).isNotEqualTo(CdclSolver.UNKNOWN);
      assertThat(status == CdclSolver.SAT).as("seed %d", run).isEqualTo(expected[0] > 0);
      if (cost != null && status == CdclSolver.SAT) {
        assertThat((long) solver.value(cost)).as("seed %d", run).isEqualTo(expected[1]);
      }
      solver
          .explanationStatistics()
          .forEach(
              (k, v) ->
                  statistics.merge(
                      k,
                      v.clone(),
                      (a, b) -> {
                        for (int i = 0; i < a.length; i++) {
                          a[i] += b[i];
                        }
                        return a;
                      }));
      return checked;
    }
  }

  /**
   * Long rows split into block sums, as lazy clause generation splits them, and clauses given as
   * extra rows: the relaxation substitutes the block sums back, so it has one row per original row
   * and clause, and alone with the blocks it keeps exactly the solutions of the model.
   */
  @Test
  void substitutesSplitSumsAndAddsExtraRows() {
    for (int run = 0; run < RUNS / 10; run++) {
      Random rnd = new Random(run);
      Store plain = new Store();
      Store split = new Store();
      IntVar[] x = new IntVar[6];
      IntVar[] y = new IntVar[6];
      for (int i = 0; i < 6; i++) {
        int min = -1 - rnd.nextInt(2);
        int max = 1 + rnd.nextInt(2);
        x[i] = new IntVar(plain, "x" + i, min, max);
        y[i] = new IntVar(split, "x" + i, min, max);
      }
      IntVar[] b = new IntVar[3];
      IntVar[] c = new IntVar[3];
      for (int i = 0; i < 3; i++) {
        b[i] = new IntVar(plain, "b" + i, 0, 1);
        c[i] = new IntVar(split, "b" + i, 0, 1);
      }
      List<IntVar> sums = new ArrayList<>();
      String[] relations = {"<=", ">=", "=="};
      int rows = 2 + rnd.nextInt(2);
      for (int r = 0; r < rows; r++) {
        List<Integer> pool = new ArrayList<>(List.of(0, 1, 2, 3, 4, 5));
        int k = 5 + rnd.nextInt(2);
        int[] at = new int[k];
        int[] w = new int[k];
        for (int i = 0; i < k; i++) {
          at[i] = pool.remove(rnd.nextInt(pool.size()));
          w[i] = rnd.nextBoolean() ? 1 + rnd.nextInt(3) : -1 - rnd.nextInt(3);
        }
        String rel = relations[rnd.nextInt(relations.length)];
        int rhs = rnd.nextInt(7) - 3;
        IntVar[] xs = new IntVar[k];
        for (int i = 0; i < k; i++) {
          xs[i] = x[at[i]];
        }
        plain.impose(new LinearInt(xs, w, rel, rhs));
        // blocks of two terms, each defining a sum, and the sum of the blocks
        List<IntVar> top = new ArrayList<>();
        for (int from = 0; from < k; from += 2) {
          int to = Math.min(k, from + 2);
          long min = 0;
          long max = 0;
          IntVar[] bv = new IntVar[to - from + 1];
          int[] bw = new int[to - from + 1];
          for (int i = from; i < to; i++) {
            IntVar v = y[at[i]];
            min += Math.min(w[i] * v.min(), w[i] * v.max());
            max += Math.max(w[i] * v.min(), w[i] * v.max());
            bv[i - from] = v;
            bw[i - from] = w[i];
          }
          IntVar sum = new IntVar(split, (int) min, (int) max);
          bv[to - from] = sum;
          bw[to - from] = -1;
          split.impose(new LinearInt(bv, bw, "==", 0));
          top.add(sum);
          sums.add(sum);
        }
        int[] ones = new int[top.size()];
        Arrays.fill(ones, 1);
        split.impose(new LinearInt(top.toArray(new IntVar[0]), ones, rel, rhs));
      }
      // clauses over the 0/1 variables and a sign of x0: in the plain store as constraints, for
      // the split one only as rows of the relaxation
      List<LinearForm> clauses = new ArrayList<>();
      int clauseCount = 1 + rnd.nextInt(2);
      for (int r = 0; r < clauseCount; r++) {
        int neg = rnd.nextInt(3);
        IntVar[] p = new IntVar[3 - neg];
        IntVar[] q = new IntVar[neg];
        IntVar[] pc = new IntVar[3 - neg];
        IntVar[] qc = new IntVar[neg];
        long[] cw = new long[3];
        IntVar[] cv = new IntVar[3];
        for (int i = 0; i < 3; i++) {
          if (i < 3 - neg) {
            p[i] = b[i];
            pc[i] = c[i];
            cw[i] = 1;
          } else {
            q[i - 3 + neg] = b[i];
            qc[i - 3 + neg] = c[i];
            cw[i] = -1;
          }
          cv[i] = c[i];
        }
        plain.impose(new BoolClause(p, q));
        clauses.add(new LinearForm(cv, cw, 1L - neg, LinearForm.GE));
      }
      LinearRelaxation r = LinearRelaxation.of(split, null, false, clauses, new HashSet<>(sums));
      assertThat(r).as("seed %d", run).isNotNull();
      // the clauses are added at the first solve
      assertThat(r.rows()).as("seed %d", run).isEqualTo(rows);
      split.impose(r);
      assertThat(solutions(split, y, c)).as("seed %d", run).isEqualTo(solutions(plain, x, b));
    }
  }

  /**
   * In a tree of sums (LinearSplit) the row of an inner block also holds the sums of the blocks
   * below it. When that row comes before theirs, every sum still gets its own row as definition:
   * taking the row's first variable to define defined a lower sum by it and left the inner sum a
   * free column (XCSP 2025 BusScheduling-c2: 536 of 7,199 sums, no first solution in 120 s).
   */
  @Test
  void substitutionDefinesEverySumOfATreeWhoseInnerRowComesFirst() {
    Store store = new Store();
    // the rows are read by variable: the inner sum is made first
    IntVar inner = new IntVar(store, "m", 0, 6);
    IntVar[] leaf = new IntVar[3];
    for (int b = 0; b < leaf.length; b++) {
      leaf[b] = new IntVar(store, "s" + b, 0, 2);
    }
    IntVar[] x = new IntVar[6];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    store.impose(
        new LinearInt(
            new IntVar[] {leaf[0], leaf[1], leaf[2], inner}, new int[] {1, 1, 1, -1}, "==", 0));
    for (int b = 0; b < leaf.length; b++) {
      store.impose(
          new LinearInt(
              new IntVar[] {x[2 * b], x[2 * b + 1], leaf[b]}, new int[] {1, 1, -1}, "==", 0));
    }
    IntVar y = new IntVar(store, "y", 0, 3);
    store.impose(new LinearInt(new IntVar[] {inner, y}, new int[] {1, 1}, "<=", 2));
    // a relaxation of a single row is none
    store.impose(new LinearInt(new IntVar[] {x[0], x[5]}, new int[] {1, 1}, ">=", 1));
    Set<IntVar> sums = new HashSet<>(Arrays.asList(leaf));
    sums.add(inner);
    LinearRelaxation r = LinearRelaxation.of(store, null, false, List.of(), sums);
    assertThat(r).isNotNull();
    for (LinearForm f : r.allRows()) {
      assertThat(Arrays.asList(f.vars())).as("%s", f).doesNotContainAnyElementsOf(sums);
    }
    assertThat(r.allRows())
        .anyMatch(
            f -> f.vars().length == x.length + 1 && f.relation() == LinearForm.LE && f.c() == 2);
  }

  /**
   * Chained definitions that use the variables of the level below twice merge their terms: each
   * level replaced {@code y_k} and {@code z_k} by both {@code y_k-1} and {@code z_k-1}, so without
   * merging a row over the top level doubled at every level (XCSP 2022 CarSequencing-table ran out
   * of a 6 GB heap before search). The row keeps exactly its solutions.
   */
  @Test
  void substitutionMergesRepeatedVariablesOfChainedDefinitions() {
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    IntVar y = x[0];
    IntVar z = x[1];
    Set<IntVar> sums = new HashSet<>();
    for (int k = 1; k <= 12; k++) {
      int span = 1 << k;
      IntVar ny = new IntVar(store, "y" + k, -span, span);
      IntVar nz = new IntVar(store, "z" + k, -span, span);
      // y_k = y_k-1 + z_k-1 and z_k = y_k-1 - z_k-1, each with its defined variable first
      store.impose(new LinearInt(new IntVar[] {ny, y, z}, new int[] {1, -1, -1}, "==", 0));
      store.impose(new LinearInt(new IntVar[] {nz, y, z}, new int[] {1, -1, 1}, "==", 0));
      sums.add(ny);
      sums.add(nz);
      y = ny;
      z = nz;
    }
    IntVar w = new IntVar(store, "w", 0, 9);
    store.impose(new LinearInt(new IntVar[] {y, z, w}, new int[] {1, 1, 1}, "<=", 64));
    LinearRelaxation r = LinearRelaxation.of(store, null, false, List.of(), sums);
    assertThat(r).isNotNull();
    assertThat(r.allRows()).anyMatch(f -> Arrays.asList(f.vars()).contains(w));
    for (LinearForm f : r.allRows()) {
      Set<IntVar> distinct = Collections.newSetFromMap(new IdentityHashMap<>());
      distinct.addAll(Arrays.asList(f.vars()));
      assertThat(distinct).as("%s", f).hasSize(f.vars().length);
      assertThat(f.vars()).as("%s", f).hasSizeLessThanOrEqualTo(3);
      for (long weight : f.weights()) {
        assertThat(weight).as("%s", f).isNotZero();
      }
    }
  }

  /**
   * A long row cut into sums of blocks is expanded back whole: the objective of XCSP 2025
   * BusScheduling-c2, a sum of 14,771 Booleans that lcg-split cuts into blocks, stayed as the sum
   * of its blocks under a cap of 4,096 terms per expanded row, and free search proved its optimum
   * in none of 3 runs of 120 s instead of in 17-31 s.
   */
  @Test
  void substitutionExpandsLongRowsCutIntoBlocks() {
    Store store = new Store();
    int n = 5000;
    int block = 20;
    IntVar[] b = new IntVar[n];
    for (int i = 0; i < n; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    Set<IntVar> sums = new HashSet<>();
    IntVar[] blocks = new IntVar[n / block];
    for (int j = 0; j < blocks.length; j++) {
      blocks[j] = new IntVar(store, "s" + j, 0, block);
      IntVar[] vs = new IntVar[block + 1];
      int[] ws = new int[block + 1];
      vs[0] = blocks[j];
      ws[0] = 1;
      for (int i = 0; i < block; i++) {
        vs[i + 1] = b[j * block + i];
        ws[i + 1] = -1;
      }
      store.impose(new LinearInt(vs, ws, "==", 0));
      sums.add(blocks[j]);
    }
    int[] ones = new int[blocks.length];
    Arrays.fill(ones, 1);
    store.impose(new LinearInt(blocks, ones, ">=", 30));
    // a second row: a relaxation has at least two
    store.impose(new LinearInt(new IntVar[] {b[0], b[1]}, new int[] {1, 1}, "<=", 1));
    LinearRelaxation r = LinearRelaxation.of(store, null, false, List.of(), sums);
    assertThat(r).isNotNull();
    assertThat(r.allRows())
        .anyMatch(
            f -> f.vars().length == n && Arrays.asList(f.vars()).containsAll(Arrays.asList(b)));
    assertThat(r.allRows()).noneMatch(f -> Arrays.asList(f.vars()).contains(blocks[0]));
  }

  /**
   * Many extra rows that do not change the root bound are not kept: on rel2onto under lazy clause
   * generation the clauses made 1,135 rows of a relaxation that had 65, and the large relaxation
   * stalled at its pivot limit and pruned nothing.
   */
  @Test
  void dropsManyExtraRowsThatDoNotHelp() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 5);
    }
    IntVar cost = new IntVar(store, "cost", 0, 30);
    store.impose(
        new LinearInt(
            new IntVar[] {x[0], x[1], x[2], x[3], cost}, new int[] {1, 1, 1, 1, -1}, "==", 0));
    store.impose(new LinearInt(new IntVar[] {x[0], x[1]}, new int[] {1, 1}, ">=", 3));
    // clauses over Booleans that the objective does not depend on
    List<LinearForm> clauses = new ArrayList<>();
    IntVar[] b = new IntVar[40];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    for (int i = 0; i < 150; i++) {
      IntVar[] v = {b[i % b.length], b[(i * 7 + 1) % b.length]};
      clauses.add(new LinearForm(v, new long[] {1, 1}, 1, LinearForm.GE));
    }
    LinearRelaxation r = LinearRelaxation.of(store, cost, false, clauses, Set.of());
    assertThat(r).isNotNull();
    assertThat(r.rows()).isEqualTo(2);
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    assertThat(cost.min()).isEqualTo(3);
    assertThat(r.rows()).isEqualTo(2);
  }

  /**
   * A set covering, the objective row and clauses over its columns, moves to the sparse simplex:
   * the dense tableau of its clause rows leaves a solve in search fewer than 100 pivots (scpa1 of
   * the OR-Library: 19, and 32 of 33 solves stopped at the limit), and the clauses carry the whole
   * bound. With a second given row that bounds the objective the dense tableau stays.
   */
  @Test
  void setCoveringClausesMoveToTheSparseSimplex() {
    for (boolean second : new boolean[] {false, true}) {
      Store store = new Store();
      Random random = new Random(7);
      int n = 1_500;
      IntVar[] b = new IntVar[n];
      int[] w = new int[n + 1];
      for (int j = 0; j < n; j++) {
        b[j] = new IntVar(store, "b" + j, 0, 1);
        w[j] = 1 + random.nextInt(20);
      }
      IntVar cost = new IntVar(store, "cost", 0, 30_000);
      IntVar[] row = Arrays.copyOf(b, n + 1);
      row[n] = cost;
      w[n] = -1;
      store.impose(new LinearInt(row, w, "==", 0));
      if (second) {
        store.impose(new LinearInt(Arrays.copyOf(b, 10), new int[10], ">=", 0));
        store.impose(new LinearInt(new IntVar[] {b[0], b[1], cost}, new int[] {1, 1, 1}, ">=", 1));
      }
      List<LinearForm> clauses = new ArrayList<>();
      for (int i = 0; i < 150; i++) {
        IntVar[] v = new IntVar[30];
        for (int k = 0; k < v.length; k++) {
          v[k] = b[(i * 37 + k * 50 + random.nextInt(50)) % n];
        }
        long[] ones = new long[v.length];
        Arrays.fill(ones, 1);
        clauses.add(new LinearForm(v, ones, 1, LinearForm.GE));
      }
      LinearRelaxation r = LinearRelaxation.of(store, cost, false, clauses, Set.of());
      assertThat(r).isNotNull();
      store.impose(r);
      assertThat(store.consistency()).isTrue();
      assertThat(r.extraSparse).isEqualTo(!second);
      if (!second) {
        assertThat(r.extraRows).isEqualTo(clauses.size());
        assertThat(cost.min()).isGreaterThan(1);
      }
    }
  }

  /**
   * A copy keeps the extra rows its original kept. The copy decided again at its own first solve,
   * and over other domains (the LCG checker copies over the reason of a pruning) the same rows no
   * longer raised the bound and were dropped: the pruning the original had found with them looked
   * unsound (p1f/15 under --lcg -f, "wrong explanation ... by LinearRelaxation").
   */
  @Test
  void copyKeepsTheExtraRowsItsOriginalKept() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 5);
    }
    IntVar cost = new IntVar(store, "cost", 0, 30);
    IntVar[] row = {x[0], x[1], x[2], x[3], cost};
    store.impose(new LinearInt(row, new int[] {1, 1, 1, 1, -1}, "==", 0));
    store.impose(new LinearInt(new IntVar[] {x[0], x[1]}, new int[] {1, 1}, ">=", 3));
    // more extra rows than are kept for being few: one raises the bound, the rest do not
    List<LinearForm> extra = new ArrayList<>();
    extra.add(new LinearForm(x, new long[] {1, 1, 1, 1}, 12, LinearForm.GE));
    IntVar[] b = new IntVar[40];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    for (int i = 0; i < 150; i++) {
      IntVar[] v = {b[i % b.length], b[(i * 7 + 1) % b.length]};
      extra.add(new LinearForm(v, new long[] {1, 1}, 1, LinearForm.GE));
    }
    LinearRelaxation r = LinearRelaxation.of(store, cost, false, extra, Set.of());
    assertThat(r).isNotNull();
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    assertThat(cost.min()).isEqualTo(12);
    int rows = r.rows();
    assertThat(rows).isEqualTo(2 + extra.size());

    // a copy over domains on which the extra rows do not raise the bound
    Store other = new Store();
    Map<Var, Var> copies = new HashMap<>();
    for (IntVar v : x) {
      copies.put(v, new IntVar(other, v.id(), 3, 3));
    }
    copies.put(cost, new IntVar(other, "cost", 0, 30));
    for (IntVar v : b) {
      copies.put(v, new IntVar(other, v.id(), 0, 1));
    }
    LinearRelaxation copy =
        r.copy(
            new VarMap() {
              @Override
              public Store target() {
                return other;
              }

              @Override
              @SuppressWarnings("unchecked")
              public <V extends Var> V get(V v) {
                return (V) copies.get(v);
              }
            });
    other.impose(copy);
    assertThat(other.consistency()).isTrue();
    assertThat(copy.rows()).isEqualTo(rows);
  }

  // the number of solutions over the given variables
  private static int solutions(Store store, IntVar[] x, IntVar[] b) {
    if (!store.consistency()) {
      return 0;
    }
    IntVar[] vars = Arrays.copyOf(x, x.length + b.length);
    System.arraycopy(b, 0, vars, x.length, b.length);
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.labeling(store, new SimpleSelect<>(vars, null, new IndomainMin<>()));
    return search.getSolutionListener().solutionsNo();
  }

  @Test
  void lpGuidedSelectFollowsTheFractionalSolution() {
    // three 0/1 variables that conflict pairwise, maximize their sum: the relaxation sets each to
    // 1/2, so the selection takes one of them and rounds it up
    Store store = new Store();
    IntVar[] b = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    for (int i = 0; i < 3; i++) {
      store.impose(new LinearInt(new IntVar[] {b[i], b[(i + 1) % 3]}, new int[] {1, 1}, "<=", 1));
    }
    IntVar sum = new IntVar(store, "sum", 0, 3);
    store.impose(
        new LinearInt(new IntVar[] {b[0], b[1], b[2], sum}, new int[] {1, 1, 1, -1}, "==", 0));
    LinearRelaxation lp = LinearRelaxation.of(store, sum, true);
    store.impose(lp);
    LpGuidedSelect select = new LpGuidedSelect(lp, null);
    assertThat(select.getChoiceVariable(0)).isNull();
    assertThat(store.consistency()).isTrue();
    assertThat(sum.max()).isEqualTo(1);
    Var v = select.getChoiceVariable(0);
    assertThat(v).isIn((Object[]) b);
    assertThat(select.getChoiceValue()).isEqualTo(1);
    assertThat(select.lpDecisions).isEqualTo(1);
  }

  /**
   * A random capacitated concert hall model: offers in halls or declined (hall 0), offers that
   * overlap at the start of one of them in different halls (all-different except 0), a Boolean per
   * accepted offer, and the total price of the accepted offers maximized.
   */
  private static final class Halls {
    final Store store = new Store();
    final IntVar[] assign;
    final IntVar objective;
    final IntVar cost;

    Halls(long seed) {
      Random rnd = new Random(seed);
      int n = 5 + rnd.nextInt(3);
      int halls = 2 + rnd.nextInt(2);
      int[] start = new int[n];
      int[] end = new int[n];
      assign = new IntVar[n];
      IntVar[] accepted = new IntVar[n];
      int[] price = new int[n + 1];
      for (int o = 0; o < n; o++) {
        start[o] = rnd.nextInt(6);
        end[o] = start[o] + 1 + rnd.nextInt(4);
        // the halls large enough for the offer: the largest ones
        int smallest = 1 + rnd.nextInt(halls);
        assign[o] = new IntVar(store, "a" + o, 0, 0);
        assign[o].addDom(smallest, halls);
        accepted[o] = new IntVar(store, "b" + o, 0, 1);
        price[o] = 1 + rnd.nextInt(20);
        if (rnd.nextBoolean()) {
          store.impose(new Reified(new XgteqC(assign[o], 1), accepted[o]));
        } else {
          store.impose(new Reified(new XlteqC(assign[o], 0), accepted[o]));
          price[o] = -price[o];
        }
      }
      for (int o = 0; o < n; o++) {
        List<IntVar> clique = new ArrayList<>();
        for (int p = 0; p < n; p++) {
          if (start[p] <= start[o] && start[o] < end[p]) {
            clique.add(assign[p]);
          }
        }
        if (clique.size() >= 2) {
          store.impose(new AlldifferentExceptZero(clique.toArray(new IntVar[0])));
        }
      }
      objective = new IntVar(store, "obj", -200, 200);
      IntVar[] vars = Arrays.copyOf(accepted, n + 1);
      vars[n] = objective;
      price[n] = -1;
      store.impose(new LinearInt(vars, price, "==", 0));
      cost = new IntVar(store, "cost", -200, 200);
      store.impose(new LinearInt(new IntVar[] {objective, cost}, new int[] {1, 1}, "==", 0));
    }

    // the most objective by depth-first search
    long optimum() {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      assertThat(
              search.labeling(store, new SimpleSelect<>(assign, null, new IndomainMin<>()), cost))
          .isTrue();
      return -search.getCostValue();
    }
  }

  /**
   * The value encodings of all-different-except over LP-only columns (concert-hall-cap): the
   * relaxation of hall assignments has them, keeps the optimum under depth-first search and under
   * lazy clause generation with the explanation checker on, and its root bound is often far below
   * that of the model's own rows.
   */
  @Test
  void valueColumnsKeepTheOptimumOfHallAssignments() {
    int tighter = 0;
    long checked = 0;
    for (int run = 0; run < RUNS / 5; run++) {
      long expected = new Halls(run).optimum();

      Halls dfs = new Halls(run);
      LinearRelaxation r = LinearRelaxation.of(dfs.store, dfs.objective, true);
      assertThat(r).as("seed %d", run).isNotNull();
      dfs.store.impose(r);
      assertThat(r.valueColumns).as("seed %d", run).isPositive();
      assertThat(dfs.optimum()).as("seed %d", run).isEqualTo(expected);
      assertThat(r.rootBound).as("seed %d", run).isGreaterThanOrEqualTo(expected - 1e-6);
      tighter += r.rootBound < r.baseBound - 0.5 ? 1 : 0;

      Halls lcg = new Halls(run);
      LinearRelaxation l = LinearRelaxation.of(lcg.store, lcg.objective, true);
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.objective)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
    }
    assertThat(tighter).isGreaterThan(RUNS / 50);
    assertThat(checked).isPositive();
  }

  /**
   * A random assignment model: tasks get distinct values ({@link Alldiff}, {@link Alldistinct} or a
   * {@link GCC} with counters of at most 1), each task pays the cost of its value ({@link
   * ElementInteger} or {@link ElementIntegerFast}), some value is taken a given number of times
   * ({@link Count}), and the total cost is minimized.
   */
  private static final class Assignment {
    final Store store = new Store();
    final IntVar[] x;
    final List<IntVar> searched = new ArrayList<>();
    final IntVar cost;

    Assignment(long seed) {
      Random rnd = new Random(seed);
      int n = 3 + rnd.nextInt(3);
      int m = n + rnd.nextInt(2);
      x = new IntVar[n];
      IntVar[] c = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i, 1, m);
        searched.add(x[i]);
        int[] costs = new int[m];
        for (int v = 0; v < m; v++) {
          costs[v] = rnd.nextInt(20);
        }
        c[i] = new IntVar(store, "c" + i, 0, 20);
        store.impose(
            rnd.nextBoolean()
                ? new ElementInteger(x[i], costs, c[i], 0)
                : new ElementIntegerFast(x[i], costs, c[i], 0));
      }
      switch (rnd.nextInt(3)) {
        case 0 -> store.impose(new Alldiff(x));
        case 1 -> store.impose(new Alldistinct(x));
        default -> {
          IntVar[] counters = new IntVar[m];
          for (int v = 0; v < m; v++) {
            counters[v] = new IntVar(store, "n" + v, 0, 1);
          }
          store.impose(new GCC(x, counters));
        }
      }
      if (rnd.nextBoolean()) {
        IntVar[] y = new IntVar[n];
        for (int i = 0; i < n; i++) {
          y[i] = new IntVar(store, "y" + i, 1, 3);
          store.impose(new XneqY(y[i], x[i]));
          searched.add(y[i]);
        }
        store.impose(new Count(y, new IntVar(store, "k", 1, 1 + rnd.nextInt(n - 1)), 2));
      }
      cost = new IntVar(store, "cost", 0, 20 * n);
      int[] ones = new int[n + 1];
      Arrays.fill(ones, 1);
      ones[n] = -1;
      IntVar[] vars = Arrays.copyOf(c, n + 1);
      vars[n] = cost;
      store.impose(new LinearInt(vars, ones, "==", 0));
    }

    // the least cost by depth-first search
    long optimum() {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      IntVar[] all = searched.toArray(new IntVar[0]);
      assertThat(search.labeling(store, new SimpleSelect<>(all, null, new IndomainMin<>()), cost))
          .isTrue();
      return search.getCostValue();
    }
  }

  /**
   * The value encodings of counting, all-different and element constraints over LP-only columns:
   * the relaxation of random assignment models has them, keeps the optimum under depth-first search
   * and under lazy clause generation with the explanation checker on, and its root bound is often
   * above that of the model's own rows.
   */
  @Test
  void valueEncodingsKeepTheOptimumOfAssignments() {
    int tighter = 0;
    long checked = 0;
    for (int run = 0; run < RUNS / 5; run++) {
      long expected = new Assignment(run).optimum();

      Assignment dfs = new Assignment(run);
      LinearRelaxation r = LinearRelaxation.of(dfs.store, dfs.cost, false);
      assertThat(r).as("seed %d", run).isNotNull();
      dfs.store.impose(r);
      assertThat(r.valueColumns).as("seed %d", run).isPositive();
      assertThat(dfs.optimum()).as("seed %d", run).isEqualTo(expected);
      assertThat(r.rootBound).as("seed %d", run).isLessThanOrEqualTo(expected + 1e-6);
      tighter += r.extraRows > 0 && r.rootBound > r.baseBound + 0.5 ? 1 : 0;

      Assignment lcg = new Assignment(run);
      LinearRelaxation l = LinearRelaxation.of(lcg.store, lcg.cost, false);
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
    }
    assertThat(tighter).isGreaterThan(RUNS / 50);
    assertThat(checked).isPositive();
  }

  /**
   * Every task is cheapest at value 1: the bounds of the costs give 4, the assignment polytope of
   * the value encodings gives the optimum 31, which the root propagation sets as the bound.
   */
  @Test
  void valueEncodingsBoundAnAssignmentByItsOptimum() {
    Store store = new Store();
    int n = 4;
    IntVar[] x = new IntVar[n];
    IntVar[] vars = new IntVar[n + 1];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 1, n);
      vars[i] = new IntVar(store, "c" + i, 0, 10);
      store.impose(new ElementInteger(x[i], new int[] {1, 10, 10, 10}, vars[i], 0));
    }
    store.impose(new Alldiff(x));
    IntVar cost = new IntVar(store, "cost", 0, 100);
    vars[n] = cost;
    store.impose(new LinearInt(vars, new int[] {1, 1, 1, 1, -1}, "==", 0));
    LinearRelaxation r = LinearRelaxation.of(store, cost, false);
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    assertThat(r.baseBound).isEqualTo(4.0);
    assertThat(cost.min()).isEqualTo(31);
  }

  /**
   * On a relaxation with value columns the LP-guided selection decides store variables only: a
   * value column [x = v] becomes the decision x = v, never a decision on the column, and the value
   * is in the domain. The selection that follows the root solution decides the same at the root.
   */
  @Test
  void lpGuidedSelectDecidesTheValuesOfValueColumns() {
    int halls = 0;
    for (int run = 0; run < RUNS / 5; run++) {
      Halls h = new Halls(run);
      LinearRelaxation r = LinearRelaxation.of(h.store, h.objective, true);
      h.store.impose(r);
      LpGuidedSelect last = new LpGuidedSelect(r, null);
      LpGuidedSelect root = new LpGuidedSelect(r, null, true);
      assertThat(root.getChoiceVariable(0)).isNull(); // no solution yet
      assertThat(h.store.consistency()).as("seed %d", run).isTrue();
      assertThat(r.rootSolutionColumns()).as("seed %d", run).isEqualTo(r.solutionColumns());
      for (LpGuidedSelect select : List.of(last, root)) {
        Var v = select.getChoiceVariable(0);
        if (v == null) {
          continue;
        }
        assertThat(v).as("seed %d", run).isNotInstanceOf(LpColumn.class);
        IntVar x = (IntVar) v;
        assertThat(x.singleton()).as("seed %d", run).isFalse();
        assertThat(x.domain.contains(select.getChoiceValue())).as("seed %d", run).isTrue();
        halls += Arrays.asList(h.assign).contains(x) && select.getChoiceValue() > 0 ? 1 : 0;
      }
    }
    // the decision is often a hall for an offer, from a value column
    assertThat(halls).isPositive();
  }

  /**
   * Following the root solution, the selection decides only when the relaxation has value columns
   * and its root solution is near integral on them: on 0/1 columns alone it gives no decision,
   * where the last solution decides. Seat-moving 2021 sm-10-13-00, whose root solution had none of
   * its value columns, took twice as long with activity runs started from its 0/1 columns.
   */
  @Test
  void rootGuideNeedsValueColumns() {
    Store store = new Store();
    IntVar[] b = new IntVar[3];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    IntVar z = new IntVar(store, "z", 0, 10);
    store.impose(new LinearInt(b, new int[] {1, 1, 1}, "==", 1));
    store.impose(
        new LinearInt(new IntVar[] {b[0], b[1], b[2], z}, new int[] {2, 3, 5, -1}, "==", 0));
    LinearRelaxation r = LinearRelaxation.of(store, z, false);
    store.impose(r);
    LpGuidedSelect last = new LpGuidedSelect(r, null);
    LpGuidedSelect root = new LpGuidedSelect(r, null, true);
    assertThat(store.consistency()).isTrue();
    assertThat(r.rootSolutionColumns()).isPositive();
    assertThat(last.getChoiceVariable(0)).isSameAs(b[0]);
    assertThat(last.getChoiceValue()).isEqualTo(1);
    assertThat(root.getChoiceVariable(0)).isNull();
  }

  /**
   * The selection made after the root propagation, as free search makes it, still follows the root
   * solution, also when no solve in search is optimal: surface-based-tsp ch130, whose root solution
   * after the tree cuts is the optimum, took no proof in 240 s with a selection that saw no
   * solution, and 7 s with this one.
   */
  @Test
  void lpGuidedSelectMadeAfterTheRootSeesTheRootSolution() {
    Store store = new Store();
    IntVar[] b = new IntVar[3];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    IntVar z = new IntVar(store, "z", 0, 10);
    store.impose(new LinearInt(b, new int[] {1, 1, 1}, "==", 1));
    store.impose(
        new LinearInt(new IntVar[] {b[0], b[1], b[2], z}, new int[] {2, 3, 5, -1}, "==", 0));
    LinearRelaxation r = LinearRelaxation.of(store, z, false);
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    LpGuidedSelect last = new LpGuidedSelect(r, null);
    assertThat(r.solutionColumns()).isPositive();
    assertThat(last.getChoiceVariable(0)).isSameAs(b[0]);
    assertThat(last.getChoiceValue()).isEqualTo(1);
  }

  /**
   * Fixed search with restarts whose activity runs start from the relaxation's root solution keeps
   * the optimum of hall assignments, with the explanation checker on. Most of these models are
   * solved before the first activity run; the guide's decisions are checked on the selection above.
   */
  @Test
  void activityRunsGuidedByTheRelaxationKeepTheOptimum() {
    for (int run = 0; run < RUNS / 5; run++) {
      long expected = new Halls(run).optimum();
      Halls h = new Halls(run);
      LinearRelaxation l = LinearRelaxation.of(h.store, h.objective, true);
      h.store.impose(l);
      LcgSolver solver = new LcgSolver(h.store);
      solver.setChecking(true);
      solver.setAnnotation(new SimpleSelect<>(h.assign, null, new IndomainMin<>()), false);
      solver.setFixedRestarts(LcgSolver.FixedRestarts.TURNS, false);
      solver.setActivityGuide(new LpGuidedSelect(l, null, true));
      assertThat(solver.minimize(h.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(h.objective)).as("seed %d", run).isEqualTo(expected);
    }
  }

  /**
   * The flow model of a layered graph (Regular over random, possibly non-deterministic automata, or
   * ExtensionalSupportMdd over random tables) makes the root bound of a linear cost over its
   * variables the optimum, since the flow polytope of a layered graph is integral; the optimum is
   * kept under depth-first search and under lazy clause generation with the explanation checker on,
   * which also checks the facts behind the bounds of the arc columns.
   */
  @Test
  void flowEncodingsBoundLayeredGraphsByTheirOptimum() {
    int raised = 0;
    int models = 0;
    long checked = 0;
    for (int run = 0; run < RUNS / 10; run++) {
      Long expected = new Paths(run).optimum();
      if (expected == null) {
        continue;
      }
      models++;
      Paths dfs = new Paths(run);
      LinearRelaxation r = LinearRelaxation.of(dfs.store, dfs.cost, false);
      assertThat(r).as("seed %d", run).isNotNull();
      dfs.store.impose(r);
      assertThat(dfs.optimum()).as("seed %d", run).isEqualTo(expected);
      assertThat(r.rootBound).as("seed %d", run).isCloseTo(expected, offset(1e-6));
      raised += r.extraRows > 0 && r.rootBound > r.baseBound + 0.5 ? 1 : 0;

      Paths lcg = new Paths(run);
      LinearRelaxation l = LinearRelaxation.of(lcg.store, lcg.cost, false);
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
    }
    assertThat(models).isGreaterThan(RUNS / 40);
    assertThat(raised).isGreaterThan(RUNS / 100);
    assertThat(checked).isPositive();
  }

  /**
   * The convex hulls of tables over tuple columns, with the rows that tie a conjunction of their
   * values to the tuples, bound a linear cost of the table variables and a reward for the
   * conjunction by its optimum: a table over three variables without a key, an element table with
   * its index as the key, and z = [x0 = a] and [x1 = b]. The LCG search finds the same optimum with
   * every explanation checked.
   */
  @Test
  void tableHullsBoundTablesByTheirOptimum() {
    int raised = 0;
    int models = 0;
    long checked = 0;
    for (int run = 0; run < RUNS / 10; run++) {
      Long expected = new Hulls(run).optimum();
      if (expected == null) {
        continue;
      }
      models++;
      Hulls dfs = new Hulls(run);
      LinearRelaxation r = dfs.relaxation();
      assertThat(r).as("seed %d", run).isNotNull();
      dfs.store.impose(r);
      assertThat(dfs.optimum()).as("seed %d", run).isEqualTo(expected);
      assertThat(r.rootBound).as("seed %d", run).isCloseTo(expected, offset(1e-6));
      raised += r.extraRows > 0 && r.rootBound > r.baseBound + 0.5 ? 1 : 0;

      Hulls lcg = new Hulls(run);
      lcg.store.impose(lcg.relaxation());
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
    }
    assertThat(models).isGreaterThan(RUNS / 40);
    assertThat(raised).isGreaterThan(RUNS / 100);
    assertThat(checked).isPositive();
  }

  // two tables, a conjunction of two values of the first and a linear cost
  private static final class Hulls {
    final Store store = new Store();
    final IntVar[] x = new IntVar[3];
    final IntVar y;
    final IntVar index;
    final IntVar z;
    final IntVar cost;
    final List<TableCliques.Table> tables = new ArrayList<>();

    Hulls(long seed) {
      Random rnd = new Random(seed);
      for (int i = 0; i < 2; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 3);
      }
      // a result with a large domain, so that only its value is tied to the tuples
      x[2] = new IntVar(store, "x2", 0, 100);
      int[][] t = new int[2 + rnd.nextInt(8)][3];
      for (int[] tuple : t) {
        tuple[0] = rnd.nextInt(4);
        tuple[1] = rnd.nextInt(4);
        tuple[2] = 5 * rnd.nextInt(21);
      }
      store.impose(new Table(x, t));
      tables.add(new TableCliques.Table(x, t));
      // y = a[index], merged with index into a table as the element table detector does
      index = new IntVar(store, "index", 0, 3);
      y = new IntVar(store, "y", 0, 100);
      int[][] e = new int[4][];
      for (int v = 0; v < 4; v++) {
        e[v] = new int[] {v, 5 * rnd.nextInt(21)};
      }
      IntVar[] ey = {index, y};
      store.impose(new Table(ey, e));
      tables.add(new TableCliques.Table(ey, e));
      IntVar b0 = new IntVar(store, "b0", 0, 1);
      IntVar b1 = new IntVar(store, "b1", 0, 1);
      store.impose(new Reified(new XeqC(x[0], rnd.nextInt(4)), b0));
      store.impose(new Reified(new XeqC(x[1], rnd.nextInt(4)), b1));
      z = new IntVar(store, "z", 0, 1);
      store.impose(new AndBoolSimple(b0, b1, z));
      // cost = w0 x0 + w1 x1 + x2 + y - reward z, the reward making z as large as the LP allows
      int[] w = {rnd.nextInt(11) - 5, rnd.nextInt(11) - 5, 1, 1, -(1 + rnd.nextInt(60)), -1};
      cost = new IntVar(store, "cost", -100, 300);

      store.impose(new LinearInt(new IntVar[] {x[0], x[1], x[2], y, z, cost}, w, "==", 0));
    }

    LinearRelaxation relaxation() {
      TableCliques.Result rows = TableCliques.rows(tables);
      return LinearRelaxation.of(
          store, cost, false, List.of(), rows.all(), Set.of(), LinearRelaxation.Simplex.DENSE);
    }

    // the least cost by depth-first search, null when there is no solution
    Long optimum() {
      if (!store.consistency()) {
        return null;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      IntVar[] vars = {x[0], x[1], x[2], index, y, z};
      if (!search.labeling(store, new SimpleSelect<>(vars, null, new IndomainMin<>()), cost)) {
        return null;
      }
      return (long) search.getCostValue();
    }
  }

  /**
   * The columns of the simplex, which decide the auto LP guide of the flatzinc front end, are the
   * relaxation's columns before the first solve, and leave out the columns of the tried encodings
   * the root trial dropped: on gbac UD8 the guide over such columns found 342 instead of 89.
   */
  @Test
  void simplexValueColumnsLeaveOutDroppedEncodings() {
    // the all-different encoding does not raise the bound 1 of min x0: dropped
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 3);
    }
    store.impose(new Alldiff(x));
    IntVar cost = new IntVar(store, "cost", 0, 10);
    store.impose(new LinearInt(new IntVar[] {x[0], cost}, new int[] {1, -1}, "==", 0));
    LinearRelaxation plain = LinearRelaxation.of(store, cost, false);
    assertThat(plain).isNotNull();
    assertThat(plain.valueColumns).isPositive();
    store.impose(plain);
    assertThat(plain.simplexValueColumns()).isEqualTo(plain.valueColumns);
    assertThat(store.consistency()).isTrue();
    assertThat(plain.simplexValueColumns()).isZero();

    int kept = 0;
    for (int run = 0; run < RUNS / 5; run++) {
      Assignment a = new Assignment(run);
      LinearRelaxation r = LinearRelaxation.of(a.store, a.cost, false);
      assertThat(r).as("seed %d", run).isNotNull();
      assertThat(r.valueColumns).as("seed %d", run).isPositive();
      a.store.impose(r);
      assertThat(r.simplexValueColumns()).as("seed %d", run).isEqualTo(r.valueColumns);
      if (!a.store.consistency()) {
        continue;
      }
      int inSimplex = r.simplexValueColumns();
      assertThat(inSimplex).as("seed %d", run).isBetween(0, r.valueColumns);
      kept += inSimplex > 0 ? 1 : 0;
    }
    assertThat(kept).isPositive();
  }

  /** Without an objective the counting, all-different and element encodings are not made. */
  @Test
  void satisfactionModelsGetNoTriedValueEncodings() {
    Assignment a = new Assignment(3);
    LinearRelaxation withCost = LinearRelaxation.of(a.store, a.cost, false);
    assertThat(withCost.valueColumns).isPositive();
    LinearRelaxation without = LinearRelaxation.of(new Assignment(3).store, null, false);
    assertThat(without == null || without.valueColumns == 0).isTrue();
  }

  // a linear cost over the variables of a Regular or an ExtensionalSupportMdd
  private static final class Paths {
    final Store store = new Store();
    final IntVar[] x;
    final IntVar cost;

    Paths(long seed) {
      Random rnd = new Random(seed);
      int n = 3 + rnd.nextInt(4);
      x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 3);
      }
      if (rnd.nextBoolean()) {
        int states = 2 + rnd.nextInt(4);
        FsmState[] s = new FsmState[states];
        Fsm fsm = new Fsm();
        for (int q = 0; q < states; q++) {
          s[q] = new FsmState();
          fsm.allStates.add(s[q]);
        }
        fsm.initState = s[0];
        for (int q = 0; q < states; q++) {
          if (rnd.nextInt(3) > 0) {
            fsm.finalStates.add(s[q]);
          }
          boolean[][] has = new boolean[4][states];
          for (int t = rnd.nextInt(2 * states + 3); t > 0; t--) {
            int c = rnd.nextInt(4);
            int next = rnd.nextInt(states);
            if (!has[c][next]) {
              has[c][next] = true;
              s[q].addTransition(new FsmTransition(new IntervalDomain(c, c), s[next]));
            }
          }
        }
        store.impose(new Regular(fsm, x));
      } else {
        int[][] table = new int[1 + rnd.nextInt(12)][n];
        for (int[] t : table) {
          for (int i = 0; i < n; i++) {
            t[i] = rnd.nextInt(4);
          }
        }
        store.impose(new ExtensionalSupportMdd(x, table));
      }
      int[] w = new int[n + 1];
      int lo = 0;
      int hi = 0;
      for (int i = 0; i < n; i++) {
        w[i] = rnd.nextInt(11) - 5;
        lo += Math.min(0, 3 * w[i]);
        hi += Math.max(0, 3 * w[i]);
      }
      w[n] = -1;
      cost = new IntVar(store, "cost", lo, hi);
      IntVar[] vars = Arrays.copyOf(x, n + 1);
      vars[n] = cost;
      store.impose(new LinearInt(vars, w, "==", 0));
    }

    // the least cost by depth-first search, null when there is no solution
    Long optimum() {
      if (!store.consistency()) {
        return null;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      if (!search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()), cost)) {
        return null;
      }
      return (long) search.getCostValue();
    }
  }

  /** A copy of a relaxation with LP-only columns gets its own columns over the copied variables. */
  @Test
  void copyMakesItsOwnValueColumns() {
    Halls h = new Halls(3);
    LinearRelaxation r = LinearRelaxation.of(h.store, h.objective, true);
    h.store.impose(r);
    assertThat(h.store.consistency()).isTrue();
    Store target = new Store();
    Map<Var, Var> copies = new HashMap<>();
    VarMap map =
        new VarMap() {
          @Override
          public Store target() {
            return target;
          }

          @Override
          @SuppressWarnings("unchecked")
          public <V extends Var> V get(V v) {
            return (V)
                copies.computeIfAbsent(
                    v, u -> new IntVar(target, u.id(), ((IntVar) u).dom().cloneLight()));
          }
        };
    LinearRelaxation c = r.copy(map);
    assertThat(c.valueColumns).isEqualTo(r.valueColumns);
    for (int j = 0; j < c.columns(); j++) {
      IntVar v = c.column(j);
      if (v instanceof LpColumn lc) {
        assertThat(copies).containsValue(lc.variable());
      } else {
        assertThat(copies).containsValue(v);
      }
    }
  }

  /**
   * The sorting-network rows and the Hall cuts of all-different constraints keep the optimum of
   * random permutation and assignment models under lazy clause generation with the explanation
   * checker on: the free columns of the network leave every explanation at their fixed bounds.
   */
  @Test
  void alldifferentRowsKeepTheOptimumUnderLcg() {
    long checked = 0;
    int used = 0;
    for (int run = 0; run < 16; run++) {
      boolean permutation = run % 2 == 0;
      long expected = new Permutation(run, permutation).optimum();

      Permutation lcg = new Permutation(run, permutation);
      LinearRelaxation l =
          LinearRelaxation.of(
              lcg.store,
              lcg.cost,
              false,
              List.of(),
              permutation ? Linearizations.alldifferentNetwork(lcg.x) : List.of(),
              Set.of(),
              LinearRelaxation.Simplex.DENSE);
      assertThat(l).as("seed %d", run).isNotNull();
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
      used += l.alldiffCuts > 0 || l.simplexFreeColumns() > 0 ? 1 : 0;
    }
    assertThat(checked).isPositive();
    assertThat(used).isPositive();
  }

  /**
   * The Hall cuts with value copies of all-different-except-0 and global cardinality constraints,
   * at the root and in search, keep the optimum of random models under lazy clause generation with
   * the explanation checker on.
   */
  @Test
  void hallCutsWithCopiesKeepTheOptimumUnderLcg() {
    long checked = 0;
    int used = 0;
    for (int run = 0; run < 16; run++) {
      long expected = new Copies(run).optimum();
      Copies lcg = new Copies(run);
      LinearRelaxation l =
          LinearRelaxation.of(
              lcg.store,
              lcg.cost,
              false,
              List.of(),
              List.of(),
              Set.of(),
              LinearRelaxation.Simplex.DENSE);
      assertThat(l).as("seed %d", run).isNotNull();
      l.setAlldiffSearch(true);
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      if (expected == Long.MIN_VALUE) {
        assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.UNSAT);
        continue;
      }
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
      used += l.alldiffCuts + l.alldiffSearchCuts > 0 ? 1 : 0;
    }
    assertThat(checked).isPositive();
    assertThat(used).isPositive();
  }

  /**
   * An all-different-except-0 (even seeds) or a global cardinality constraint with variable counts
   * (odd seeds) over 4 variables with more values than the LP encodes one by one, a knapsack row
   * and a linear cost.
   */
  private static final class Copies {
    final Store store = new Store();
    final IntVar[] x = new IntVar[4];
    final IntVar cost;

    Copies(int seed) {
      Random rnd = new Random(seed * 6151L + 3);
      boolean except = seed % 2 == 0;
      int n = x.length;
      int first = except ? 0 : 1 + rnd.nextInt(3);
      int m = 160;
      for (int i = 0; i < n; i++) {
        IntervalDomain d = new IntervalDomain();
        for (int v = first; v < first + m; v++) {
          if (rnd.nextInt(8) > 0 || v == 0) {
            d.unionAdapt(v, v);
          }
        }
        x[i] = new IntVar(store, "x" + i, d);
      }
      int[] w = new int[n + 1];
      IntVar[] vars = Arrays.copyOf(x, n + 1);
      int range = 0;
      int[] a = new int[n];
      long most = 0;
      for (int i = 0; i < n; i++) {
        w[i] = except ? -1 - rnd.nextInt(9) : rnd.nextInt(19) - 9;
        range += Math.abs(w[i]) * (first + m);
        a[i] = 1 + rnd.nextInt(3);
        most += (long) a[i] * (first + m - 1);
      }
      cost = new IntVar(store, "cost", -range, range);
      vars[n] = cost;
      w[n] = -1;
      store.impose(new LinearInt(vars, w, "==", 0));
      store.impose(new LinearInt(x, a, "<=", (int) (most * (6 + rnd.nextInt(4)) / 10)));
      if (except) {
        store.impose(new AlldifferentExceptZero(x));
      } else {
        IntVar[] counters = new IntVar[m];
        for (int k = 0; k < m; k++) {
          int lo = rnd.nextInt(80) == 0 ? 1 : 0;
          counters[k] = new IntVar(store, "c" + k, lo, lo + 1 + (rnd.nextInt(8) == 0 ? 2 : 0));
        }
        store.impose(new GCC(x, counters, first));
      }
    }

    long optimum() {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      boolean found =
          search.labeling(store, new InputOrderSelect<>(store, x, new IndomainMin<>()), cost);
      return found ? search.getCostValue() : Long.MIN_VALUE;
    }
  }

  /**
   * The subtour elimination cuts of a tree keep the optimum of random prize-collecting and spanning
   * tree models under depth-first search and under lazy clause generation with the explanation
   * checker on; on spanning trees, whose polytope these cuts describe, the root bound after them is
   * the weight of a minimum spanning tree.
   */
  @Test
  void treeCutsKeepTheOptimumOfTrees() {
    int cut = 0;
    long checked = 0;
    for (int run = 0; run < 16; run++) {
      boolean spanning = run % 2 == 0;
      long expected = new Forest(run, spanning).optimum();

      Forest dfs = new Forest(run, spanning);
      LinearRelaxation r = LinearRelaxation.of(dfs.store, dfs.cost, false);
      assertThat(r).as("seed %d", run).isNotNull();
      dfs.store.impose(r);
      assertThat(dfs.search()).as("seed %d", run).isEqualTo(expected);
      assertThat(r.treeBound).as("seed %d", run).isLessThanOrEqualTo(expected + 1e-6);
      if (spanning) {
        assertThat(r.treeBound).as("seed %d", run).isCloseTo(expected, offset(1e-6));
      }
      cut += r.treeCuts > 0 && r.treeBound > r.rootBound + 0.5 ? 1 : 0;

      Forest lcg = new Forest(run, spanning);
      LinearRelaxation l = LinearRelaxation.of(lcg.store, lcg.cost, false);
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
    }
    assertThat(cut).isPositive();
    assertThat(checked).isPositive();
  }

  /**
   * A tree rooted at node 0 of a random graph over 5 to 7 nodes, minimizing the weight of its edges
   * less the prizes of its nodes, or spanning all the nodes.
   */
  private static final class Forest {
    final Store store = new Store();
    final IntVar[] nodes;
    final IntVar[] edges;
    final IntVar cost;
    final int[] from;
    final int[] to;
    final int[] weight;
    final int[] prize;

    Forest(int seed, boolean spanning) {
      Random rnd = new Random(seed * 7_919L + 3);
      int n = 5 + rnd.nextInt(3);
      List<int[]> pairs = new ArrayList<>();
      for (int i = 1; i < n; i++) {
        // a path keeps the graph connected
        pairs.add(new int[] {i - 1, i});
        for (int j = i + 1; j < n; j++) {
          if (rnd.nextInt(3) > 0) {
            pairs.add(new int[] {i - 1, j});
          }
        }
      }
      int m = pairs.size();
      from = new int[m];
      to = new int[m];
      weight = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = pairs.get(e)[0];
        to[e] = pairs.get(e)[1];
        weight[e] = 1 + rnd.nextInt(20);
      }
      prize = new int[n];
      nodes = new IntVar[n];
      for (int i = 0; i < n; i++) {
        prize[i] = spanning ? 0 : rnd.nextInt(25);
        nodes[i] = new IntVar(store, "n" + i, i == 0 || spanning ? 1 : 0, 1);
      }
      edges = new IntVar[m];
      for (int e = 0; e < m; e++) {
        edges[e] = new IntVar(store, "e" + e, 0, 1);
      }
      store.imposeDecomposition(
          new org.jacop.constraints.graph.Tree(
              from, to, new IntVar(store, "root", 0, 0), nodes, edges, false));
      cost = new IntVar(store, "cost", -1000, 1000);
      IntVar[] vars = new IntVar[n + m + 1];
      int[] w = new int[n + m + 1];
      for (int i = 0; i < n; i++) {
        vars[i] = nodes[i];
        w[i] = -prize[i];
      }
      for (int e = 0; e < m; e++) {
        vars[n + e] = edges[e];
        w[n + e] = weight[e];
      }
      vars[n + m] = cost;
      w[n + m] = -1;
      store.impose(new LinearInt(vars, w, "==", 0));
    }

    // the least cost over all edge sets that form a tree with the root, by enumeration
    long optimum() {
      int n = nodes.length;
      int m = edges.length;
      long best = Long.MAX_VALUE;
      for (int mask = 0; mask < 1 << m; mask++) {
        int[] parent = new int[n];
        for (int i = 0; i < n; i++) {
          parent[i] = i;
        }
        boolean[] used = new boolean[n];
        used[0] = true;
        boolean forest = true;
        long c = 0;
        for (int e = 0; e < m && forest; e++) {
          if ((mask >> e & 1) != 0) {
            int a = find(parent, from[e]);
            int b = find(parent, to[e]);
            forest = a != b;
            parent[a] = b;
            used[from[e]] = true;
            used[to[e]] = true;
            c += weight[e];
          }
        }
        if (!forest) {
          continue;
        }
        boolean ok = true;
        for (int i = 0; i < n; i++) {
          if (used[i]) {
            ok &= find(parent, i) == find(parent, 0);
            c -= prize[i];
          } else {
            ok &= nodes[i].min() == 0;
          }
        }
        if (ok) {
          best = Math.min(best, c);
        }
      }
      return best;
    }

    private static int find(int[] parent, int i) {
      while (parent[i] != i) {
        i = parent[i];
      }
      return i;
    }

    // the least cost by depth-first search
    long search() {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      IntVar[] all = Arrays.copyOf(edges, edges.length + nodes.length);
      System.arraycopy(nodes, 0, all, edges.length, nodes.length);
      assertThat(search.labeling(store, new SimpleSelect<>(all, null, new IndomainMin<>()), cost))
          .isTrue();
      return search.getCostValue();
    }
  }

  /**
   * A random all-different over 5 to 7 variables, a permutation of spread values or domains from a
   * larger pool, with a linear cost {@code cost = sum c_i x_i}.
   */
  private static final class Permutation {
    final Store store = new Store();
    final IntVar[] x;
    final IntVar cost;

    Permutation(int seed, boolean permutation) {
      Random rnd = new Random(seed * 104_729L + 1);
      int n = 5 + rnd.nextInt(3);
      int size = permutation ? n : n + 2;
      int[] values = new int[size];
      for (int i = 0, at = rnd.nextInt(4); i < size; i++) {
        at += 1 + rnd.nextInt(3);
        values[i] = at;
      }
      x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        IntervalDomain d = new IntervalDomain();
        for (int v : values) {
          if (permutation || rnd.nextInt(4) > 0) {
            d.unionAdapt(v, v);
          }
        }
        if (d.isEmpty()) {
          d.unionAdapt(values[i], values[i]);
        }
        x[i] = new IntVar(store, "x" + i, d);
      }
      int[] w = new int[n + 1];
      IntVar[] vars = Arrays.copyOf(x, n + 1);
      int range = 0;
      for (int i = 0; i < n; i++) {
        w[i] = rnd.nextInt(19) - 9;
        range += Math.abs(w[i]) * values[size - 1];
      }
      cost = new IntVar(store, "cost", -range, range);
      vars[n] = cost;
      w[n] = -1;
      store.impose(new LinearInt(vars, w, "==", 0));
      store.impose(new Alldistinct(x));
    }

    long optimum() {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      assertThat(search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()), cost))
          .isTrue();
      return search.getCostValue();
    }
  }

  /**
   * The rounded capacity cuts of a Routes raise the root bound of random capacitated vehicle
   * routing models (the degree rows alone give a weak bound), and keep the optimum under
   * depth-first search and under lazy clause generation with the explanation checker on.
   */
  @Test
  void capacityCutsKeepTheOptimumOfVehicleRouting() {
    int raised = 0;
    long checked = 0;
    long searched = 0;
    for (int run = 0; run < 12; run++) {
      long expected = new Cvrp(run).optimum();

      Cvrp dfs = new Cvrp(run);
      LinearRelaxation r = LinearRelaxation.of(dfs.store, dfs.cost, false);
      assertThat(r).as("seed %d", run).isNotNull();
      dfs.store.impose(r);
      assertThat(dfs.optimum()).as("seed %d", run).isEqualTo(expected);
      assertThat(r.cutBound).as("seed %d", run).isLessThanOrEqualTo(expected + 1e-6);
      raised += r.capacityCuts > 0 && r.capacityBound > r.rootBound + 0.5 ? 1 : 0;

      Cvrp lcg = new Cvrp(run);
      LinearRelaxation l = LinearRelaxation.of(lcg.store, lcg.cost, false);
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
      searched += r.capacitySearchCuts + l.capacitySearchCuts;
    }
    assertThat(searched).as("capacity cuts made in search").isPositive();
    assertThat(raised).isGreaterThan(3);
    assertThat(checked).isPositive();
  }

  /**
   * A random capacitated vehicle routing model: customers in the plane with demands, an arc between
   * every two nodes, one arc out of and one into each customer as linear rows, a Routes with the
   * demands and the capacity, and the length of the arcs used minimized.
   */
  private static final class Cvrp {
    final Store store = new Store();
    final IntVar[] x;
    final IntVar cost;

    Cvrp(long seed) {
      Random rnd = new Random(seed);
      int n = 6 + rnd.nextInt(2);
      int[] px = new int[n];
      int[] py = new int[n];
      int[] demands = new int[n];
      for (int v = 0; v < n; v++) {
        px[v] = rnd.nextInt(20);
        py[v] = rnd.nextInt(20);
        demands[v] = v == 0 ? 0 : 1 + rnd.nextInt(4);
      }
      int capacity = 5 + rnd.nextInt(3);
      int m = n * (n - 1);
      int[] tails = new int[m];
      int[] heads = new int[m];
      int[] length = new int[m + 1];
      x = new IntVar[m];
      int a = 0;
      for (int t = 0; t < n; t++) {
        for (int h = 0; h < n; h++) {
          if (t != h) {
            tails[a] = t;
            heads[a] = h;
            length[a] = (int) Math.round(Math.hypot(px[t] - px[h], py[t] - py[h]));
            x[a] = new IntVar(store, "x" + t + "_" + h, 0, 1);
            a++;
          }
        }
      }
      for (int v = 1; v < n; v++) {
        List<IntVar> out = new ArrayList<>();
        List<IntVar> in = new ArrayList<>();
        for (int k = 0; k < m; k++) {
          if (tails[k] == v) {
            out.add(x[k]);
          }
          if (heads[k] == v) {
            in.add(x[k]);
          }
        }
        int[] ones = new int[n - 1];
        Arrays.fill(ones, 1);
        store.impose(new LinearInt(out.toArray(new IntVar[0]), ones, "==", 1));
        store.impose(new LinearInt(in.toArray(new IntVar[0]), ones, "==", 1));
      }
      Routes r = new Routes(tails, heads, x, demands, capacity);
      r.setDegrees(false);
      store.impose(r);
      cost = new IntVar(store, "cost", 0, 2000);
      IntVar[] vars = Arrays.copyOf(x, m + 1);
      vars[m] = cost;
      length[m] = -1;
      store.impose(new LinearInt(vars, length, "==", 0));
    }

    // the least cost by depth-first search
    long optimum() {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      assertThat(search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()), cost))
          .isTrue();
      return search.getCostValue();
    }
  }

  /**
   * The energy cuts of a cumulative resource raise the root bound of random total completion time
   * models with release dates (the rows alone give the sum of the release dates and durations), and
   * keep the optimum under depth-first search and under lazy clause generation with the explanation
   * checker on.
   */
  @Test
  void energyCutsKeepTheOptimumOfScheduling() {
    int raised = 0;
    long checked = 0;
    for (int run = 0; run < 12; run++) {
      long expected = new Completion(run).optimum();

      Completion dfs = new Completion(run);
      LinearRelaxation r = LinearRelaxation.of(dfs.store, dfs.cost, false);
      assertThat(r).as("seed %d", run).isNotNull();
      dfs.store.impose(r);
      assertThat(dfs.optimum()).as("seed %d", run).isEqualTo(expected);
      assertThat(r.capacityBound).as("seed %d", run).isLessThanOrEqualTo(expected + 1e-6);
      raised += r.energyCuts > 0 && r.capacityBound > r.rootBound + 0.5 ? 1 : 0;

      Completion lcg = new Completion(run);
      LinearRelaxation l = LinearRelaxation.of(lcg.store, lcg.cost, false);
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
    }
    assertThat(raised).isGreaterThan(3);
    assertThat(checked).isPositive();
  }

  /**
   * Energy cuts separated in search as well as at the root keep the optimum of the random total
   * completion time models under depth-first search and under lazy clause generation with the
   * explanation checker on: the cuts use the bounds of the first solve, so they hold globally.
   */
  @Test
  void energyCutsInSearchKeepTheOptimumOfScheduling() {
    long checked = 0;
    long separations = 0;
    for (int run = 0; run < 12; run++) {
      long expected = new Completion(run).optimum();

      Completion dfs = new Completion(run);
      LinearRelaxation r = LinearRelaxation.of(dfs.store, dfs.cost, false);
      assertThat(r).as("seed %d", run).isNotNull();
      r.setEnergySearch(true);
      dfs.store.impose(r);
      assertThat(dfs.optimum()).as("seed %d", run).isEqualTo(expected);
      separations += r.energySeparations;

      Completion lcg = new Completion(run);
      LinearRelaxation l = LinearRelaxation.of(lcg.store, lcg.cost, false);
      l.setEnergySearch(true);
      lcg.store.impose(l);
      LcgSolver solver = new LcgSolver(lcg.store);
      solver.setChecking(true);
      assertThat(solver.minimize(lcg.cost)).as("seed %d", run).isEqualTo(CdclSolver.SAT);
      assertThat((long) solver.value(lcg.cost)).as("seed %d", run).isEqualTo(expected);
      checked += solver.checker().checked;
      separations += l.energySeparations;
    }
    assertThat(separations).isPositive();
    assertThat(checked).isPositive();
  }

  /**
   * A random scheduling model: tasks with release dates, durations and usages on one cumulative
   * resource, and the sum of their completion times, a linear row, minimized.
   */
  private static final class Completion {
    final Store store = new Store();
    final IntVar[] s;
    final IntVar cost;

    Completion(long seed) {
      Random rnd = new Random(seed);
      int n = 5 + rnd.nextInt(2);
      int cap = 1 + rnd.nextInt(2);
      s = new IntVar[n];
      IntVar[] d = new IntVar[n];
      IntVar[] u = new IntVar[n];
      int[] w = new int[n + 1];
      for (int j = 0; j < n; j++) {
        int p = 1 + rnd.nextInt(4);
        s[j] = new IntVar(store, "s" + j, rnd.nextInt(4), 30);
        d[j] = new IntVar(store, "d" + j, p, p);
        int use = 1 + rnd.nextInt(cap);
        u[j] = new IntVar(store, "u" + j, use, use);
        w[j] = 1;
      }
      store.impose(new Cumulative(s, d, u, new IntVar(store, "cap", cap, cap)));
      // the completion times, rows of their own, and their sum
      IntVar[] vars = new IntVar[n + 1];
      for (int j = 0; j < n; j++) {
        vars[j] = new IntVar(store, "c" + j, 0, 40);
        store.impose(
            new LinearInt(new IntVar[] {vars[j], s[j]}, new int[] {1, -1}, "==", d[j].value()));
      }
      cost = new IntVar(store, "cost", 0, 1000);
      vars[n] = cost;
      w[n] = -1;
      store.impose(new LinearInt(vars, w, "==", 0));
    }

    // the least cost by depth-first search
    long optimum() {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      assertThat(search.labeling(store, new SimpleSelect<>(s, null, new IndomainMin<>()), cost))
          .isTrue();
      return search.getCostValue();
    }
  }

  @Test
  void candidatesNearestTheObjectiveComeFirst() {
    // obj = x + y; a chain y - z <= 0, z - w <= 0 and an unconnected row u - v <= 0
    Store store = new Store();
    IntVar obj = new IntVar(store, "obj", 0, 20);
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar y = new IntVar(store, "y", 0, 10);
    IntVar z = new IntVar(store, "z", 0, 10);
    IntVar w = new IntVar(store, "w", 0, 10);
    IntVar u = new IntVar(store, "u", 0, 10);
    IntVar v = new IntVar(store, "v", 0, 10);
    LinearForm def =
        new LinearForm(new IntVar[] {x, y, obj}, new long[] {1, 1, -1}, 0, LinearForm.EQ);
    LinearForm far = new LinearForm(new IntVar[] {u, v}, new long[] {1, -1}, 0, LinearForm.LE);
    LinearForm two = new LinearForm(new IntVar[] {z, w}, new long[] {1, -1}, 0, LinearForm.LE);
    LinearForm one = new LinearForm(new IntVar[] {y, z}, new long[] {1, -1}, 0, LinearForm.LE);
    assertThat(LinearRelaxation.byDistance(List.of(def), List.of(far, two, one), obj))
        .containsExactly(one, two, far);
  }

  @Test
  void triedValueEncodingsStayAfterTheOtherRowsWhenNotAllFit() {
    // the retry without the value encodings takes the extra rows before them: an encoding over
    // the objective must not be sorted before a plain row far from it
    Store store = new Store();
    IntVar obj = new IntVar(store, "obj", 0, 20);
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar y = new IntVar(store, "y", 0, 10);
    IntVar u = new IntVar(store, "u", 0, 10);
    IntVar v = new IntVar(store, "v", 0, 10);
    IntVar e = new IntVar(store, "e", 0, 10);
    LinearForm def =
        new LinearForm(new IntVar[] {x, y, obj}, new long[] {1, 1, -1}, 0, LinearForm.EQ);
    LinearForm kept = new LinearForm(new IntVar[] {e, x}, new long[] {1, -1}, 0, LinearForm.LE);
    LinearForm far = new LinearForm(new IntVar[] {u, v}, new long[] {1, -1}, 0, LinearForm.LE);
    LinearForm near = new LinearForm(new IntVar[] {x, y}, new long[] {1, -1}, 0, LinearForm.LE);
    LinearForm encoding =
        new LinearForm(new IntVar[] {obj, x}, new long[] {1, -1}, 0, LinearForm.GE);
    Set<LinearForm> tried = Collections.newSetFromMap(new IdentityHashMap<>());
    tried.add(encoding);
    assertThat(
            LinearRelaxation.fitOrder(
                List.of(def), List.of(kept, encoding, far, near), 1, tried, obj))
        .containsExactly(kept, near, far, encoding);
  }

  /**
   * After a search that ran with the relaxation suspended (the probe of fzn-jacop before an
   * expensive root LP), the first solve keeps the rows of the other constraints as it would have at
   * the start of that search: mqueens n11 kept 1,859 extra rows for a bound that the facts the
   * search found raised from 0 to 1, and spent 12 s of LP on them instead of 0.3 s.
   */
  @Test
  void extraRowsAfterASuspendedSearchAreKeptAsAtItsStart() {
    for (boolean remember : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar o = new IntVar(store, "o", 0, 10);
      IntVar x = new IntVar(store, "x", 0, 10);
      IntVar[] y = new IntVar[120];
      List<LinearForm> extra = new ArrayList<>();
      for (int i = 0; i < y.length; i++) {
        y[i] = new IntVar(store, "y" + i, 0, 10);
        // x + y[i] >= 1: no bound on o while y[i] can be 1
        extra.add(new LinearForm(new IntVar[] {x, y[i]}, new long[] {1, 1}, 1, LinearForm.GE));
      }
      List<LinearForm> forms = new ArrayList<>();
      // o >= x
      forms.add(new LinearForm(new IntVar[] {o, x}, new long[] {1, -1}, 0, LinearForm.GE));
      LinearRelaxation r =
          new LinearRelaxation(forms, extra, o, false, LinearRelaxation.Simplex.DENSE);
      store.impose(r);
      r.suspend(true);
      assertThat(store.consistency()).isTrue();
      if (remember) {
        r.rememberSearchStart();
      }
      // the facts the search found: every y[i] is 0, so the extra rows give o >= 1
      store.setLevel(store.level + 1);
      for (IntVar v : y) {
        v.domain.in(store.level, v, 0, 0);
      }
      r.suspend(false);
      store.addChanged(r);
      assertThat(store.consistency()).isTrue();
      assertThat(r.extraRows).as("remember " + remember).isEqualTo(remember ? 0 : y.length);
    }
  }

  /**
   * Extra rows that raise the root bound by a small share of the gap to the best solution found
   * since are dropped at the end of their probation. mapping mesh_star_mpeg (-f) kept 1,754 rows
   * that raised the bound from 0 to 87.6 with 672 found (optimum 515); with them lazy clause
   * generation needed 6 times the conflicts and the proof took 100-130 s instead of 20-50 s. The
   * rows stay while no solution is found and when they close a real share of the gap.
   */
  @Test
  void extraRowsThatCloseLittleOfTheGapAreDroppedAfterTheirProbation() {
    // the best solution after the rows were kept: none, a far one (gap 40, raise 1) and a near one
    // (gap 3, raise 1)
    for (int best : new int[] {-1, 40, 3}) {
      Store store = new Store();
      IntVar o = new IntVar(store, "o", 0, 100);
      IntVar x = new IntVar(store, "x", 0, 50);
      IntVar z = new IntVar(store, "z", 0, 50);
      List<LinearForm> forms = new ArrayList<>();
      // o >= x + z: bound 0
      forms.add(new LinearForm(new IntVar[] {o, x, z}, new long[] {1, -1, -1}, 0, LinearForm.GE));
      // x + z >= 1: bound 1
      List<LinearForm> extra = new ArrayList<>();
      extra.add(new LinearForm(new IntVar[] {x, z}, new long[] {1, 1}, 1, LinearForm.GE));
      LinearRelaxation r =
          new LinearRelaxation(forms, extra, o, false, LinearRelaxation.Simplex.DENSE);
      store.impose(r);
      assertThat(store.consistency()).isTrue();
      assertThat(r.extraRows).isEqualTo(1);
      store.setLevel(store.level + 1);
      if (best >= 0) {
        o.domain.in(store.level, o, 0, best);
      }
      int top = store.level;
      Random random = new Random(best + 7);
      for (int node = 0; node < 300; node++) {
        store.setLevel(top + 1);
        int v = random.nextInt(3);
        x.domain.in(store.level, x, v, v);
        store.addChanged(r);
        assertThat(store.consistency()).isTrue();
        store.removeLevel(top + 1);
        store.setLevel(top);
      }
      assertThat(r.extraDropped).as("best " + best).isEqualTo(best == 40);
    }
  }

  /**
   * A golfers count that only the root refutation sees: each of the weeks puts two of four players
   * into group 0 (a GCC), and no player is in group 0 twice. Three weeks need six such places, the
   * four players give four; root propagation sees nothing, the value encodings and the cliques of
   * the pairs make the root LP infeasible. Two weeks fit, and the relaxation is then removed after
   * its one solve. The pairs are stated in the three forms the FlatZinc front end posts: sums of
   * indicators, half-reified exclusions with a clause, and an exclusion with an ImpliesNot (the
   * clause's other control eliminated).
   */
  @Test
  void rootRefutationFindsTheGolfersCount() {
    for (int form = 0; form < 3; form++) {
      for (int weeks = 2; weeks <= 3; weeks++) {
        Store store = new Store();
        int players = 4;
        IntVar[][] x = new IntVar[weeks][players];
        for (int w = 0; w < weeks; w++) {
          IntVar[] counters = {
            new IntVar(store, "zeros" + w, 2, 2),
            new IntVar(store, "ones" + w, 0, players),
            new IntVar(store, "twos" + w, 0, players)
          };
          for (int p = 0; p < players; p++) {
            x[w][p] = new IntVar(store, "x" + w + "_" + p, 0, 2);
          }
          store.impose(new GCC(x[w], counters));
        }
        List<LinearForm> clauses = new ArrayList<>();
        for (int p = 0; p < players; p++) {
          if (form == 0) {
            IntVar[] in = new IntVar[weeks];
            for (int w = 0; w < weeks; w++) {
              in[w] = new IntVar(store, "in" + w + "_" + p, 0, 1);
              store.impose(new Reified(new XeqC(x[w][p], 0), in[w]));
            }
            store.impose(new SumBool(in, "<=", new IntVar(store, 1, 1)));
            continue;
          }
          for (int w = 0; w < weeks; w++) {
            for (int v = w + 1; v < weeks; v++) {
              IntVar a = new IntVar(store, "a" + p + w + v, 0, 1);
              store.impose(new Implies(a, new XneqC(x[w][p], 0)));
              if (form == 1) {
                IntVar b = new IntVar(store, "b" + p + w + v, 0, 1);
                store.impose(new Implies(b, new XneqC(x[v][p], 0)));
                clauses.add(
                    new LinearForm(new IntVar[] {a, b}, new long[] {1, 1}, 1, LinearForm.GE));
              } else {
                store.impose(new ImpliesNot(a, new XneqC(x[v][p], 0)));
              }
            }
          }
        }
        LinearRelaxation r = LinearRelaxation.refutation(store, clauses);
        assertThat(r).as("form " + form).isNotNull();
        assertThat(r.refutationOutcome()).isEqualTo("unsolved");
        store.impose(r);
        boolean consistent = store.consistency();
        assertThat(consistent).as("form %d, %d weeks", form, weeks).isEqualTo(weeks == 2);
        assertThat(r.refutationOutcome()).isEqualTo(weeks == 2 ? "feasible" : "refuted");
        if (weeks == 2) {
          IntVar[] all = Arrays.stream(x).flatMap(Arrays::stream).toArray(IntVar[]::new);
          DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
          search.setPrintInfo(false);
          assertThat(search.labeling(store, new SimpleSelect<>(all, null, new IndomainMin<>())))
              .isTrue();
        }
      }
    }
  }

  /**
   * The cardinality refutations of pseudo-Boolean satisfaction models, which have no value
   * encoding: a vertex cover of at most k vertices of three disjoint 5-cycles (each cycle needs 3,
   * the relaxation takes every vertex at 1/2, 7.5 in all; the cuts of the cycles raise the bound
   * past k = 8, so a cover of 8 is refuted and one of 9 is found), and a pigeonhole formula of 6
   * pigeons in 5 holes, whose relaxation is infeasible as it is. The edges are clause rows, as lazy
   * clause generation gives them, and the holes rows of the store. The refutation minimizes the
   * cover row, whose variables are in the most rows.
   */
  @Test
  void pseudoObjectiveRefutesCardinalityModels() {
    for (int k = 8; k <= 9; k++) {
      Store store = new Store();
      IntVar[] v = new IntVar[15];
      for (int i = 0; i < v.length; i++) {
        v[i] = new IntVar(store, "v" + i, 0, 1);
      }
      List<LinearForm> clauses = new ArrayList<>();
      for (int c = 0; c < 3; c++) {
        for (int i = 0; i < 5; i++) {
          IntVar a = v[5 * c + i];
          IntVar b = v[5 * c + (i + 1) % 5];
          store.impose(new BoolClause(new IntVar[] {a, b}, new IntVar[0]));
          clauses.add(new LinearForm(new IntVar[] {a, b}, new long[] {1, 1}, 1, LinearForm.GE));
        }
      }
      int[] ones = new int[v.length];
      Arrays.fill(ones, 1);
      store.impose(new LinearInt(v, ones, "<=", k));
      assertThat(store.consistency()).isTrue();
      LinearRelaxation r = LinearRelaxation.refutation(store, clauses);
      assertThat(r).as("k " + k).isNotNull();
      assertThat(r.hasPseudoObjective()).isTrue();
      store.impose(r);
      boolean consistent = store.consistency();
      assertThat(consistent).as("cover of %d", k).isEqualTo(k == 9);
      assertThat(r.refutationOutcome()).isEqualTo(k == 9 ? "feasible" : "refuted");
      if (k == 9) {
        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);
        assertThat(search.labeling(store, new SimpleSelect<>(v, null, new IndomainMin<>())))
            .isTrue();
      }
    }
    // a model whose variables are all fixed before the refutation's first solve: the row of its
    // free objective column has no value to check (balance_partition of the FlatZinc tests was
    // refuted when the ground check took the column's least value)
    Store fixed = new Store();
    IntVar[] y = new IntVar[4];
    for (int i = 0; i < y.length; i++) {
      y[i] = new IntVar(fixed, "y" + i, 0, 1);
    }
    fixed.impose(new LinearInt(y, new int[] {1, 1, 1, 1}, "<=", 2));
    LinearRelaxation g =
        LinearRelaxation.refutation(
            fixed,
            List.of(
                new LinearForm(new IntVar[] {y[0], y[1]}, new long[] {1, 1}, 1, LinearForm.GE),
                new LinearForm(new IntVar[] {y[2], y[3]}, new long[] {1, 1}, 1, LinearForm.GE)));
    assertThat(g).isNotNull();
    fixed.impose(g);
    for (int i = 0; i < y.length; i++) {
      fixed.impose(new XeqC(y[i], i % 2));
    }
    assertThat(fixed.consistency()).isTrue();
    for (int holes = 5; holes <= 6; holes++) {
      Store store = new Store();
      int pigeons = 6;
      IntVar[][] p = new IntVar[pigeons][holes];
      List<LinearForm> clauses = new ArrayList<>();
      for (int i = 0; i < pigeons; i++) {
        for (int h = 0; h < holes; h++) {
          p[i][h] = new IntVar(store, "p" + i + "_" + h, 0, 1);
        }
        store.impose(new BoolClause(p[i], new IntVar[0]));
        long[] w = new long[holes];
        Arrays.fill(w, 1);
        clauses.add(new LinearForm(p[i], w, 1, LinearForm.GE));
      }
      for (int h = 0; h < holes; h++) {
        IntVar[] column = new IntVar[pigeons];
        for (int i = 0; i < pigeons; i++) {
          column[i] = p[i][h];
        }
        store.impose(new SumBool(column, "<=", new IntVar(store, 1, 1)));
      }
      LinearRelaxation r = LinearRelaxation.refutation(store, clauses);
      assertThat(r).isNotNull();
      store.impose(r);
      assertThat(store.consistency()).as("%d holes", holes).isEqualTo(holes == 6);
    }
  }

  // the clause row of (positive literals or negated negative ones)
  private static LinearForm clause(IntVar[] positive, IntVar... negative) {
    IntVar[] xs = new IntVar[positive.length + negative.length];
    long[] ws = new long[xs.length];
    for (int k = 0; k < xs.length; k++) {
      xs[k] = k < positive.length ? positive[k] : negative[k - positive.length];
      ws[k] = k < positive.length ? 1 : -1;
    }
    return new LinearForm(xs, ws, 1L - negative.length, LinearForm.GE);
  }

  /**
   * The pigeonhole formula in clauses, as the SAT Competition states it: a clause per pigeon and
   * the at-most-one of each hole as its pairs. Its clauses alone have a feasible LP; the clique
   * rows of the pairs refute n + 1 pigeons in n holes, and n pigeons stay feasible. With {@code
   * hidden}, each hole's pairs are stated over copies of the pigeon literals, equivalent through
   * binary clauses, and each pigeon clause has an extra literal that a unit clause makes false: the
   * cliques appear only after unit propagation and the substitution of equivalent literals.
   */
  @Test
  void clauseRefutationFindsPigeonholeCliques() {
    int holes = 4;
    for (boolean hidden : new boolean[] {false, true}) {
      for (int pigeons = holes; pigeons <= holes + 1; pigeons++) {
        Store store = new Store();
        IntVar[][] p = new IntVar[pigeons][holes];
        IntVar[][] q = new IntVar[pigeons][holes];
        List<LinearForm> clauses = new ArrayList<>();
        IntVar off = new IntVar(store, "off", 0, 1);
        if (hidden) {
          clauses.add(clause(new IntVar[0], off));
        }
        for (int i = 0; i < pigeons; i++) {
          for (int h = 0; h < holes; h++) {
            p[i][h] = new IntVar(store, "p" + i + "_" + h, 0, 1);
            q[i][h] = p[i][h];
            if (hidden) {
              q[i][h] = new IntVar(store, "q" + i + "_" + h, 0, 1);
              clauses.add(clause(new IntVar[] {q[i][h]}, p[i][h]));
              clauses.add(clause(new IntVar[] {p[i][h]}, q[i][h]));
            }
          }
          IntVar[] some = Arrays.copyOf(p[i], hidden ? holes + 1 : holes);
          if (hidden) {
            some[holes] = off;
          }
          clauses.add(clause(some));
        }
        for (int h = 0; h < holes; h++) {
          for (int i = 0; i < pigeons; i++) {
            for (int j = i + 1; j < pigeons; j++) {
              clauses.add(clause(new IntVar[0], q[i][h], q[j][h]));
            }
          }
        }
        String what = (hidden ? "hidden, " : "") + pigeons + " pigeons";
        LinearRelaxation r = LinearRelaxation.clauseRefutation(store, clauses);
        assertThat(r).as(what).isNotNull();
        assertThat(r.pairCliques).as(what).isEqualTo(holes);
        if (hidden) {
          assertThat(r.clauseUnits).as(what).isEqualTo(1);
          assertThat(r.clauseEquivalences).as(what).isEqualTo(pigeons * holes);
        }
        store.impose(r);
        boolean consistent = store.consistency();
        assertThat(consistent).as(what).isEqualTo(pigeons == holes);
        assertThat(r.refutationOutcome())
            .as(what)
            .isEqualTo(pigeons == holes ? "feasible" : "refuted");
      }
    }
  }

  /** Clause models without at-most-one structure get no clause refutation. */
  @Test
  void clauseRefutationNeedsCliques() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int k = 0; k < x.length; k++) {
      x[k] = new IntVar(store, "x" + k, 0, 1);
    }
    List<LinearForm> clauses = new ArrayList<>();
    clauses.add(clause(new IntVar[] {x[0], x[1], x[2]}));
    clauses.add(clause(new IntVar[] {x[1]}, x[3]));
    clauses.add(clause(new IntVar[] {x[2], x[3]}, x[0]));
    assertThat(LinearRelaxation.clauseRefutation(store, clauses)).isNull();
  }

  /**
   * The first solve of a relaxation made above the root, under decisions, at a level then removed:
   * its cuts took the bounds of that level as the root's, and the search from the root lost its
   * optimum on about one model in thirty. The relaxation now finds the bounds below that level
   * wider than those of the first solve and stops solving, checking only the rows of the model.
   */
  @Test
  void aFirstSolveAtALevelThatIsRemovedKeepsTheOptimum() {
    int checked = 0;
    for (long seed = 0; seed < 400; seed++) {
      Random r = new Random(seed);
      int n = 3 + r.nextInt(5);
      int m = 2 + r.nextInt(4);
      int u = 1 + r.nextInt(r.nextBoolean() ? 2 : 6);
      int[][] w = new int[m][n];
      int[] rhs = new int[m];
      String[] rel = new String[m];
      for (int i = 0; i < m; i++) {
        rel[i] = r.nextBoolean() ? "<=" : ">=";
        int s = 0;
        for (int j = 0; j < n; j++) {
          w[i][j] = r.nextInt(3) == 0 ? 0 : r.nextInt(11) - 3;
          s += w[i][j] * r.nextInt(u + 1);
        }
        rhs[i] = s + ("<=".equals(rel[i]) ? r.nextInt(3) : -r.nextInt(3));
      }
      int[] c = new int[n + 1];
      for (int j = 0; j < n; j++) {
        c[j] = r.nextInt(9) - 2;
      }
      c[n] = -1;
      // the optimum by enumeration
      int best = Integer.MAX_VALUE;
      int[] v = new int[n];
      for (boolean more = true; more; ) {
        boolean holds = true;
        for (int i = 0; i < m && holds; i++) {
          int s = 0;
          for (int j = 0; j < n; j++) {
            s += w[i][j] * v[j];
          }
          holds = "<=".equals(rel[i]) ? s <= rhs[i] : s >= rhs[i];
        }
        if (holds) {
          int s = 0;
          for (int j = 0; j < n; j++) {
            s += c[j] * v[j];
          }
          best = Math.min(best, s);
        }
        int j = 0;
        while (j < n && v[j] == u) {
          v[j++] = 0;
        }
        more = j < n;
        if (more) {
          v[j]++;
        }
      }
      Store store = new Store();
      IntVar[] x = new IntVar[n + 1];
      for (int j = 0; j < n; j++) {
        x[j] = new IntVar(store, "x" + j, 0, u);
      }
      x[n] = new IntVar(store, "cost", -1000, 1000);
      for (int i = 0; i < m; i++) {
        store.impose(new LinearInt(Arrays.copyOf(x, n), w[i], rel[i], rhs[i]));
      }
      store.impose(new LinearInt(x, c, "==", 0));
      LinearRelaxation relaxation = LinearRelaxation.of(store, x[n], false);
      if (relaxation == null) {
        continue;
      }
      store.impose(relaxation);
      // the relaxation's first solve comes after up to three decisions, each at a level of its own
      int k = 1 + r.nextInt(3);
      try {
        for (int level = 1; level <= k; level++) {
          store.setLevel(level);
          IntVar y = x[r.nextInt(n + 1)];
          if (!y.singleton()) {
            int value = y.min() + r.nextInt(Math.max(1, Math.min(y.max() - y.min(), 2 * u + 2)));
            if (r.nextBoolean()) {
              y.domain.inMax(level, y, value);
            } else {
              y.domain.inMin(level, y, value + 1);
            }
          }
        }
        store.consistency();
      } catch (FailException e) {
        // the decisions fail: the level is removed all the same
      }
      while (store.level > 0) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      SelectChoicePoint<IntVar> select =
          new SimpleSelect<>(Arrays.copyOf(x, n), null, new IndomainMin<>());
      boolean found = search.labeling(store, select, x[n]);
      assertThat(found ? search.getCostValue() : Integer.MAX_VALUE)
          .as("seed %d", seed)
          .isEqualTo(best);
      checked++;
    }
    assertThat(checked).isGreaterThan(300);
  }

  /**
   * The explanation checker copies a linear relaxation with its MIR and Gomory cuts, which hold
   * over the whole search and which its explanations cite: the failure of [obj <= 8], the root
   * bound of the relaxation, in the search of the core-guided phase for a solution at that bound,
   * was explained by a Gomory cut over the tuple columns of the table hulls, and the checker, whose
   * copy had only the rows (with fractional tuple columns), found x0 = x1 = x2 = 1, which no table
   * allows, and reported a wrong explanation (lpchk.fzn). The search finds the optimum of
   * depth-first search.
   */
  @Test
  void explanationCheckerCopiesTheCutsOfTheRelaxation() {
    long expected = -1;
    // the cuts of the root depend on the time of its solves: several runs, so that one cites them
    for (int run = 0; run < 6; run++) {
      boolean lcg = run > 0;
      Store store = new Store();
      IntVar[] x = {
        new IntVar(store, "x0", 1, 5), new IntVar(store, "x1", 1, 5), new IntVar(store, "x2", 1, 3)
      };
      IntVar[] t = new IntVar[5];
      for (int i = 0; i < t.length; i++) {
        t[i] = new IntVar(store, "t" + i, 0, i == 3 ? 7 : 5);
      }
      IntVar obj = new IntVar(store, "obj", 0, 62);
      IntVar[][] scopes = {
        {x[0], x[2], x[1], t[0]},
        {x[0], x[1], x[2], t[1]},
        {x[0], x[2], x[1], t[2]},
        {x[0], x[1], x[2], t[4]},
      };
      int[][][] tuples = {
        {
          {1, 1, 2, 3}, {1, 1, 3, 1}, {1, 1, 5, 1}, {1, 2, 1, 2}, {1, 2, 3, 0}, {1, 2, 4, 1},
          {1, 2, 5, 4}, {1, 3, 1, 3}, {1, 3, 3, 5}, {1, 3, 4, 0}, {2, 1, 2, 3}, {2, 1, 3, 1},
          {2, 1, 4, 4}, {2, 1, 5, 5}, {2, 2, 1, 4}, {2, 2, 2, 1}, {2, 2, 4, 3}, {2, 3, 1, 2},
          {2, 3, 2, 4}, {2, 3, 3, 3}, {2, 3, 5, 2}, {3, 1, 1, 1}, {3, 1, 2, 4}, {3, 1, 3, 2},
          {3, 1, 4, 4}, {3, 1, 5, 4}, {3, 2, 1, 1}, {3, 2, 2, 1}, {3, 2, 3, 5}, {3, 2, 4, 4},
          {3, 2, 5, 0}, {3, 3, 1, 1}, {3, 3, 2, 4}, {3, 3, 3, 2}, {3, 3, 4, 0}, {4, 1, 1, 5},
          {4, 1, 2, 3}, {4, 1, 3, 1}, {4, 1, 5, 1}, {4, 2, 1, 0}, {4, 2, 2, 5}, {4, 2, 3, 1},
          {4, 2, 4, 3}, {4, 2, 5, 1}, {4, 3, 1, 5}, {4, 3, 2, 1}, {4, 3, 3, 3}, {4, 3, 4, 1},
          {5, 1, 1, 1}, {5, 1, 2, 0}, {5, 1, 3, 3}, {5, 1, 4, 1}, {5, 1, 5, 5}, {5, 2, 1, 5},
          {5, 2, 3, 5}, {5, 2, 5, 0}, {5, 3, 2, 0}, {5, 3, 5, 2}
        },
        {
          {1, 1, 1, 4}, {1, 1, 2, 2}, {1, 1, 3, 5}, {1, 2, 3, 0}, {1, 3, 1, 5}, {1, 3, 2, 0},
          {1, 3, 3, 2}, {1, 4, 1, 3}, {1, 4, 2, 1}, {1, 4, 3, 3}, {1, 5, 1, 3}, {2, 1, 1, 2},
          {2, 1, 2, 3}, {2, 1, 3, 2}, {2, 2, 1, 1}, {2, 2, 2, 0}, {2, 3, 1, 4}, {2, 3, 2, 4},
          {2, 4, 1, 1}, {2, 4, 2, 3}, {2, 5, 1, 5}, {2, 5, 2, 4}, {2, 5, 3, 4}, {3, 1, 2, 0},
          {3, 1, 3, 0}, {3, 2, 1, 0}, {3, 2, 2, 2}, {3, 2, 3, 4}, {3, 3, 1, 0}, {3, 3, 2, 3},
          {3, 3, 3, 4}, {3, 4, 2, 3}, {3, 4, 3, 4}, {3, 5, 2, 4}, {3, 5, 3, 5}, {4, 1, 2, 5},
          {4, 1, 3, 0}, {4, 2, 1, 3}, {4, 2, 2, 5}, {4, 2, 3, 4}, {4, 4, 1, 4}, {4, 4, 2, 5},
          {4, 4, 3, 2}, {4, 5, 1, 2}, {4, 5, 3, 3}, {5, 1, 1, 0}, {5, 1, 2, 5}, {5, 1, 3, 0},
          {5, 2, 1, 1}, {5, 2, 3, 0}, {5, 3, 2, 5}, {5, 3, 3, 2}, {5, 4, 2, 1}, {5, 4, 3, 5},
          {5, 5, 3, 1}
        },
        {
          {1, 1, 1, 3}, {1, 1, 3, 1}, {1, 1, 4, 5}, {1, 2, 1, 5}, {1, 2, 3, 0}, {1, 2, 4, 5},
          {1, 2, 5, 2}, {1, 3, 2, 3}, {1, 3, 3, 5}, {1, 3, 4, 2}, {1, 3, 5, 1}, {2, 1, 2, 4},
          {2, 1, 4, 5}, {2, 2, 1, 5}, {2, 2, 2, 1}, {2, 2, 3, 4}, {2, 2, 5, 2}, {2, 3, 1, 5},
          {2, 3, 2, 1}, {3, 1, 1, 1}, {3, 1, 2, 4}, {3, 1, 3, 3}, {3, 1, 4, 0}, {3, 1, 5, 5},
          {3, 2, 1, 3}, {3, 2, 2, 2}, {3, 2, 3, 0}, {3, 2, 4, 0}, {3, 3, 1, 3}, {3, 3, 4, 3},
          {3, 3, 5, 3}, {4, 1, 1, 3}, {4, 1, 2, 5}, {4, 1, 3, 4}, {4, 1, 4, 2}, {4, 1, 5, 2},
          {4, 2, 1, 1}, {4, 2, 2, 5}, {4, 2, 3, 0}, {4, 2, 4, 5}, {4, 3, 4, 1}, {4, 3, 5, 5},
          {5, 1, 1, 1}, {5, 1, 3, 5}, {5, 1, 5, 5}, {5, 2, 1, 5}, {5, 2, 2, 4}, {5, 2, 3, 3},
          {5, 2, 4, 4}, {5, 2, 5, 4}, {5, 3, 1, 0}, {5, 3, 2, 4}, {5, 3, 3, 0}, {5, 3, 5, 1}
        },
        {
          {1, 1, 1, 3}, {1, 1, 3, 0}, {1, 2, 2, 3}, {1, 3, 2, 5}, {1, 4, 1, 5}, {1, 4, 2, 0},
          {1, 4, 3, 4}, {1, 5, 3, 5}, {2, 1, 1, 1}, {2, 1, 3, 3}, {2, 2, 1, 4}, {2, 2, 2, 5},
          {2, 3, 1, 2}, {2, 3, 3, 0}, {2, 4, 3, 5}, {2, 5, 1, 5}, {3, 1, 1, 4}, {3, 1, 2, 0},
          {3, 1, 3, 1}, {3, 2, 1, 1}, {3, 2, 2, 4}, {3, 3, 1, 3}, {3, 3, 2, 4}, {3, 3, 3, 3},
          {3, 4, 2, 0}, {3, 4, 3, 1}, {3, 5, 2, 4}, {3, 5, 3, 1}, {4, 1, 1, 5}, {4, 1, 2, 0},
          {4, 1, 3, 4}, {4, 2, 1, 1}, {4, 2, 3, 3}, {4, 4, 1, 3}, {4, 4, 2, 0}, {4, 4, 3, 3},
          {4, 5, 1, 1}, {4, 5, 2, 1}, {4, 5, 3, 2}, {5, 1, 1, 2}, {5, 1, 2, 0}, {5, 1, 3, 4},
          {5, 2, 1, 5}, {5, 2, 2, 2}, {5, 2, 3, 0}, {5, 3, 1, 1}, {5, 3, 2, 2}, {5, 4, 3, 5},
          {5, 5, 1, 2}, {5, 5, 3, 2}
        },
      };
      List<TableCliques.Table> tables = new ArrayList<>();
      for (int k = 0; k < scopes.length; k++) {
        store.impose(new Table(scopes[k], tuples[k]));
        tables.add(new TableCliques.Table(scopes[k], tuples[k]));
      }
      store.impose(new ElementInteger(x[2], new int[] {2, 7, 5}, t[3], 0));
      store.impose(
          new LinearInt(
              new IntVar[] {t[0], t[1], t[2], t[3], t[4], obj},
              new int[] {3, 3, 2, 1, 3, -1},
              "==",
              0));
      if (!lcg) {
        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);
        IntVar[] vars = {x[0], x[1], x[2], t[0], t[1], t[2], t[3], t[4]};
        assertThat(search.labeling(store, new SimpleSelect<>(vars, null, new IndomainMin<>()), obj))
            .isTrue();
        expected = search.getCostValue();
        continue;
      }
      LinearRelaxation r =
          LinearRelaxation.of(
              store,
              obj,
              false,
              List.of(),
              TableCliques.rows(tables).all(),
              Set.of(),
              LinearRelaxation.Simplex.DENSE);
      store.impose(r);
      LcgSolver solver = new LcgSolver(store);
      solver.setChecking(true);
      // the core-guided phase of the flatzinc front end, whose first search is at the root bound
      solver.setCoreSearch(0.5, 100_000, 5000);
      solver.setCoreDelay(0.05, 10_000, 0.02);
      solver.setTimeLimit(60_000);
      assertThat(solver.minimize(obj)).isEqualTo(CdclSolver.SAT);
      assertThat(solver.boundDives).isPositive();
      assertThat(r.cuts).isPositive();
      assertThat((long) solver.value(obj)).isEqualTo(expected);
    }
  }

  /**
   * An indicator row {@code x1 + ... + x5 <= 5 z} and a row {@code a + b + 3 c + 3 d + 3 e <= 5}
   * over the same x, as in MIPLIB neos1: the conflicts of c, d, e and not z join in the clique
   * {@code c + d + e <= z}, and {@code c + d >= 1} then needs z = 1 in the LP, where the rows alone
   * allow z = 1/5.
   */
  @Test
  void conflictsOfLongerRowsJoinCliques() {
    Store store = new Store();
    IntVar[] x = new IntVar[5];
    for (int k = 0; k < x.length; k++) {
      x[k] = new IntVar(store, "x" + k, 0, 1);
    }
    IntVar z = new IntVar(store, "z", 0, 1);
    store.impose(
        new LinearInt(
            new IntVar[] {x[0], x[1], x[2], x[3], x[4], z},
            new int[] {1, 1, 1, 1, 1, -5},
            "<=",
            0));
    store.impose(new LinearInt(x, new int[] {1, 1, 3, 3, 3}, "<=", 5));
    store.impose(new LinearInt(new IntVar[] {x[2], x[3]}, new int[] {1, 1}, ">=", 1));
    LinearRelaxation r = LinearRelaxation.of(store, z, false);
    assertThat(r).isNotNull();
    assertThat(r.pairCliques).isEqualTo(1);
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    assertThat(r.rootBound).isCloseTo(1.0, offset(1e-6));
    assertThat(z.min()).isEqualTo(1);
  }

  /**
   * Every clique and pair row read from the conflicts of longer rows holds in every integer point
   * of those rows: random rows over 0/1 variables, some with an integer variable in 0..3, checked
   * on all points of the box.
   */
  @Test
  void conflictsOfLongerRowsHoldInEveryPointOfTheRows() {
    int read = 0;
    for (long seed = 0; seed < 3000; seed++) {
      Random random = new Random(seed);
      Store store = new Store();
      int n = 3 + random.nextInt(4);
      IntVar[] x = new IntVar[n];
      for (int k = 0; k < n; k++) {
        x[k] = new IntVar(store, "x" + k, 0, k == 0 && random.nextInt(3) == 0 ? 3 : 1);
      }
      List<LinearForm> rows = new ArrayList<>();
      int count = 1 + random.nextInt(3);
      for (int q = 0; q < count; q++) {
        int size = 2 + random.nextInt(n - 1);
        IntVar[] vs = new IntVar[size];
        long[] ws = new long[size];
        for (int k = 0; k < size; k++) {
          // a variable may repeat
          vs[k] = x[random.nextInt(n)];
          ws[k] = random.nextInt(11) - 5;
        }
        int relation = new int[] {LinearForm.LE, LinearForm.GE, LinearForm.EQ}[random.nextInt(3)];
        rows.add(new LinearForm(vs, ws, random.nextInt(9) - 3, relation));
      }
      PairCliques merged = PairCliques.merge(rows, List.of(), true);
      read += merged.rows.size() - rows.size() + merged.cliques;
      int[] point = new int[n];
      int points = 1;
      for (IntVar v : x) {
        points *= v.max() + 1;
      }
      for (int p = 0; p < points; p++) {
        int rest = p;
        for (int k = 0; k < n; k++) {
          point[k] = rest % (x[k].max() + 1);
          rest /= x[k].max() + 1;
        }
        if (rows.stream().allMatch(f -> holds(f, x, point))) {
          for (LinearForm f : merged.rows) {
            assertThat(holds(f, x, point))
                .as("seed %d, row %s, point %s", seed, f, Arrays.toString(point))
                .isTrue();
          }
        }
      }
    }
    assertThat(read).isGreaterThan(100);
  }

  private static boolean holds(LinearForm f, IntVar[] x, int[] point) {
    long sum = 0;
    for (int k = 0; k < f.vars().length; k++) {
      sum += f.weights()[k] * point[Arrays.asList(x).indexOf(f.vars()[k])];
    }
    return switch (f.relation()) {
      case LinearForm.LE -> sum <= f.c();
      case LinearForm.GE -> sum >= f.c();
      case LinearForm.EQ -> sum == f.c();
      default -> sum != f.c();
    };
  }

  /**
   * The copy that an explanation checker makes keeps the rows of the other constraints that the
   * relaxation kept, whatever its own search: its explanations may cite them, also after the
   * relaxation dropped them. A copy that judged them by its own gap and dropped them accepted a
   * solution that breaks them, and the checker reported a right explanation of a maximisation with
   * --lp on as wrong (the reason [obj >= 140] of [b27 <= 0] by its int_eq_reif and clause rows).
   */
  @Test
  void checkerCopyKeepsTheRowsOfTheOtherConstraints() {
    Store store = new Store();
    IntVar o = new IntVar(store, "o", 0, 100);
    IntVar x = new IntVar(store, "x", 0, 50);
    IntVar z = new IntVar(store, "z", 0, 50);
    List<LinearForm> forms = new ArrayList<>();
    // o >= x + z: bound 0
    forms.add(new LinearForm(new IntVar[] {o, x, z}, new long[] {1, -1, -1}, 0, LinearForm.GE));
    // x + z >= 1: bound 1
    List<LinearForm> extra = new ArrayList<>();
    extra.add(new LinearForm(new IntVar[] {x, z}, new long[] {1, 1}, 1, LinearForm.GE));
    LinearRelaxation r =
        new LinearRelaxation(forms, extra, o, false, LinearRelaxation.Simplex.DENSE);
    store.impose(r);
    assertThat(store.consistency()).isTrue();
    assertThat(r.extraRows).isEqualTo(1);

    Store target = new Store();
    Map<Var, Var> copies = new HashMap<>();
    VarMap map =
        new VarMap() {
          @Override
          public Store target() {
            return target;
          }

          @Override
          @SuppressWarnings("unchecked")
          public <V extends Var> V get(V v) {
            return (V)
                copies.computeIfAbsent(
                    v, u -> new IntVar(target, u.id(), ((IntVar) u).dom().cloneLight()));
          }
        };
    LinearRelaxation c = r.copyWithCuts(map);
    IntVar co = map.get(o);
    IntVar cx = map.get(x);
    IntVar cz = map.get(z);
    target.impose(c);
    assertThat(target.consistency()).isTrue();
    // a far best solution (gap 40, raise 1), and a search long enough to end the probation
    target.setLevel(target.level + 1);
    co.domain.in(target.level, co, 0, 40);
    int top = target.level;
    Random random = new Random(47);
    for (int node = 0; node < 300; node++) {
      target.setLevel(top + 1);
      int v = random.nextInt(3);
      cx.domain.in(target.level, cx, v, v);
      target.addChanged(c);
      assertThat(target.consistency()).isTrue();
      target.removeLevel(top + 1);
      target.setLevel(top);
    }
    assertThat(c.extraDropped).isFalse();
    // x = z = 0 breaks x + z >= 1
    target.setLevel(top + 1);
    boolean consistent;
    try {
      cx.domain.in(target.level, cx, 0, 0);
      cz.domain.in(target.level, cz, 0, 0);
      target.addChanged(c);
      consistent = target.consistency();
    } catch (FailException e) {
      consistent = false;
    }
    assertThat(consistent).isFalse();
  }

  /**
   * The copy that an explanation checker makes fails an assignment that breaks a row over value
   * columns. The relaxation leaves such rows to its solves, which back off when they find nothing
   * and fail only with an integer certificate: the copy of a relaxation with the rows of an
   * alldifferent accepted x0 = 1, x1 = x2 = x3 = 3, and the checker reported right explanations of
   * a minimisation with --lcg on --lp on as wrong (the reason [obj <= 72] of [x1_6 <= 1], by a
   * solution that broke the alldifferent constraints).
   */
  @Test
  void checkerCopyFailsAnAssignmentBreakingValueColumnRows() {
    Store store = new Store();
    int n = 4;
    IntVar[] x = new IntVar[n];
    IntVar[] vars = new IntVar[n + 1];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 1, n);
      vars[i] = new IntVar(store, "c" + i, 0, 10);
      store.impose(new ElementInteger(x[i], new int[] {1, 10, 10, 10}, vars[i], 0));
    }
    store.impose(new Alldiff(x));
    IntVar cost = new IntVar(store, "cost", 0, 100);
    vars[n] = cost;
    store.impose(new LinearInt(vars, new int[] {1, 1, 1, 1, -1}, "==", 0));
    LinearRelaxation r = LinearRelaxation.of(store, cost, false);
    store.impose(r);
    assertThat(store.consistency()).isTrue();

    Store target = new Store();
    Map<Var, Var> copies = new HashMap<>();
    VarMap map =
        new VarMap() {
          @Override
          public Store target() {
            return target;
          }

          @Override
          @SuppressWarnings("unchecked")
          public <V extends Var> V get(V v) {
            return (V)
                copies.computeIfAbsent(
                    v, u -> new IntVar(target, u.id(), ((IntVar) u).dom().cloneLight()));
          }
        };
    LinearRelaxation c = r.copyWithCuts(map);
    target.impose(c);
    assertThat(target.consistency()).isTrue();
    // nodes that prune nothing: the solves back off
    IntVar co = map.get(cost);
    int top = target.level;
    for (int node = 0; node < 100; node++) {
      target.setLevel(top + 1);
      co.domain.in(target.level, co, 31, 99);
      target.addChanged(c);
      assertThat(target.consistency()).isTrue();
      target.removeLevel(top + 1);
      target.setLevel(top);
    }
    // x = 1 3 3 3 holds every row over x and the costs, but not the rows of the values
    int[] xs = {1, 3, 3, 3};
    target.setLevel(top + 1);
    boolean consistent;
    try {
      for (int i = 0; i < n; i++) {
        IntVar cx = map.get(x[i]);
        IntVar cc = map.get(vars[i]);
        cx.domain.in(target.level, cx, xs[i], xs[i]);
        cc.domain.in(target.level, cc, xs[i] == 1 ? 1 : 10, xs[i] == 1 ? 1 : 10);
      }
      co.domain.in(target.level, co, 31, 31);
      target.addChanged(c);
      consistent = target.consistency();
    } catch (FailException e) {
      consistent = false;
    }
    assertThat(consistent).isFalse();
  }

  /**
   * The root level that a search starting above the first solve gives the relaxation (free search
   * in a slice lent by LCG) goes back down when that search ends: lazy clause generation then takes
   * decisions at the levels above its root, and with org.jacop.lp.rootRecut a restart solve there
   * cut over the bounds of those decisions, so that clauses learnt from the cuts lost the optimum
   * (UNSAT instead of -10 here).
   */
  @Test
  void aSearchRootIsDroppedWhenItsLevelIsRemoved() {
    int[] upper = {2, 4, 6, 3, 4, 2, 3, 3};
    int[][] weights = {
      {0, 0, -3, 0, 3, -1, 0, 4}, {3, 0, 0, 7, 0, -3, 0, -2}, {0, 0, 0, 4, 6, 2, 0, 6}
    };
    int[] relations = {LinearForm.EQ, LinearForm.EQ, LinearForm.GE};
    int[] rhs = {4, 0, 1};
    int[] cost = {-2, 8, 3, 5, 4, -1, -4, 2};
    // the optimum by enumeration
    long expected = Long.MAX_VALUE;
    int[] point = new int[upper.length];
    for (boolean more = true; more; ) {
      boolean holds = true;
      for (int r = 0; r < weights.length; r++) {
        long sum = 0;
        for (int i = 0; i < point.length; i++) {
          sum += (long) weights[r][i] * point[i];
        }
        holds &= relations[r] == LinearForm.EQ ? sum == rhs[r] : sum >= rhs[r];
      }
      if (holds) {
        long value = 0;
        for (int i = 0; i < point.length; i++) {
          value += (long) cost[i] * point[i];
        }
        expected = Math.min(expected, value);
      }
      int i = 0;
      while (i < point.length && point[i] == upper[i]) {
        point[i++] = 0;
      }
      more = i < point.length;
      if (more) {
        point[i]++;
      }
    }
    assertThat(expected).isEqualTo(-10);
    boolean was = LinearRelaxation.restartSolvesOn;
    boolean bounds = LinearRelaxation.restartBoundsOn;
    boolean recut = LinearRelaxation.rootRecutOn;
    try {
      LinearRelaxation.restartSolvesOn = true;
      LinearRelaxation.restartBoundsOn = true;
      LinearRelaxation.rootRecutOn = true;
      Store store = new Store();
      IntVar[] x = new IntVar[upper.length];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 0, upper[i]);
      }
      List<LinearForm> rows = new ArrayList<>();
      for (int r = 0; r < weights.length; r++) {
        String relation = relations[r] == LinearForm.EQ ? "==" : ">=";
        store.impose(new LinearInt(x, weights[r], relation, rhs[r]));
        long[] w = Arrays.stream(weights[r]).asLongStream().toArray();
        rows.add(new LinearForm(x, w, rhs[r], relations[r]));
      }
      IntVar objective = new IntVar(store, "obj", -1000, 1000);
      IntVar[] vars = Arrays.copyOf(x, x.length + 1);
      vars[x.length] = objective;
      int[] w = Arrays.copyOf(cost, cost.length + 1);
      w[cost.length] = -1;
      store.impose(new LinearInt(vars, w, "==", 0));
      rows.add(new LinearForm(vars, Arrays.stream(w).asLongStream().toArray(), 0, LinearForm.EQ));
      LinearRelaxation relaxation = new LinearRelaxation(rows, objective, false);
      store.impose(relaxation);
      assertThat(store.consistency()).isTrue();
      // a search above the root, such as a slice of free search, which then ends
      store.setLevel(1);
      store.setLevel(2);
      relaxation.searchRoot(2);
      store.removeLevel(2);
      store.setLevel(1);
      store.removeLevel(1);
      store.setLevel(0);
      LcgSolver solver = new LcgSolver(store);
      assertThat(solver.minimize(objective)).isEqualTo(CdclSolver.SAT);
      assertThat(solver.value(objective)).isEqualTo(-10);
    } finally {
      LinearRelaxation.restartSolvesOn = was;
      LinearRelaxation.restartBoundsOn = bounds;
      LinearRelaxation.rootRecutOn = recut;
    }
  }

  /**
   * The first solve made a few levels above the root, over the bounds of the root (the relaxation
   * was suspended there, as by org.jacop.fz.lpProbe), holds below when those levels are removed,
   * and the root level of the relaxation goes down with it: it stayed at the level of the first
   * solve, where lazy clause generation then takes decisions, and with org.jacop.lp.rootRecut a
   * restart solve there cut over the bounds of those decisions (optimum 4 or 0 instead of -6).
   */
  @Test
  void theRootLevelFollowsAFirstSolveThatHoldsBelow() {
    int[] upper = {2, 3, 7, 5, 4, 6, 7, 4, 8};
    int[][] weights = {
      {0, 0, 0, 7, 4, 0, 3, 3, 2}, {-2, 0, 0, 0, 7, 0, 4, 5, 7}, {0, 1, -3, -3, 4, -1, -2, 5, 0}
    };
    int[] relations = {LinearForm.GE, LinearForm.EQ, LinearForm.LE};
    int[] rhs = {21, 11, 16};
    int[] cost = {-2, -4, 0, 2, 4, 2, 8, 2, 2};
    // the optimum by enumeration
    long expected = Long.MAX_VALUE;
    int[] point = new int[upper.length];
    for (boolean more = true; more; ) {
      boolean holds = true;
      for (int r = 0; r < weights.length && holds; r++) {
        long sum = 0;
        for (int i = 0; i < point.length; i++) {
          sum += (long) weights[r][i] * point[i];
        }
        holds =
            relations[r] == LinearForm.EQ
                ? sum == rhs[r]
                : relations[r] == LinearForm.GE ? sum >= rhs[r] : sum <= rhs[r];
      }
      if (holds) {
        long value = 0;
        for (int i = 0; i < point.length; i++) {
          value += (long) cost[i] * point[i];
        }
        expected = Math.min(expected, value);
      }
      int i = 0;
      while (i < point.length && point[i] == upper[i]) {
        point[i++] = 0;
      }
      more = i < point.length;
      if (more) {
        point[i]++;
      }
    }
    assertThat(expected).isEqualTo(-6);
    boolean was = LinearRelaxation.restartSolvesOn;
    boolean bounds = LinearRelaxation.restartBoundsOn;
    boolean recut = LinearRelaxation.rootRecutOn;
    try {
      LinearRelaxation.restartSolvesOn = true;
      LinearRelaxation.restartBoundsOn = true;
      LinearRelaxation.rootRecutOn = true;
      for (int depth = 1; depth <= 3; depth++) {
        Store store = new Store();
        IntVar[] x = new IntVar[upper.length];
        for (int i = 0; i < x.length; i++) {
          x[i] = new IntVar(store, "x" + i, 0, upper[i]);
        }
        List<LinearForm> rows = new ArrayList<>();
        for (int r = 0; r < weights.length; r++) {
          String relation =
              relations[r] == LinearForm.EQ ? "==" : relations[r] == LinearForm.GE ? ">=" : "<=";
          store.impose(new LinearInt(x, weights[r], relation, rhs[r]));
          long[] w = Arrays.stream(weights[r]).asLongStream().toArray();
          rows.add(new LinearForm(x, w, rhs[r], relations[r]));
        }
        IntVar objective = new IntVar(store, "obj", -1000, 1000);
        IntVar[] vars = Arrays.copyOf(x, x.length + 1);
        vars[x.length] = objective;
        int[] w = Arrays.copyOf(cost, cost.length + 1);
        w[cost.length] = -1;
        store.impose(new LinearInt(vars, w, "==", 0));
        rows.add(new LinearForm(vars, Arrays.stream(w).asLongStream().toArray(), 0, LinearForm.EQ));
        LinearRelaxation relaxation = new LinearRelaxation(rows, objective, false);
        store.impose(relaxation);
        relaxation.suspend(true);
        assertThat(store.consistency()).isTrue();
        store.setLevel(depth);
        relaxation.suspend(false);
        store.addChanged(relaxation);
        assertThat(store.consistency()).isTrue();
        while (store.level > 0) {
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
        }
        assertThat(relaxation.firstSolveLost()).isFalse();
        LcgSolver solver = new LcgSolver(store);
        assertThat(solver.minimize(objective)).as("depth %d", depth).isEqualTo(CdclSolver.SAT);
        assertThat(solver.value(objective)).as("depth %d", depth).isEqualTo(-6);
      }
    } finally {
      LinearRelaxation.restartSolvesOn = was;
      LinearRelaxation.restartBoundsOn = bounds;
      LinearRelaxation.rootRecutOn = recut;
    }
  }
}
