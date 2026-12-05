/*
 * FirstRunAboveRootTest.java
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

package org.jacop;

import static org.assertj.core.api.Assertions.fail;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.function.Function;
import java.util.function.IntFunction;
import java.util.function.Predicate;
import java.util.stream.Stream;
import org.jacop.ImposeGroundingHarness.Case;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.lp.LinearRelaxation;
import org.jacop.constraints.netflow.Arithmetic;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.search.free.RestartNoGoods;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

/**
 * Constraints whose first consistency runs under decisions that a backtrack then undoes.
 *
 * <p>A constraint imposed at the root may first be propagated at a deeper level, after decisions
 * made without propagation (through the API, or by a search that raises the level first). When that
 * level is removed, the store owes the constraint its first run again; the constraint must not keep
 * what it derived from the removed decisions (values taken as absent for good, terms or supports
 * activated then) nor lose the changes it had queued before. Each walk imposes the constraint of a
 * case at the root (or above it, and backtracks below its imposition, then imposes a fresh one),
 * makes random decisions on levels above without propagation, propagates, takes a few propagated
 * steps deeper, and backtracks below the level of the first run, several times. After every
 * consistency no solution within the decisions may be lost, and at the end a full search at the
 * current level and at the root must find exactly the brute-force solutions within the decisions.
 *
 * <p>Cases: those of {@link ImposeGroundingTest} (with {@link GlobalConstraintBruteForceTest}) and
 * of {@link ConsistencyChecker}, and constraints that neither imposes ({@link RestartNoGoods},
 * {@link LinearRelaxation}, {@link Arithmetic}). A third walk imposes the same constraint object
 * above the root, removes its level and imposes it again lower. A fourth builds the constraint
 * objects at a level above the root (constructors, and decompose() of decompositions, over the root
 * domains of the scope), removes that level and imposes the objects lower, also at the root.
 *
 * <pre>
 * mvn -Pmin -Pnocs -pl jacop-core -am test -Dtest=FirstRunAboveRootTest \
 *     -Dsurefire.failIfNoSpecifiedTests=false -Dsurefire.rerunFailingTestsCount=0 \
 *     -Dabove.cases=ConjunctionSum,Table -Dabove.trials=2000
 * </pre>
 */
class FirstRunAboveRootTest {

  /** Random instances per case; each instance is walked {@link #WALKS} times. */
  private static final int TRIALS = Integer.getInteger("above.trials", 24);

  private static final int WALKS = 4;

  /** Random instances per case in the walks whose propagation another constraint cuts short. */
  private static final int TRIP_TRIALS = Integer.getInteger("above.tripTrials", TRIALS);

  /** Random instances per case in the walks that impose the same object again lower. */
  private static final int AGAIN_TRIALS = Integer.getInteger("above.againTrials", TRIALS);

  /** Random instances per case in the walks that build the constraint objects above the root. */
  private static final int BUILT_TRIALS = Integer.getInteger("above.builtTrials", (TRIALS + 1) / 2);

  /** Prints per case how many instances were walked, e.g. {@code -Dabove.report=true}. */
  private static final boolean REPORT = Boolean.getBoolean("above.report");

  /** Comma-separated parts of case names to run, e.g. {@code -Dabove.cases=Table,GCC}. */
  private static final String FILTER = System.getProperty("above.cases", "");

  /** Nodes of one full search before it is given up. */
  private static final int SEARCH_NODES = 3000;

  /** Cases left out: a NoGood stays imposed at all levels once added (documented). */
  private static final List<String> EXCLUDED = List.of("NoGood");

  /** One instance: a store whose constraint is not imposed yet, and its relation. */
  private record Instance(
      Store store,
      IntVar[] x,
      int[][] domains,
      Predicate<int[]> relation,
      Runnable post,
      boolean canPostAgain,
      String description,
      IntFunction<Instance> above) {}

  static Stream<Arguments> cases() {
    List<Arguments> cases = new ArrayList<>();
    ImposeGroundingTest.cases()
        .forEach(
            a -> {
              @SuppressWarnings("unchecked")
              Function<Random, ImposeGroundingHarness.Case> generator =
                  (Function<Random, ImposeGroundingHarness.Case>) a.get()[1];
              Function<Long, Instance> make = seed -> grounding(generator.apply(new Random(seed)));
              cases.add(Arguments.of("grounding " + a.get()[0], make));
            });
    for (ConsistencyChecker.Case c : ConsistencyChecker.cases()) {
      Function<Long, Instance> make = seed -> checker(c, seed, 0);
      cases.add(Arguments.of("checker " + c.name(), make));
    }
    cases.add(extra("RestartNogoodStore", FirstRunAboveRootTest::restartNoGoods, false));
    cases.add(extra("LinearRelaxation", FirstRunAboveRootTest::linearRelaxation, false));
    cases.add(extra("ArithmeticFlow", r -> arithmetic(r, false), true));
    cases.add(extra("ArithmeticPrimitive", r -> arithmetic(r, true), true));
    return cases.stream()
        .filter(a -> EXCLUDED.stream().noneMatch(e -> a.get()[0].toString().contains(e)))
        .filter(
            a ->
                FILTER.isEmpty()
                    || Arrays.stream(FILTER.split(","))
                        .anyMatch(part -> a.get()[0].toString().contains(part)));
  }

  private static Arguments extra(String name, Function<Random, Case> generator, boolean again) {
    Function<Long, Instance> make =
        seed -> {
          Instance i = grounding(generator.apply(new Random(seed)));
          return again
              ? i
              : new Instance(
                  i.store(),
                  i.x(),
                  i.domains(),
                  i.relation(),
                  i.post(),
                  false,
                  i.description(),
                  null);
        };
    return Arguments.of("extra " + name, make);
  }

  /**
   * Nogoods of up to three literals of a {@link RestartNoGoods}, added at the root; none may hold
   * entirely (named so that the exclusion of NoGood leaves it in).
   */
  private static Case restartNoGoods(Random random) {
    int n = 3 + random.nextInt(2);
    int[][] d = ImposeGroundingCases.domains(random, n, 0, 2);
    int k = 1 + random.nextInt(5);
    int[][] at = new int[k][];
    int[][] values = new int[k][];
    for (int g = 0; g < k; g++) {
      int length = 1 + random.nextInt(3);
      at[g] = new int[length];
      values[g] = new int[length];
      for (int j = 0; j < length; j++) {
        at[g][j] = random.nextInt(n);
        values[g][j] = random.nextInt(3);
      }
    }
    int max = k + random.nextInt(2);
    return Case.of(
        d,
        (store, x) -> {
          RestartNoGoods nogoods = new RestartNoGoods(store, max, 3);
          store.impose(nogoods);
          for (int g = 0; g < k; g++) {
            IntVar[] v = Arrays.stream(at[g]).mapToObj(i -> x[i]).toArray(IntVar[]::new);
            nogoods.add(v, values[g], v.length);
          }
        },
        t -> {
          for (int g = 0; g < k; g++) {
            boolean all = true;
            for (int j = 0; j < at[g].length; j++) {
              all &= t[at[g][j]] == values[g][j];
            }
            if (all) {
              return false;
            }
          }
          return true;
        },
        "vars=" + Arrays.deepToString(at) + " values=" + Arrays.deepToString(values));
  }

  /**
   * Linear rows over x0..x(n-1) and cost = sum c x (last variable), with the linear relaxation of
   * the store, minimizing or maximizing the cost or without an objective.
   */
  private static Case linearRelaxation(Random random) {
    int n = 2 + random.nextInt(2);
    int rows = 1 + random.nextInt(2);
    int[][] w = new int[rows][n];
    int[] rhs = new int[rows];
    String[] rel = new String[rows];
    for (int r = 0; r < rows; r++) {
      for (int i = 0; i < n; i++) {
        w[r][i] = random.nextInt(6) - 2;
      }
      rhs[r] = random.nextInt(9) - 2;
      rel[r] = new String[] {"<=", ">=", "=="}[random.nextInt(3)];
    }
    int[] c = new int[n];
    int top = 0;
    for (int i = 0; i < n; i++) {
      c[i] = random.nextInt(4);
      top += 3 * c[i];
    }
    int[][] d = ImposeGroundingCases.domains(random, n, 0, 3);
    d = Arrays.copyOf(d, n + 1);
    d[n] = ImposeGroundingCases.domain(random, 0, top);
    int objective = random.nextInt(3);
    LinearRelaxation.Simplex simplex = LinearRelaxation.Simplex.values()[random.nextInt(3)];
    return Case.of(
        d,
        (store, x) -> {
          IntVar[] v = Arrays.copyOf(x, n);
          for (int r = 0; r < rows; r++) {
            store.impose(new LinearInt(v, w[r], rel[r], rhs[r]));
          }
          int[] cw = Arrays.copyOf(c, n + 1);
          cw[n] = -1;
          store.impose(new LinearInt(x, cw, "==", 0));
          LinearRelaxation lp =
              LinearRelaxation.of(store, objective == 0 ? null : x[n], objective == 2, simplex);
          if (lp != null) {
            store.impose(lp);
          }
        },
        t -> {
          int cost = 0;
          for (int i = 0; i < n; i++) {
            cost += c[i] * t[i];
          }
          if (cost != t[n]) {
            return false;
          }
          for (int r = 0; r < rows; r++) {
            int s = 0;
            for (int i = 0; i < n; i++) {
              s += w[r][i] * t[i];
            }
            boolean holds =
                switch (rel[r]) {
                  case "<=" -> s <= rhs[r];
                  case ">=" -> s >= rhs[r];
                  default -> s == rhs[r];
                };
            if (!holds) {
              return false;
            }
          }
          return true;
        },
        "w="
            + Arrays.deepToString(w)
            + " "
            + Arrays.toString(rel)
            + " rhs="
            + Arrays.toString(rhs)
            + " cost="
            + Arrays.toString(c)
            + " objective="
            + objective
            + " "
            + simplex);
  }

  /** Equations sum a x + c = 0 of the network-flow arithmetic, or of its primitive rows. */
  private static Case arithmetic(Random random, boolean primitive) {
    int n = 2 + random.nextInt(3);
    int m = 1 + random.nextInt(2);
    int[][] a = new int[m][n];
    int[] constant = new int[m];
    for (int e = 0; e < m; e++) {
      for (int i = 0; i < n; i++) {
        a[e][i] = random.nextInt(5) - 2;
      }
      a[e][random.nextInt(n)] = random.nextBoolean() ? 1 : -1;
      constant[e] = random.nextInt(7) - 3;
    }
    return Case.of(
        ImposeGroundingCases.domains(random, n, 0, 3),
        (store, x) -> {
          Arithmetic arithmetic = new Arithmetic();
          for (int e = 0; e < m; e++) {
            arithmetic.addEquation(x, a[e], constant[e]);
          }
          if (primitive) {
            arithmetic.primitiveDecomposition(store).forEach(store::impose);
          } else {
            store.imposeDecomposition(arithmetic);
          }
        },
        t -> {
          for (int e = 0; e < m; e++) {
            int s = constant[e];
            for (int i = 0; i < n; i++) {
              s += a[e][i] * t[i];
            }
            if (s != 0) {
              return false;
            }
          }
          return true;
        },
        "a=" + Arrays.deepToString(a) + " c=" + Arrays.toString(constant));
  }

  /**
   * The instance that imposes, at every post, the one constraint object that its own post made over
   * the root domains (imposed on level 1 and removed with it at once, so that the constructor sees
   * no decision), or null when that post imposes more than one constraint or makes variables, or
   * the store holds other constraints.
   */
  private static Instance again(Instance in) {
    Store store = in.store();
    // other constraints at the root (of a checker generator) would stay when this one is gone
    if (store.numberConstraints() != 0) {
      return null;
    }
    int vars = store.size();
    List<Constraint> imposed = new ArrayList<>();
    store.setLevel(1);
    store.recordModel(true);
    try {
      in.post().run();
    } catch (FailException e) {
      return null;
    } catch (IllegalStateException e) {
      // constraints that must be imposed at the root say so
      if (String.valueOf(e.getMessage()).contains("level 0")) {
        return null;
      }
      throw e;
    } finally {
      imposed.addAll(store.model());
      store.recordModel(false);
      store.removeLevel(1);
      store.setLevel(0);
    }
    if (imposed.size() != 1 || store.size() != vars) {
      return null;
    }
    Constraint c = imposed.get(0);
    return new Instance(
        store,
        in.x(),
        in.domains(),
        in.relation(),
        () -> store.impose(c),
        true,
        in.description() + " (same object)",
        null);
  }

  /**
   * The instance whose post builds its constraint objects (constructors, and decompose() of the
   * decompositions) at level k above the root, after decisions on a variable outside the scope, and
   * imposes those objects at every post on a lower level once level k is gone; null when the post
   * imposes a constraint without the store. The variables of the scope keep their root domains at
   * level k: a constructor that folds fixed variables (LinearInt) would otherwise build a
   * constraint that is only right below the decisions.
   */
  private static Instance builtAbove(Instance in, int k) {
    if (!(in.store() instanceof CaptureStore store) || store.numberConstraints() != 0) {
      return null;
    }
    List<Posted> posted = buildAt(store, k, in.post());
    if (posted == null) {
      return null;
    }
    return new Instance(
        store,
        in.x(),
        in.domains(),
        in.relation(),
        () -> posted.forEach(p -> p.impose(store)),
        true,
        in.description() + " (built at level " + k + ")",
        null);
  }

  /**
   * Runs a post at level k with the store capturing, then removes the levels: the constraints it
   * posted, built at level k and not imposed, or null.
   */
  static List<Posted> buildAt(CaptureStore store, int k, Runnable post) {
    IntVar pad = new IntVar(store, "pad" + store.size(), 0, k);
    int constraints = store.numberConstraints();
    List<Posted> posted = new ArrayList<>();
    for (int l = 1; l <= k; l++) {
      store.setLevel(l);
      pad.domain.in(l, pad, 0, k - l);
    }
    store.capture(posted);
    try {
      post.run();
    } catch (FailException e) {
      return null;
    } catch (IllegalStateException e) {
      // constraints that must be imposed at the root say so
      if (String.valueOf(e.getMessage()).contains("level 0")) {
        return null;
      }
      throw e;
    } finally {
      store.capture(null);
      for (int l = k; l > 0; l--) {
        store.removeLevel(l);
        store.setLevel(l - 1);
      }
    }
    // a constraint imposed without the store went with level k
    return posted.isEmpty() || store.numberConstraints() != constraints ? null : posted;
  }

  /** A constraint posted through a store, with its queue or -1 for its own. */
  record Posted(Constraint c, int queue) {
    void impose(Store store) {
      if (queue < 0) {
        store.impose(c);
      } else {
        store.impose(c, queue);
      }
    }
  }

  /**
   * A store that, while capturing, records the constraints posted through it instead of imposing
   * them (decompositions decompose and post their constraints, which are recorded).
   */
  static final class CaptureStore extends Store {
    private List<Posted> captured;

    void capture(List<Posted> into) {
      captured = into;
    }

    @Override
    public void impose(Constraint c) {
      if (captured != null) {
        captured.add(new Posted(c, -1));
      } else {
        super.impose(c);
      }
    }

    @Override
    public void impose(Constraint c, int queueIndex) {
      if (captured != null) {
        captured.add(new Posted(c, queueIndex));
      } else {
        super.impose(c, queueIndex);
      }
    }

    @Override
    public void imposeWithConsistency(Constraint c) {
      if (captured != null) {
        captured.add(new Posted(c, -1));
      } else {
        super.imposeWithConsistency(c);
      }
    }

    @Override
    public void imposeWithConsistency(Constraint c, int queueIndex) {
      if (captured != null) {
        captured.add(new Posted(c, queueIndex));
      } else {
        super.imposeWithConsistency(c, queueIndex);
      }
    }
  }

  private static Instance grounding(ImposeGroundingHarness.Case c) {
    Store store = new CaptureStore();
    int[][] d = c.domains();
    IntVar[] x = new IntVar[d.length];
    for (int i = 0; i < d.length; i++) {
      x[i] = new IntVar(store, "x" + i, domain(d[i], -1L));
    }
    Instance[] self = new Instance[1];
    self[0] =
        new Instance(
            store,
            x,
            d,
            c.semantics(),
            () -> c.impose().accept(store, x),
            true,
            c.description(),
            k -> builtAbove(self[0], k));
    return self[0];
  }

  /**
   * The instance of a checker case; the generator may impose other constraints at the root, so it
   * is posted once only. With k above 0 the generator runs at level k (as {@link #buildAt}) and
   * every post imposes the objects it built.
   */
  private static Instance checker(ConsistencyChecker.Case c, long seed, int k) {
    CaptureStore store = new CaptureStore();
    ConsistencyChecker.Model[] made = new ConsistencyChecker.Model[1];
    List<Posted> posted = null;
    if (k == 0) {
      made[0] = c.generator().apply(store, new Random(seed));
    } else {
      posted =
          buildAt(
              store,
              k,
              () -> {
                made[0] = c.generator().apply(store, new Random(seed));
                if (!made[0].repeats()) {
                  made[0].post(store);
                }
              });
      if (posted == null) {
        return null;
      }
    }
    ConsistencyChecker.Model m = made[0];
    if (m.repeats()) {
      return null;
    }
    IntVar[] x = m.vars();
    int[][] d = new int[x.length][];
    for (int i = 0; i < x.length; i++) {
      if (x[i].getSize() > 60) {
        return null;
      }
      d[i] = x[i].dom().toIntArray();
    }
    if (k > 0) {
      List<Posted> built = posted;
      return new Instance(
          store,
          x,
          d,
          m.relation(),
          () -> built.forEach(p -> p.impose(store)),
          true,
          m.constraint() + " (built at level " + k + ")",
          null);
    }
    return new Instance(
        store,
        x,
        d,
        m.relation(),
        () -> m.post(store),
        false,
        String.valueOf(m.constraint()),
        level -> checker(c, seed, level));
  }

  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void firstRunAboveTheRootIsUndoneByTheBacktrack(String name, Function<Long, Instance> make) {
    walkAll(name, make, false, false, TRIALS);
  }

  /**
   * The same walks, but some consistency calls above the root are cut short by another constraint
   * that fails after a few runs: the changes still queued for the constraint are dropped with the
   * queue, and the backtrack that follows must leave its incremental state consistent.
   */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void failureMidPropagationIsUndoneByTheBacktrack(String name, Function<Long, Instance> make) {
    walkAll(name + " (tripped)", make, true, false, TRIP_TRIALS);
  }

  /**
   * The constraint object is imposed above the root, its level is removed (with or without a
   * consistency call first) and the same object is imposed again on a lower level, several times.
   */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void sameObjectImposedAgainLower(String name, Function<Long, Instance> make) {
    Function<Long, Instance> same =
        seed -> {
          Instance in = make.apply(seed);
          // a case posted once only (nogoods added at the root) is left out
          return in == null || (name.startsWith("extra") && !in.canPostAgain()) ? null : again(in);
        };
    walkAll(name + " (again)", same, false, true, AGAIN_TRIALS);
  }

  /**
   * The constraint objects are built above the root (the constructors and decompositions run at a
   * level that is then removed), and imposed lower, at the root or above it, several times.
   */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void builtAboveImposedLower(String name, Function<Long, Instance> make) {
    Function<Long, Instance> built =
        seed -> {
          Instance in = make.apply(seed);
          return in == null || in.above() == null
              ? null
              : in.above().apply(1 + (int) Math.floorMod(seed, 3L));
        };
    walkAll(name + " (built above)", built, false, true, BUILT_TRIALS);
  }

  private static void walkAll(
      String name, Function<Long, Instance> make, boolean trip, boolean again, int trials) {
    Random random = new Random(name.hashCode());
    int walked = 0;
    int reimposed = 0;
    for (int trial = 0; trial < trials; trial++) {
      long seed = random.nextLong();
      Instance probe;
      try {
        probe = make.apply(seed);
      } catch (IllegalArgumentException e) {
        continue;
      }
      if (probe == null) {
        continue;
      }
      List<int[]> solutions = bruteForce(probe.domains(), probe.relation());
      if (solutions == null) {
        continue;
      }
      List<int[]> all = bruteForce(probe.domains(), t -> true);
      walked++;
      for (int w = 0; w < WALKS; w++) {
        long walkSeed = random.nextLong();
        Instance instance = w == 0 ? probe : make.apply(seed);
        Walk walk = new Walk(instance, solutions, all, new Random(walkSeed), name, trip, again);
        String failure = walk.run();
        reimposed += walk.imposes > 1 ? 1 : 0;
        if (failure != null) {
          fail(
              "%s instance %d walk %d: %s%n  trace: %s%n  case: %s domains=%s",
              name,
              seed,
              walkSeed,
              failure,
              walk.trace,
              instance.description(),
              Arrays.deepToString(instance.domains()));
        }
      }
    }
    if (REPORT) {
      System.out.printf(
          "walked %s: %d instances, %d walks imposed again%n", name, walked, reimposed);
    }
  }

  /** The value indices of the tuples that satisfy the relation, or null for a large box. */
  private static List<int[]> bruteForce(int[][] d, Predicate<int[]> relation) {
    long size = 1;
    for (int[] v : d) {
      size *= v.length;
      if (v.length == 0 || v.length > 60) {
        return null;
      }
    }
    if (size > 40000) {
      return null;
    }
    List<int[]> out = new ArrayList<>();
    int n = d.length;
    int[] index = new int[n];
    int[] value = new int[n];
    while (true) {
      for (int i = 0; i < n; i++) {
        value[i] = d[i][index[i]];
      }
      if (relation.test(value.clone())) {
        out.add(index.clone());
      }
      int k = n - 1;
      while (k >= 0 && ++index[k] == d[k].length) {
        index[k] = 0;
        k--;
      }
      if (k < 0) {
        return out;
      }
    }
  }

  private static IntervalDomain domain(int[] values, long mask) {
    IntervalDomain d = new IntervalDomain();
    for (int j = 0; j < values.length; j++) {
      if ((mask >> j & 1) != 0) {
        d.unionAdapt(values[j], values[j]);
      }
    }
    return d;
  }

  private static long maskOf(int[] values, IntVar x) {
    long m = 0;
    for (int j = 0; j < values.length; j++) {
      if (x.domain.contains(values[j])) {
        m |= 1L << j;
      }
    }
    return m;
  }

  /**
   * A constraint over the variables of an instance, run before the others, that fails at its given
   * run once armed, as another constraint of a model failing in the middle of propagation would.
   */
  private static final class Tripwire extends Constraint {
    private int countdown;
    private boolean fired;

    Tripwire(IntVar[] x) {
      numberId = 0;
      setScope(x);
    }

    void arm(int runs) {
      countdown = runs;
      fired = false;
    }

    void disarm() {
      countdown = 0;
      fired = false;
    }

    @Override
    public void consistency(Store store) {
      if (countdown > 0 && --countdown == 0) {
        fired = true;
        throw Store.failException;
      }
    }

    @Override
    public int getDefaultConsistencyPruningEvent() {
      return IntDomain.ANY;
    }

    @Override
    public String toString() {
      return "Tripwire";
    }
  }

  /** Thrown to end a walk with a failure. */
  private static final class Found extends RuntimeException {
    private static final long serialVersionUID = 1L;

    Found(String message) {
      super(message, null, false, false);
    }
  }

  /** One random walk over one instance. */
  private static final class Walk {
    private final Instance in;
    private final Store s;
    private final IntVar[] x;
    private final int[][] d;
    private final int n;
    private final List<int[]> solutions;
    private final List<int[]> all;
    private final Random r;
    private final boolean redundant;
    private final StringBuilder trace = new StringBuilder();
    // the values each level's decisions allow, per variable
    private final List<long[]> decided = new ArrayList<>();
    private boolean active;
    private int imposeLevel;
    // the level of the first consistency since the impose or the last backtrack below it; -1 when
    // the store owes the constraint its first run
    private int firstRunLevel = -1;
    private boolean dirty;
    private int nodes;
    // impose the same object again as soon as it is gone
    private final boolean again;
    // imposes that went through
    private int imposes;

    // fails a consistency call of the store after a few runs, or null
    private final Tripwire trip;

    Walk(
        Instance in,
        List<int[]> solutions,
        List<int[]> all,
        Random r,
        String name,
        boolean tripped,
        boolean again) {
      this.in = in;
      this.again = again;
      this.s = in.store();
      this.x = in.x();
      this.d = in.domains();
      this.n = d.length;
      this.solutions = solutions;
      this.all = all;
      this.r = r;
      // redundant constraints that do not check a complete assignment by design
      this.redundant = name.contains("DifferenceCycles") || name.contains("EnergyPrecedence");
      if (tripped) {
        trip = new Tripwire(x);
        trip.impose(s, 0);
      } else {
        trip = null;
      }
    }

    /** Returns null when the walk passed, or what went wrong. */
    String run() {
      long[] full = new long[n];
      Arrays.fill(full, -1L);
      decided.add(full);
      try {
        walk();
        return null;
      } catch (Found e) {
        return e.getMessage();
      } catch (IllegalStateException e) {
        // constraints that must be imposed at the root say so
        if (String.valueOf(e.getMessage()).contains("level 0")) {
          return null;
        }
        return "exception " + e;
      } catch (FailException e) {
        return "FailException out of a call that does not fail";
      } catch (RuntimeException e) {
        String at = Arrays.toString(e.getStackTrace());
        return "exception " + e + " at " + at.substring(0, Math.min(300, at.length()));
      }
    }

    private void walk() {
      if (r.nextInt(4) == 0 && !decide(1 + r.nextInt(2))) {
        return;
      }
      // above the root: the constraint goes with its level and a fresh one is imposed later
      if (in.canPostAgain() && (again || r.nextInt(4) == 0)) {
        for (int l = 1 + r.nextInt(2); l > 0; l--) {
          push();
          if (!decide(r.nextInt(3))) {
            return;
          }
        }
      }
      if (!impose() || (r.nextInt(3) == 0 && !decide(1 + r.nextInt(2)))) {
        return;
      }
      boolean failed = false;
      int rounds = 1 + r.nextInt(3);
      for (int round = 0; round < rounds; round++) {
        if (!active) {
          if (in.canPostAgain() && (again || r.nextBoolean())) {
            if (!impose()) {
              return;
            }
          } else {
            failed = !consistency("gone");
            break;
          }
        }
        if (firstRunLevel < 0 && r.nextInt(4) != 0) {
          failed = !firstRunAbove();
        } else {
          failed = !consistency("");
        }
        // propagated steps
        for (int k = failed ? 0 : r.nextInt(4); k > 0 && !failed; k--) {
          push();
          failed = !decide(1 + r.nextInt(2)) || !consistency("");
        }
        if (!failed && r.nextInt(3) == 0) {
          search();
        }
        if (s.level == 0) {
          break;
        }
        backtrack();
        failed = false;
        if (round == rounds - 1 && r.nextBoolean()) {
          failed =
              active && firstRunLevel < 0 && r.nextBoolean()
                  ? !firstRunAbove()
                  : !consistency("after backtrack");
        }
      }
      if (!failed && (dirty || (active && firstRunLevel < 0)) && !consistency("end")) {
        failed = true;
      }
      if (!failed) {
        search();
      }
      if (s.level > 0) {
        backTo(0);
        if (active && imposeLevel > 0) {
          active = false;
        } else if (active && firstRunLevel > 0) {
          firstRunLevel = -1;
        }
      }
      if (again && !active && !impose()) {
        return;
      }
      if (consistency("root")) {
        search();
      }
    }

    private void t(String m) {
      trace.append(m).append(';');
    }

    private void push() {
      s.setLevel(s.level + 1);
      decided.add(decided.get(decided.size() - 1).clone());
      t("level " + s.level);
    }

    private void backTo(int target) {
      for (int l = s.level; l > target; l--) {
        s.removeLevel(l);
        s.setLevel(l - 1);
      }
      while (decided.size() > target + 1) {
        decided.remove(decided.size() - 1);
      }
    }

    private boolean impose() {
      t("impose at " + s.level);
      active = true;
      imposeLevel = s.level;
      firstRunLevel = -1;
      long runs = s.consistencyRuns();
      try {
        in.post().run();
        imposes++;
      } catch (FailException e) {
        imposes++;
        t("fail");
        checkFailure();
        return false;
      }
      // an impose that propagates runs the first calls of the store at this level
      if (s.consistencyRuns() != runs) {
        firstRunLevel = s.level;
      }
      return true;
    }

    /** Decisions on levels above without propagation, then the first consistency. */
    private boolean firstRunAbove() {
      int depth = 1 + r.nextInt(3);
      for (int l = 0; l < depth; l++) {
        push();
        if (!decide(l == depth - 1 ? 1 + r.nextInt(2) : r.nextInt(3))) {
          return false;
        }
      }
      return consistency("first");
    }

    private void backtrack() {
      int target = r.nextInt(3) == 0 ? 0 : r.nextInt(s.level);
      t("back to " + target);
      backTo(target);
      dirty = false;
      if (active && target < imposeLevel) {
        active = false;
        t("gone");
      } else if (active && target < firstRunLevel) {
        firstRunLevel = -1;
      }
    }

    /** Random decisions at the current level; false when one fails. */
    private boolean decide(int count) {
      for (int c = 0; c < count; c++) {
        List<Integer> open = new ArrayList<>();
        for (int i = 0; i < n; i++) {
          if (!x[i].singleton()) {
            open.add(i);
          }
        }
        if (open.isEmpty()) {
          return true;
        }
        int i = open.get(r.nextInt(open.size()));
        long current = maskOf(d[i], x[i]);
        int[] bits = new int[Long.bitCount(current)];
        for (int j = 0, k = 0; j < 64; j++) {
          if ((current >> j & 1) != 0) {
            bits[k++] = j;
          }
        }
        long sub = 0;
        int split = 1 + r.nextInt(bits.length - 1);
        switch (r.nextInt(4)) {
          case 0 -> sub = 1L << bits[r.nextInt(bits.length)];
          case 1 -> sub = current & ~(1L << bits[r.nextInt(bits.length)]);
          case 2 -> {
            for (int j = split; j < bits.length; j++) {
              sub |= 1L << bits[j];
            }
          }
          default -> {
            for (int j = 0; j < split; j++) {
              sub |= 1L << bits[j];
            }
          }
        }
        t("x" + i + " in " + domain(d[i], sub));
        decided.get(s.level)[i] &= sub;
        dirty = true;
        try {
          x[i].domain.in(s.level, x[i], domain(d[i], sub));
        } catch (FailException e) {
          t("fail");
          checkFailure();
          return false;
        }
      }
      return true;
    }

    private boolean consistency(String why) {
      int level = s.level;
      t("consistency at " + level + (why.isEmpty() ? "" : " (" + why + ")"));
      // above the root another constraint may fail after a few runs of the queue
      boolean armed = trip != null && level > 0 && r.nextInt(3) == 0;
      if (armed) {
        trip.arm(1 + r.nextInt(4));
      }
      boolean ok = s.consistency();
      if (armed) {
        boolean fired = trip.fired;
        trip.disarm();
        if (fired) {
          t("tripped");
          dirty = false;
          if (active && firstRunLevel < 0) {
            firstRunLevel = s.level;
          }
          return false;
        }
      }
      if (s.level != level) {
        // the store raised the root before the consistency (after Alldistinct and others)
        decided.add(decided.get(decided.size() - 1).clone());
        t("raised to " + s.level);
      }
      dirty = false;
      if (active && firstRunLevel < 0) {
        firstRunLevel = s.level;
      }
      if (!ok) {
        t("fail");
        checkFailure();
      } else {
        checkPruning();
      }
      return ok;
    }

    private List<int[]> expected() {
      long[] masks = decided.get(s.level);
      List<int[]> out = new ArrayList<>();
      for (int[] t : active ? solutions : all) {
        boolean in = true;
        for (int i = 0; i < n && in; i++) {
          in = (masks[i] >> t[i] & 1) != 0;
        }
        if (in) {
          out.add(t);
        }
      }
      return out;
    }

    private String values(int[] t) {
      int[] v = new int[n];
      for (int i = 0; i < n; i++) {
        v[i] = d[i][t[i]];
      }
      return Arrays.toString(v);
    }

    private void checkFailure() {
      List<int[]> e = expected();
      if (!e.isEmpty()) {
        throw new Found("failed with solution " + values(e.get(0)) + " within the decisions");
      }
    }

    private void checkPruning() {
      for (int[] t : expected()) {
        for (int i = 0; i < n; i++) {
          if (!x[i].domain.contains(d[i][t[i]])) {
            throw new Found("lost solution " + values(t) + ": x" + i + " is " + x[i].dom());
          }
        }
      }
    }

    /** All solutions below the current level against brute force. */
    private void search() {
      t("search at " + s.level);
      nodes = 0;
      Set<String> found = new HashSet<>();
      int base = s.level;
      boolean complete = label(found);
      backTo(base);
      if (!complete) {
        return;
      }
      Set<String> want = new HashSet<>();
      for (int[] t : expected()) {
        want.add(values(t));
      }
      for (String w : want) {
        if (!found.contains(w)) {
          throw new Found("search lost solution " + w);
        }
      }
      for (String f : found) {
        if (!redundant && !want.contains(f)) {
          throw new Found("search accepted non-solution " + f);
        }
      }
    }

    private boolean label(Set<String> found) {
      if (++nodes > SEARCH_NODES) {
        return false;
      }
      if (!s.consistency()) {
        return true;
      }
      int pick = -1;
      for (int i = 0; i < n && pick < 0; i++) {
        if (!x[i].singleton()) {
          pick = i;
        }
      }
      if (pick < 0) {
        int[] v = new int[n];
        for (int i = 0; i < n; i++) {
          v[i] = x[i].value();
        }
        if (!active || in.relation().test(v.clone()) || completes()) {
          found.add(Arrays.toString(v));
        }
        return true;
      }
      for (int value : x[pick].dom().toIntArray()) {
        int level = s.level + 1;
        s.setLevel(level);
        boolean complete = true;
        try {
          x[pick].domain.in(level, x[pick], value, value);
          complete = label(found);
        } catch (FailException e) {
          // the value fails
        }
        backTo(level - 1);
        if (!complete) {
          return false;
        }
      }
      return true;
    }

    /** Whether the other variables of the store (auxiliary ones) have a consistent completion. */
    private boolean completes() {
      List<IntVar> rest = new ArrayList<>();
      for (int i = 0; i < s.size(); i++) {
        Var v = s.vars[i];
        if (v instanceof IntVar iv && !iv.singleton()) {
          rest.add(iv);
        }
      }
      int base = s.level;
      boolean result = rest.isEmpty() || complete(rest, 0, new int[] {0});
      backTo(base);
      return result;
    }

    private boolean complete(List<IntVar> rest, int k, int[] count) {
      if (++count[0] > 2000) {
        return false;
      }
      int next = k;
      while (next < rest.size() && rest.get(next).singleton()) {
        next++;
      }
      if (next == rest.size()) {
        return true;
      }
      IntVar v = rest.get(next);
      for (int value : v.dom().toIntArray()) {
        int level = s.level + 1;
        s.setLevel(level);
        boolean ok;
        try {
          v.domain.in(level, v, value, value);
          ok = s.consistency() && complete(rest, next + 1, count);
        } catch (FailException e) {
          ok = false;
        }
        backTo(level - 1);
        if (ok) {
          return true;
        }
      }
      return false;
    }
  }

  /**
   * The nogood store as FreeSearch uses it across calls: imposed and propagated at level 1 above a
   * root that may narrow between calls, nogoods added there after dives (with and without
   * propagation), then detached, level 1 removed, and reattached in the next call. Every search at
   * level 1 must find exactly the root tuples that no nogood forbids (no nogood is deleted).
   */
  @Test
  void restartNoGoodsDetachedAndReattachedKeepTheSolutions() {
    Random random = new Random(89);
    for (int run = 0; run < 25 * TRIALS; run++) {
      long seed = random.nextLong();
      String failure = reattachWalk(new Random(seed));
      if (failure != null) {
        fail("seed %d: %s", seed, failure);
      }
    }
  }

  private static String reattachWalk(Random r) {
    int n = 3 + r.nextInt(3);
    Store store = new Store();
    IntVar[] x = new IntVar[n];
    int[][] d = new int[n][];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 2);
      d[i] = new int[] {0, 1, 2};
    }
    int[] root = new int[n];
    Arrays.fill(root, 7);
    List<int[][]> goods = new ArrayList<>();
    Predicate<int[]> relation =
        t ->
            goods.stream()
                .noneMatch(g -> Arrays.equals(Arrays.stream(g[0]).map(i -> t[i]).toArray(), g[1]));
    RestartNoGoods nogoods = new RestartNoGoods(store, 1000, 3);
    StringBuilder trace = new StringBuilder();
    for (int call = 0; call < 4; call++) {
      if (r.nextInt(3) == 0) {
        int i = r.nextInt(n);
        int v = r.nextInt(3);
        boolean fix = r.nextBoolean();
        if (x[i].getSize() > 1 && x[i].domain.contains(v)) {
          if (fix) {
            x[i].domain.in(0, x[i], v, v);
            root[i] &= 1 << v;
          } else {
            x[i].domain.inComplement(0, x[i], v);
            root[i] &= ~(1 << v);
          }
          trace.append("root x").append(i).append(fix ? " = " : " != ").append(v).append(';');
        }
      }
      store.setLevel(1);
      store.impose(nogoods);
      boolean failed = false;
      if (call > 0) {
        trace.append("reattach;");
        try {
          nogoods.reattach();
        } catch (FailException e) {
          failed = true;
        }
      }
      for (int round = 0; round < 3 && !failed; round++) {
        if (!store.consistency()) {
          failed = true;
          break;
        }
        for (int k = r.nextInt(4), level = 2; k > 0; k--, level++) {
          store.setLevel(level);
          int i = r.nextInt(n);
          if (x[i].getSize() > 1) {
            int v = x[i].dom().getElementAt(r.nextInt(x[i].getSize()));
            trace
                .append("level ")
                .append(level)
                .append(" x")
                .append(i)
                .append(" = ")
                .append(v)
                .append(';');
            try {
              x[i].domain.in(level, x[i], v, v);
            } catch (FailException e) {
              break;
            }
          }
          if (r.nextInt(3) > 0 && !store.consistency()) {
            break;
          }
        }
        for (int l = store.level; l > 1; l--) {
          store.removeLevel(l);
          store.setLevel(l - 1);
        }
        for (int g = r.nextInt(3); g > 0 && !failed; g--) {
          int length = 1 + r.nextInt(3);
          int[] at = new int[length];
          int[] values = new int[length];
          IntVar[] v = new IntVar[length];
          for (int j = 0; j < length; j++) {
            at[j] = r.nextInt(n);
            values[j] = r.nextInt(3);
            v[j] = x[at[j]];
          }
          goods.add(new int[][] {at, values});
          trace
              .append("add ")
              .append(Arrays.toString(at))
              .append(Arrays.toString(values))
              .append(';');
          try {
            nogoods.add(v, values, length);
          } catch (FailException e) {
            failed = true;
          }
        }
      }
      // the solutions within the root domains of level 0
      int want = 0;
      for (int[] t : bruteForce(d, relation)) {
        boolean inRoot = true;
        for (int i = 0; i < n && inRoot; i++) {
          inRoot = (root[i] >> t[i] & 1) != 0;
        }
        want += inRoot ? 1 : 0;
      }
      int found = failed || !store.consistency() ? 0 : countAll(store, x, 0);
      if (found != want) {
        return "found " + found + " solutions, want " + want + "; trace: " + trace;
      }
      nogoods.detach();
      store.removeLevel(1);
      store.setLevel(0);
      trace.append("detach;");
    }
    return null;
  }

  private static int countAll(Store store, IntVar[] x, int k) {
    if (k == x.length) {
      return 1;
    }
    int count = 0;
    for (int v : x[k].dom().toIntArray()) {
      int level = store.level + 1;
      store.setLevel(level);
      try {
        x[k].domain.in(level, x[k], v, v);
        if (store.consistency()) {
          count += countAll(store, x, k + 1);
        }
      } catch (FailException e) {
        // the value fails
      }
      store.removeLevel(level);
      store.setLevel(level - 1);
    }
    return count;
  }
}
