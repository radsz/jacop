/*
 * FloatFirstRunAboveRootTest.java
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

package org.jacop.floats;

import static org.junit.jupiter.api.Assertions.fail;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.function.Function;
import java.util.function.IntFunction;
import java.util.stream.Stream;
import org.jacop.constraints.Constraint;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatIntervalDomain;
import org.jacop.floats.core.FloatVar;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

/**
 * Float constraints whose first consistency runs under decisions that a backtrack then undoes, the
 * float counterpart of {@code FirstRunAboveRootTest} in jacop-core.
 *
 * <p>The reference of an instance is a list of witnesses: boxes that each contain a real solution
 * (the grid solutions of {@link FloatImposeGroundingTest}, as points, and the witnesses that {@link
 * FloatPropagationFuzzTest} samples). Decisions narrow the bounds of a variable; a witness whose
 * box lies inside all decisions is alive. Each walk imposes the constraint at the root or above it,
 * makes decisions without propagation on the levels above, propagates, takes propagated steps
 * deeper and backtracks below the level of the first run, several times. After every consistency
 * every alive witness must still meet every domain (within the precision), a failure must have no
 * alive witness, and a descent into an alive witness box (widened by the precision) must not fail.
 * There is no exact comparison: a float constraint may keep points that are no solution. Four
 * walks: plain, with some consistency calls cut short by another constraint that fails after a few
 * runs, and with the same constraint object imposed above the root, removed with its level and
 * imposed again lower; a fourth builds the constraint objects above the root, removes that level
 * and imposes them lower.
 *
 * <pre>
 * mvn -Pmin -Pnocs -pl jacop-floats -am test -Dtest=FloatFirstRunAboveRootTest \
 *     -Dsurefire.failIfNoSpecifiedTests=false -Dsurefire.rerunFailingTestsCount=0 \
 *     -Dfloat.above.cases=PmulQeqR -Dfloat.above.trials=500
 * </pre>
 */
class FloatFirstRunAboveRootTest {

  /** Random instances per case; each instance is walked {@link #WALKS} times. */
  private static final int TRIALS = Integer.getInteger("float.above.trials", 16);

  /** Random instances per case in the walks that build the constraint objects above the root. */
  private static final int BUILT_TRIALS =
      Integer.getInteger("float.above.builtTrials", (TRIALS + 1) / 2);

  private static final int WALKS = 4;

  /** Comma-separated parts of case names to run, e.g. {@code -Dfloat.above.cases=Max}. */
  private static final String FILTER = System.getProperty("float.above.cases", "");

  /** Prints per case how many instances were walked, e.g. {@code -Dfloat.above.report=true}. */
  private static final boolean REPORT = Boolean.getBoolean("float.above.report");

  /** Witnesses kept per instance (spread over the list of all of them). */
  private static final int MAX_WITNESSES = 300;

  /** Alive witnesses descended into per search. */
  private static final int DESCENTS = 6;

  /** A box of doubles that contains a real solution. */
  private record Box(double[] lo, double[] hi) {
    @Override
    public String toString() {
      StringBuilder b = new StringBuilder("[");
      for (int i = 0; i < lo.length; i++) {
        b.append(i == 0 ? "" : ", ").append(lo[i]);
        if (lo[i] != hi[i]) {
          b.append("..").append(hi[i]);
        }
      }
      return b.append(']').toString();
    }
  }

  /** One instance: a store whose constraints are not imposed yet, and its witnesses. */
  private record Instance(
      Store store,
      Var[] x,
      List<Box> witnesses,
      Runnable post,
      String description,
      IntFunction<Instance> above) {}

  static Stream<Arguments> cases() {
    List<Arguments> cases = new ArrayList<>();
    FloatImposeGroundingTest.cases()
        .forEach(
            a -> {
              @SuppressWarnings("unchecked")
              Function<Random, FloatImposeGroundingHarness.Case> generator =
                  (Function<Random, FloatImposeGroundingHarness.Case>) a.get()[1];
              Function<Long, Instance> make = seed -> grid(generator.apply(new Random(seed)));
              cases.add(Arguments.of("grid " + a.get()[0], make));
            });
    FloatPropagationFuzzTest.cases()
        .forEach(
            a -> {
              FloatPropagationFuzzTest.Case c = (FloatPropagationFuzzTest.Case) a.get()[1];
              Function<Long, Instance> make = seed -> sampled(c, seed, 0);
              cases.add(Arguments.of("sampled " + a.get()[0], make));
            });
    return cases.stream()
        .filter(
            a ->
                FILTER.isEmpty()
                    || Arrays.stream(FILTER.split(","))
                        .anyMatch(part -> a.get()[0].toString().contains(part)));
  }

  /** A case of the grid harness: its grid solutions are the witnesses, as points. */
  private static Instance grid(FloatImposeGroundingHarness.Case c) {
    Store store = new CaptureStore();
    FloatImposeGroundingHarness.Spec[] specs = c.vars();
    int n = specs.length;
    Var[] x = new Var[n];
    long size = 1;
    for (int i = 0; i < n; i++) {
      FloatImposeGroundingHarness.Spec s = specs[i];
      double[] g = s.grid();
      size *= g.length;
      if (s.isFloat() && s.continuous()) {
        x[i] = new FloatVar(store, "x" + i, g[0], g[g.length - 1]);
      } else if (s.isFloat()) {
        FloatIntervalDomain d = new FloatIntervalDomain();
        for (double v : g) {
          d.unionAdapt(v, v);
        }
        x[i] = new FloatVar(store, "x" + i, d);
      } else {
        IntervalDomain d = new IntervalDomain();
        for (double v : g) {
          d.unionAdapt((int) v, (int) v);
        }
        x[i] = new IntVar(store, "x" + i, d);
      }
    }
    if (size > 40000) {
      return null;
    }
    List<Box> witnesses = new ArrayList<>();
    int[] index = new int[n];
    double[] p = new double[n];
    while (true) {
      for (int i = 0; i < n; i++) {
        p[i] = specs[i].grid()[index[i]];
      }
      if (c.semantics().test(p.clone())) {
        witnesses.add(new Box(p.clone(), p.clone()));
      }
      int k = n - 1;
      while (k >= 0 && ++index[k] == specs[k].grid().length) {
        index[k] = 0;
        k--;
      }
      if (k < 0) {
        break;
      }
    }
    Instance[] self = new Instance[1];
    self[0] =
        new Instance(
            store,
            x,
            spread(witnesses),
            () -> store.impose(c.build().apply(x)),
            c.description(),
            k -> builtAbove(self[0], k));
    return self[0];
  }

  /** A case of the propagation fuzz test, with the witnesses it samples in its box. */
  private static Instance sampled(FloatPropagationFuzzTest.Case c, long seed, int k) {
    Random random = new Random(seed);
    FloatPropagationFuzzTest.Trial t =
        new FloatPropagationFuzzTest.Trial(c, FloatPropagationFuzzTest.Wrap.PLAIN);
    FloatPropagationFuzzTest.Witness seedPoint = FloatPropagationFuzzTest.seedPoint(t, random);
    if (seedPoint == null) {
      return null;
    }
    FloatPropagationFuzzTest.buildBox(t, seedPoint, random);
    FloatPropagationFuzzTest.sampleWitnesses(t, seedPoint, random);
    if (t.witnesses.isEmpty()) {
      return null;
    }
    Constraint[] constraints;
    IntVar pad = k > 0 ? raise(t.store, k) : null;
    try {
      constraints = FloatPropagationFuzzTest.wrapped(t);
    } catch (IllegalArgumentException e) {
      return null;
    } finally {
      if (pad != null) {
        lower(t.store, k);
      }
    }
    List<Box> witnesses = new ArrayList<>();
    for (FloatPropagationFuzzTest.Witness w : t.witnesses) {
      witnesses.add(new Box(w.lo(), w.hi()));
    }
    Store store = t.store;
    return new Instance(
        store,
        t.vars,
        spread(witnesses),
        () -> {
          for (Constraint built : constraints) {
            store.impose(built);
          }
        },
        Arrays.toString(constraints) + (k > 0 ? " (built at level " + k + ")" : ""),
        k > 0 ? null : level -> sampled(c, seed, level));
  }

  private static List<Box> spread(List<Box> all) {
    if (all.size() <= MAX_WITNESSES) {
      return all;
    }
    List<Box> out = new ArrayList<>();
    for (int k = 0; k < MAX_WITNESSES; k++) {
      out.add(all.get((int) ((long) k * all.size() / MAX_WITNESSES)));
    }
    return out;
  }

  /**
   * The instance that imposes, at every post, the one constraint object that its own post made over
   * the root domains (imposed on level 1 and removed with it at once), or null when that post
   * imposes more than one constraint or makes variables.
   */
  private static Instance again(Instance in) {
    Store store = in.store();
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
        in.witnesses(),
        () -> store.impose(c),
        in.description() + " (same object)",
        null);
  }

  /**
   * Raises the store to level k with decisions on a new variable outside every scope: the variables
   * of the instance keep their root domains, so a constructor that reads them builds the constraint
   * of the root.
   */
  private static IntVar raise(Store store, int k) {
    IntVar pad = new IntVar(store, "pad" + store.size(), 0, k);
    for (int l = 1; l <= k; l++) {
      store.setLevel(l);
      pad.domain.in(l, pad, 0, k - l);
    }
    return pad;
  }

  private static void lower(Store store, int k) {
    for (int l = k; l > 0; l--) {
      store.removeLevel(l);
      store.setLevel(l - 1);
    }
  }

  /**
   * The instance whose post builds its constraint objects at level k above the root (see {@link
   * #raise}) and imposes those objects at every post on a lower level once level k is gone; null
   * when the post imposes a constraint without the store.
   */
  private static Instance builtAbove(Instance in, int k) {
    if (!(in.store() instanceof CaptureStore store) || store.numberConstraints() != 0) {
      return null;
    }
    raise(store, k);
    int constraints = store.numberConstraints();
    List<Constraint> posted = new ArrayList<>();
    store.captured = posted;
    try {
      in.post().run();
    } catch (FailException e) {
      return null;
    } catch (IllegalStateException e) {
      if (String.valueOf(e.getMessage()).contains("level 0")) {
        return null;
      }
      throw e;
    } finally {
      store.captured = null;
      lower(store, k);
    }
    // a constraint imposed without the store went with level k
    if (posted.isEmpty() || store.numberConstraints() != constraints) {
      return null;
    }
    return new Instance(
        store,
        in.x(),
        in.witnesses(),
        () -> posted.forEach(store::impose),
        in.description() + " (built at level " + k + ")",
        null);
  }

  /** A store that, while capturing, records the constraints posted through it, not imposed. */
  private static final class CaptureStore extends Store {
    private List<Constraint> captured;

    @Override
    public void impose(Constraint c) {
      if (captured != null) {
        captured.add(c);
      } else {
        super.impose(c);
      }
    }

    @Override
    public void impose(Constraint c, int queueIndex) {
      if (captured != null) {
        captured.add(c);
      } else {
        super.impose(c, queueIndex);
      }
    }
  }

  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void firstRunAboveTheRootIsUndoneByTheBacktrack(String name, Function<Long, Instance> make) {
    walkAll(name, make, false, false);
  }

  /** The same walks, with some consistency calls above the root cut short by a failure. */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void failureMidPropagationIsUndoneByTheBacktrack(String name, Function<Long, Instance> make) {
    // EquationSystem takes the derivatives of every constraint on its variables, the tripwire too
    if (name.contains("EquationSystem")) {
      return;
    }
    walkAll(name + " (tripped)", make, true, false);
  }

  /** The constraint object is imposed above the root, removed with its level and imposed lower. */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void sameObjectImposedAgainLower(String name, Function<Long, Instance> make) {
    walkAll(
        name + " (again)",
        seed -> {
          Instance in = make.apply(seed);
          return in == null ? null : again(in);
        },
        false,
        true);
  }

  /**
   * The constraint objects are built above the root (the constructors run at a level that is then
   * removed), and imposed lower, at the root or above it, several times.
   */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void builtAboveImposedLower(String name, Function<Long, Instance> make) {
    walkAll(
        name + " (built above)",
        seed -> {
          Instance in = make.apply(seed);
          return in == null || in.above() == null
              ? null
              : in.above().apply(1 + (int) Math.floorMod(seed, 3L));
        },
        false,
        true,
        BUILT_TRIALS);
  }

  private static void walkAll(
      String name, Function<Long, Instance> make, boolean trip, boolean again) {
    walkAll(name, make, trip, again, TRIALS);
  }

  private static void walkAll(
      String name, Function<Long, Instance> make, boolean trip, boolean again, int trials) {
    Random random = new Random(name.hashCode());
    int walked = 0;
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
      walked++;
      for (int w = 0; w < WALKS; w++) {
        long walkSeed = random.nextLong();
        Instance instance = w == 0 ? probe : make.apply(seed);
        Walk walk = new Walk(instance, new Random(walkSeed), trip, again);
        String failure = walk.run();
        if (failure != null) {
          fail(
              String.format(
                  "%s instance %d walk %d: %s%n  trace: %s%n  case: %s",
                  name, seed, walkSeed, failure, walk.trace, instance.description()));
        }
      }
    }
    if (REPORT) {
      System.out.printf("walked %s: %d instances%n", name, walked);
    }
  }

  /**
   * A constraint over the variables of an instance, run before the others, that fails at its given
   * run once armed, as another constraint of a model failing in the middle of propagation would.
   */
  private static final class Tripwire extends Constraint {
    private int countdown;
    private boolean fired;

    Tripwire(Var[] x) {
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
    public int getConsistencyPruningEvent(Var var) {
      return var instanceof FloatVar ? FloatDomain.ANY : IntDomain.ANY;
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
    private final Var[] x;
    private final int n;
    private final Random r;
    private final StringBuilder trace = new StringBuilder();
    // the bounds each level's decisions allow, per variable
    private final List<double[][]> decided = new ArrayList<>();
    private boolean active;
    private int imposeLevel;
    // the level of the first consistency since the impose or the last backtrack below it; -1 when
    // the store owes the constraint its first run
    private int firstRunLevel = -1;
    private boolean dirty;
    private final boolean again;
    private final Tripwire trip;

    Walk(Instance in, Random r, boolean tripped, boolean again) {
      this.in = in;
      this.again = again;
      this.s = in.store();
      this.x = in.x();
      this.n = x.length;
      this.r = r;
      if (tripped) {
        trip = new Tripwire(x);
        trip.impose(s, 0);
      } else {
        trip = null;
      }
    }

    /** Returns null when the walk passed, or what went wrong. */
    String run() {
      double[] lo = new double[n];
      double[] hi = new double[n];
      Arrays.fill(lo, Double.NEGATIVE_INFINITY);
      Arrays.fill(hi, Double.POSITIVE_INFINITY);
      decided.add(new double[][] {lo, hi});
      try {
        walk();
        return null;
      } catch (Found e) {
        return e.getMessage();
      } catch (IllegalStateException e) {
        if (String.valueOf(e.getMessage()).contains("level 0")) {
          return null;
        }
        return "exception " + e;
      } catch (FailException e) {
        return "FailException out of a call that does not fail";
      } catch (RuntimeException | StackOverflowError e) {
        String at = Arrays.toString(e.getStackTrace());
        return "exception " + e + " at " + at.substring(0, Math.min(300, at.length()));
      }
    }

    private void walk() {
      if (r.nextInt(4) == 0 && !decide(1 + r.nextInt(2))) {
        return;
      }
      if (again || r.nextInt(4) == 0) {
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
          if (again || r.nextBoolean()) {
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
        for (int k = failed ? 0 : r.nextInt(4); k > 0 && !failed; k--) {
          push();
          failed = !decide(1 + r.nextInt(2)) || !consistency("");
        }
        if (!failed && r.nextInt(3) == 0) {
          descend();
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
        descend();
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
        descend();
      }
    }

    private void t(String m) {
      trace.append(m).append(';');
    }

    private double[][] bounds() {
      return decided.get(s.level);
    }

    private void push() {
      s.setLevel(s.level + 1);
      double[][] b = decided.get(decided.size() - 1);
      decided.add(new double[][] {b[0].clone(), b[1].clone()});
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
      } catch (FailException e) {
        t("fail");
        checkFailure();
        return false;
      }
      if (s.consistencyRuns() != runs) {
        firstRunLevel = s.level;
      }
      return true;
    }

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

    private static double min(Var v) {
      return v instanceof IntVar iv ? iv.min() : ((FloatVar) v).min();
    }

    private static double max(Var v) {
      return v instanceof IntVar iv ? iv.max() : ((FloatVar) v).max();
    }

    /** Random bound decisions at the current level; false when one fails. */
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
        double lo = min(x[i]);
        double hi = max(x[i]);
        // a cut at the edge of a witness keeps it alive now and then
        double cut;
        List<Box> alive = alive();
        if (!alive.isEmpty() && r.nextBoolean()) {
          Box w = alive.get(r.nextInt(alive.size()));
          cut = r.nextBoolean() ? w.lo()[i] : w.hi()[i];
        } else if (x[i] instanceof IntVar iv) {
          cut = iv.dom().getElementAt(r.nextInt(iv.getSize()));
        } else {
          cut = lo + (hi - lo) * r.nextDouble();
        }
        int kind = r.nextInt(3);
        double dlo = kind == 1 ? lo : cut;
        double dhi = kind == 2 ? hi : cut;
        if (kind == 0 && !alive.isEmpty() && x[i] instanceof FloatVar && r.nextBoolean()) {
          Box w = alive.get(r.nextInt(alive.size()));
          dlo = w.lo()[i];
          dhi = w.hi()[i];
        }
        if (dlo > dhi) {
          continue;
        }
        t(x[i].id() + " in " + dlo + ".." + dhi);
        double[][] b = bounds();
        b[0][i] = Math.max(b[0][i], dlo);
        b[1][i] = Math.min(b[1][i], dhi);
        dirty = true;
        try {
          if (x[i] instanceof IntVar iv) {
            iv.domain.in(s.level, iv, (int) Math.ceil(dlo), (int) Math.floor(dhi));
          } else {
            FloatVar f = (FloatVar) x[i];
            f.domain.in(s.level, f, dlo, dhi);
          }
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
      boolean armed = trip != null && level > 0 && r.nextInt(3) == 0;
      if (armed) {
        trip.arm(1 + r.nextInt(4));
      }
      boolean ok;
      try {
        ok = s.consistency();
      } catch (FailException e) {
        ok = false;
      }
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
        double[][] b = decided.get(decided.size() - 1);
        decided.add(new double[][] {b[0].clone(), b[1].clone()});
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

    /** The witnesses inside the decisions, or none when the constraint is not imposed. */
    private List<Box> alive() {
      List<Box> out = new ArrayList<>();
      if (!active) {
        return out;
      }
      double[][] b = bounds();
      for (Box w : in.witnesses()) {
        boolean inside = true;
        for (int i = 0; i < n && inside; i++) {
          inside = w.lo()[i] >= b[0][i] && w.hi()[i] <= b[1][i];
        }
        if (inside) {
          out.add(w);
        }
      }
      return out;
    }

    private void checkFailure() {
      List<Box> a = alive();
      if (!a.isEmpty()) {
        throw new Found("failed with the solution in " + a.get(0) + " within the decisions");
      }
    }

    private void checkPruning() {
      double slack = FloatDomain.precision();
      for (Box w : alive()) {
        for (int i = 0; i < n; i++) {
          if (!meets(x[i], w.lo()[i], w.hi()[i], slack)) {
            throw new Found("lost the solution in " + w + ": " + x[i]);
          }
        }
      }
    }

    private static boolean meets(Var v, double lo, double hi, double slack) {
      if (v instanceof IntVar iv) {
        for (int k = (int) Math.ceil(lo); k <= hi; k++) {
          if (iv.domain.contains(k)) {
            return true;
          }
        }
        return false;
      }
      FloatDomain d = ((FloatVar) v).dom();
      for (int k = 0; k < d.noIntervals(); k++) {
        if (lo <= d.rightElement(k) + slack && d.leftElement(k) - slack <= hi) {
          return true;
        }
      }
      return false;
    }

    /** Restricts the variables to a few alive witness boxes in turn; none may fail. */
    private void descend() {
      List<Box> a = alive();
      if (a.isEmpty()) {
        return;
      }
      t("descend at " + s.level);
      int base = s.level;
      double slack = FloatDomain.precision();
      for (int k = 0; k < DESCENTS && k < a.size(); k++) {
        Box w = a.get(r.nextInt(a.size()));
        int level = base + 1;
        s.setLevel(level);
        boolean ok;
        try {
          for (int i = 0; i < n; i++) {
            if (x[i] instanceof IntVar iv) {
              iv.domain.in(level, iv, (int) Math.ceil(w.lo()[i]), (int) Math.floor(w.hi()[i]));
            } else {
              FloatVar f = (FloatVar) x[i];
              double lo = Math.max(w.lo()[i] - slack, f.min());
              double hi = Math.min(w.hi()[i] + slack, f.max());
              f.domain.in(level, f, Math.min(lo, hi), Math.max(lo, hi));
            }
          }
          ok = s.consistency();
        } catch (FailException e) {
          ok = false;
        }
        backTo(base);
        if (!ok) {
          throw new Found("descent into the solution in " + w + " failed");
        }
      }
    }
  }
}
