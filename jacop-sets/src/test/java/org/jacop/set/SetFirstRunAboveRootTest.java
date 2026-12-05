/*
 * SetFirstRunAboveRootTest.java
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

package org.jacop.set;

import static org.junit.jupiter.api.Assertions.fail;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeSet;
import java.util.function.Function;
import java.util.function.Predicate;
import java.util.stream.Stream;
import org.jacop.constraints.Constraint;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetDomain;
import org.jacop.set.core.SetVar;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

/**
 * Set constraints whose first consistency runs under decisions that a backtrack then undoes, the
 * set counterpart of {@code FirstRunAboveRootTest} in jacop-core.
 *
 * <p>Each walk imposes the constraint of a case (from {@link SetImposeGroundingTest}, {@link
 * SetConsistencyCases} and {@link SetPrimitiveGroundingCases}) at the root or above it, makes
 * random decisions without propagation on the levels above (an int variable fixed, removed or
 * bounded; a set variable fixed, given an element, denied one or a cardinality range), propagates,
 * takes propagated steps deeper and backtracks below the level of the first run, several times.
 * After every consistency no solution within the decisions may be lost, and a full search at the
 * current level and at the root must find exactly the brute-force solutions within the decisions.
 * Four walks: plain, with some consistency calls cut short by another constraint that fails after a
 * few runs, and with the same constraint object imposed above the root, removed with its level and
 * imposed again lower; a fourth builds the constraint objects above the root, removes that level
 * and imposes them lower.
 *
 * <pre>
 * mvn -Pmin -Pnocs -pl jacop-sets -am test -Dtest=SetFirstRunAboveRootTest \
 *     -Dsurefire.failIfNoSpecifiedTests=false -Dsurefire.rerunFailingTestsCount=0 \
 *     -Dset.above.cases=Match,ElementSet -Dset.above.trials=500
 * </pre>
 */
class SetFirstRunAboveRootTest {

  /** Random instances per case; each instance is walked {@link #WALKS} times. */
  private static final int TRIALS = Integer.getInteger("set.above.trials", 40);

  /** Random instances per case in the walks that build the constraint objects above the root. */
  private static final int BUILT_TRIALS =
      Integer.getInteger("set.above.builtTrials", (TRIALS + 1) / 2);

  private static final int WALKS = 4;

  /** Comma-separated parts of case names to run, e.g. {@code -Dset.above.cases=Match}. */
  private static final String FILTER = System.getProperty("set.above.cases", "");

  /** Prints per case how many instances were walked, e.g. {@code -Dset.above.report=true}. */
  private static final boolean REPORT = Boolean.getBoolean("set.above.report");

  /** Nodes of one full search before it is given up. */
  private static final int SEARCH_NODES = 3000;

  /** One instance: a store whose constraint is not imposed yet, and its relation on indices. */
  private record Instance(
      Store store,
      Var[] x,
      List<Object>[] values,
      Predicate<int[]> relation,
      Runnable post,
      String description) {}

  static Stream<Arguments> cases() {
    List<Arguments> cases = new ArrayList<>();
    Stream.concat(SetImposeGroundingTest.cases(), SetConsistencyCases.cases())
        .forEach(
            a -> {
              @SuppressWarnings("unchecked")
              Function<Random, SetImposeGroundingHarness.Case> generator =
                  (Function<Random, SetImposeGroundingHarness.Case>) a.get()[1];
              Function<Long, Instance> make = seed -> grounding(generator.apply(new Random(seed)));
              cases.add(Arguments.of("grounding " + a.get()[0], make));
            });
    SetPrimitiveGroundingCases.cases()
        .forEach(
            a -> {
              @SuppressWarnings("unchecked")
              Function<Random, SetPrimitiveGroundingHarness.Case> generator =
                  (Function<Random, SetPrimitiveGroundingHarness.Case>) a.get()[1];
              Function<Long, Instance> make = seed -> primitive(generator.apply(new Random(seed)));
              cases.add(Arguments.of("primitive " + a.get()[0], make));
            });
    return cases.stream()
        .filter(
            a ->
                FILTER.isEmpty()
                    || Arrays.stream(FILTER.split(","))
                        .anyMatch(part -> a.get()[0].toString().contains(part)));
  }

  private static IntervalDomain domain(int[] values) {
    IntervalDomain d = new IntervalDomain();
    for (int v : values) {
      d.unionAdapt(v, v);
    }
    return d;
  }

  @SuppressWarnings("unchecked")
  private static Instance grounding(SetImposeGroundingHarness.Case c) {
    Store store = new CaptureStore();
    int n = c.vars().length;
    Var[] x = new Var[n];
    List<Object>[] values = new List[n];
    for (int i = 0; i < n; i++) {
      SetImposeGroundingHarness.Spec spec = c.vars()[i];
      values[i] = new ArrayList<>();
      if (spec.isSet()) {
        x[i] =
            new SetVar(store, "s" + i, new BoundSetDomain(domain(spec.glb()), domain(spec.lub())));
        values[i].addAll(spec.values());
      } else {
        x[i] = new IntVar(store, "x" + i, domain(spec.ints()));
        for (int v : spec.ints()) {
          values[i].add(v);
        }
      }
    }
    Predicate<int[]> relation =
        t -> {
          int[][] a = new int[n][];
          for (int i = 0; i < n; i++) {
            Object o = values[i].get(t[i]);
            a[i] = o instanceof Integer v ? new int[] {v} : (int[]) o;
          }
          return c.semantics().test(new SetImposeGroundingHarness.Assignment(a));
        };
    return new Instance(
        store, x, values, relation, () -> c.impose().apply(store, x), c.description());
  }

  @SuppressWarnings("unchecked")
  private static Instance primitive(SetPrimitiveGroundingHarness.Case c) {
    Store store = new CaptureStore();
    int n = c.specs().length;
    Var[] x = new Var[n];
    List<Object>[] values = new List[n];
    for (int i = 0; i < n; i++) {
      SetPrimitiveGroundingHarness.Spec spec = c.specs()[i];
      values[i] = new ArrayList<>();
      if (spec.isSet()) {
        boolean card = spec.cardMin() > 0 || spec.cardMax() != Integer.MAX_VALUE;
        BoundSetDomain d =
            card
                ? new BoundSetDomain(
                    domain(spec.glb()),
                    domain(spec.lub()),
                    new IntervalDomain(spec.cardMin(), Math.min(spec.cardMax(), spec.lub().length)))
                : new BoundSetDomain(domain(spec.glb()), domain(spec.lub()));
        x[i] = new SetVar(store, "s" + i, d);
        for (int code : spec.values()) {
          SortedSet<Integer> s = (SortedSet<Integer>) spec.decode(code);
          values[i].add(s.stream().mapToInt(Integer::intValue).toArray());
        }
      } else {
        x[i] = new IntVar(store, "x" + i, domain(spec.ints()));
        for (int v : spec.ints()) {
          values[i].add(v);
        }
      }
    }
    Predicate<int[]> relation =
        t -> {
          Object[] a = new Object[n];
          for (int i = 0; i < n; i++) {
            Object o = values[i].get(t[i]);
            if (o instanceof int[] elements) {
              SortedSet<Integer> s = new TreeSet<>();
              for (int e : elements) {
                s.add(e);
              }
              a[i] = s;
            } else {
              a[i] = o;
            }
          }
          return c.semantics().test(a);
        };
    return new Instance(
        store, x, values, relation, () -> c.impose().accept(store, x), c.description());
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
        in.values(),
        in.relation(),
        () -> store.impose(c),
        in.description() + " (same object)");
  }

  /**
   * The instance whose post builds its constraint objects (constructors, and decompose() of the
   * decompositions) at level k above the root, after decisions on a variable outside the scope, and
   * imposes those objects at every post on a lower level once level k is gone; null when the post
   * imposes a constraint without the store. The variables of the scope keep their root domains at
   * level k, so a constructor that reads them builds the constraint of the root.
   */
  private static Instance builtAbove(Instance in, int k) {
    if (!(in.store() instanceof CaptureStore store) || store.numberConstraints() != 0) {
      return null;
    }
    IntVar pad = new IntVar(store, "pad", 0, k);
    int constraints = store.numberConstraints();
    List<Constraint> posted = new ArrayList<>();
    for (int l = 1; l <= k; l++) {
      store.setLevel(l);
      pad.domain.in(l, pad, 0, k - l);
    }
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
      for (int l = k; l > 0; l--) {
        store.removeLevel(l);
        store.setLevel(l - 1);
      }
    }
    // a constraint imposed without the store went with level k
    if (posted.isEmpty() || store.numberConstraints() != constraints) {
      return null;
    }
    return new Instance(
        store,
        in.x(),
        in.values(),
        in.relation(),
        () -> posted.forEach(store::impose),
        in.description() + " (built at level " + k + ")");
  }

  /**
   * A store that, while capturing, records the constraints posted through it instead of imposing
   * them (decompositions decompose and post their constraints, which are recorded).
   */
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

    @Override
    public void imposeWithConsistency(Constraint c) {
      if (captured != null) {
        captured.add(c);
      } else {
        super.imposeWithConsistency(c);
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
   * The constraint objects are built above the root (the constructors and decompositions run at a
   * level that is then removed), and imposed lower, at the root or above it, several times.
   */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void builtAboveImposedLower(String name, Function<Long, Instance> make) {
    walkAll(
        name + " (built above)",
        seed -> {
          Instance in = make.apply(seed);
          return in == null ? null : builtAbove(in, 1 + (int) Math.floorMod(seed, 3L));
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
      List<int[]> solutions = bruteForce(probe.values(), probe.relation());
      if (solutions == null) {
        continue;
      }
      List<int[]> all = bruteForce(probe.values(), t -> true);
      walked++;
      for (int w = 0; w < WALKS; w++) {
        long walkSeed = random.nextLong();
        Instance instance = w == 0 ? probe : make.apply(seed);
        Walk walk = new Walk(instance, solutions, all, new Random(walkSeed), trip, again);
        String failure = walk.run();
        if (failure != null) {
          fail(
              String.format(
                  "%s instance %d walk %d: %s%n  trace: %s%n  case: %s values=%s",
                  name,
                  seed,
                  walkSeed,
                  failure,
                  walk.trace,
                  instance.description(),
                  show(instance.values())));
        }
      }
    }
    if (REPORT) {
      System.out.printf("walked %s: %d instances%n", name, walked);
    }
  }

  private static String show(List<Object>[] values) {
    StringBuilder b = new StringBuilder();
    for (List<Object> v : values) {
      b.append('[');
      for (Object o : v) {
        b.append(show(o)).append(' ');
      }
      b.append(']');
    }
    return b.toString();
  }

  private static String show(Object value) {
    return value instanceof int[] a ? Arrays.toString(a) : String.valueOf(value);
  }

  /** The value indices of the tuples that satisfy the relation, or null for a large box. */
  private static List<int[]> bruteForce(List<Object>[] d, Predicate<int[]> relation) {
    long size = 1;
    for (List<Object> v : d) {
      size *= v.size();
      if (v.isEmpty() || v.size() > 60) {
        return null;
      }
    }
    if (size > 40000) {
      return null;
    }
    List<int[]> out = new ArrayList<>();
    int n = d.length;
    int[] index = new int[n];
    while (true) {
      if (relation.test(index.clone())) {
        out.add(index.clone());
      }
      int k = n - 1;
      while (k >= 0 && ++index[k] == d[k].size()) {
        index[k] = 0;
        k--;
      }
      if (k < 0) {
        return out;
      }
    }
  }

  private static boolean allows(Var v, Object value) {
    if (v instanceof IntVar iv) {
      return iv.domain.contains((Integer) value);
    }
    SetVar sv = (SetVar) v;
    int[] s = (int[]) value;
    SetDomain d = sv.domain;
    IntDomain sd = domain(s);
    return sd.contains(d.glb()) && d.lub().contains(sd) && d.card().contains(s.length);
  }

  private static void fix(int level, Var v, Object value) {
    if (v instanceof IntVar iv) {
      iv.domain.in(level, iv, (Integer) value, (Integer) value);
    } else {
      SetVar sv = (SetVar) v;
      IntDomain sd = domain((int[]) value);
      sv.domain.in(level, sv, sd, sd);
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
      return var instanceof SetVar ? SetDomain.ANY : IntDomain.ANY;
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
    private final List<Object>[] d;
    private final int n;
    private final List<int[]> solutions;
    private final List<int[]> all;
    private final Random r;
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
    private final boolean again;
    private final Tripwire trip;

    Walk(
        Instance in,
        List<int[]> solutions,
        List<int[]> all,
        Random r,
        boolean tripped,
        boolean again) {
      this.in = in;
      this.again = again;
      this.s = in.store();
      this.x = in.x();
      this.d = in.values();
      this.n = d.length;
      this.solutions = solutions;
      this.all = all;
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

    private long allowedMask(int i) {
      long m = 0;
      for (int j = 0; j < d[i].size(); j++) {
        if (allows(x[i], d[i].get(j))) {
          m |= 1L << j;
        }
      }
      return m;
    }

    /** Random decisions at the current level; false when one fails. */
    private boolean decide(int count) {
      for (int c = 0; c < count; c++) {
        List<Integer> open = new ArrayList<>();
        for (int i = 0; i < n; i++) {
          if (Long.bitCount(allowedMask(i)) > 1) {
            open.add(i);
          }
        }
        if (open.isEmpty()) {
          return true;
        }
        if (!decideOne(open.get(r.nextInt(open.size())))) {
          return false;
        }
      }
      return true;
    }

    private boolean decideOne(int i) {
      int level = s.level;
      long current = allowedMask(i);
      List<Integer> index = new ArrayList<>();
      for (int j = 0; j < 64; j++) {
        if ((current >> j & 1) != 0) {
          index.add(j);
        }
      }
      Var v = x[i];
      long sub = 0;
      String what;
      Runnable act;
      int kind = r.nextInt(4);
      if (kind == 0) {
        int j = index.get(r.nextInt(index.size()));
        Object value = d[i].get(j);
        sub = 1L << j;
        what = "= " + show(value);
        act = () -> fix(level, v, value);
      } else if (v instanceof IntVar iv) {
        int value = (Integer) d[i].get(index.get(r.nextInt(index.size())));
        for (int k : index) {
          int w = (Integer) d[i].get(k);
          if (kind == 1 ? w != value : kind == 2 ? w >= value : w <= value) {
            sub |= 1L << k;
          }
        }
        what = (kind == 1 ? "!= " : kind == 2 ? ">= " : "<= ") + value;
        act =
            kind == 1
                ? () -> iv.domain.inComplement(level, iv, value)
                : kind == 2
                    ? () -> iv.domain.inMin(level, iv, value)
                    : () -> iv.domain.inMax(level, iv, value);
      } else {
        SetVar sv = (SetVar) v;
        IntDomain glb = sv.domain.glb();
        IntDomain lub = sv.domain.lub();
        List<Integer> free = new ArrayList<>();
        for (int e : lub.toIntArray()) {
          if (!glb.contains(e)) {
            free.add(e);
          }
        }
        if (free.isEmpty()) {
          return true;
        }
        int e = free.get(r.nextInt(free.size()));
        if (kind == 1) {
          what = "+" + e;
          for (int k : index) {
            if (Arrays.binarySearch((int[]) d[i].get(k), e) >= 0) {
              sub |= 1L << k;
            }
          }
          act = () -> sv.domain.inGlb(level, sv, e);
        } else if (kind == 2) {
          what = "-" + e;
          for (int k : index) {
            if (Arrays.binarySearch((int[]) d[i].get(k), e) < 0) {
              sub |= 1L << k;
            }
          }
          act = () -> sv.domain.inLubComplement(level, sv, e);
        } else {
          IntDomain card = sv.domain.card();
          int lo = Math.max(card.min(), glb.getSize());
          int hi = Math.min(card.max(), lub.getSize());
          if (hi <= lo) {
            return true;
          }
          int a = lo + r.nextInt(hi - lo + 1);
          int b = lo + r.nextInt(hi - lo + 1);
          int min = Math.min(a, b);
          int max = Math.max(a, b);
          what = "#" + min + ".." + max;
          for (int k : index) {
            int size = ((int[]) d[i].get(k)).length;
            if (size >= min && size <= max) {
              sub |= 1L << k;
            }
          }
          act = () -> sv.domain.inCardinality(level, sv, min, max);
        }
      }
      t(x[i].id() + " " + what);
      decided.get(level)[i] &= sub;
      dirty = true;
      try {
        act.run();
      } catch (FailException e) {
        t("fail");
        checkFailure();
        return false;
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
        boolean inside = true;
        for (int i = 0; i < n && inside; i++) {
          inside = (masks[i] >> t[i] & 1) != 0;
        }
        if (inside) {
          out.add(t);
        }
      }
      return out;
    }

    private String values(int[] t) {
      StringBuilder b = new StringBuilder("[");
      for (int i = 0; i < n; i++) {
        b.append(i == 0 ? "" : ", ").append(show(d[i].get(t[i])));
      }
      return b.append(']').toString();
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
          if (!allows(x[i], d[i].get(t[i]))) {
            throw new Found("lost solution " + values(t) + ": " + x[i]);
          }
        }
      }
    }

    /** All solutions below the current level against brute force. */
    private void search() {
      t("search at " + s.level);
      nodes = 0;
      Set<String> found = new HashSet<>();
      Set<String> unknown = new HashSet<>();
      int base = s.level;
      boolean complete = label(found, unknown, 0, new int[n]);
      backTo(base);
      if (!complete) {
        return;
      }
      Set<String> want = new HashSet<>();
      for (int[] t : expected()) {
        want.add(values(t));
      }
      for (String w : want) {
        if (!found.contains(w) && !unknown.contains(w)) {
          throw new Found("search lost solution " + w);
        }
      }
      for (String f : found) {
        if (!want.contains(f)) {
          throw new Found("search accepted non-solution " + f);
        }
      }
    }

    private boolean label(Set<String> found, Set<String> unknown, int k, int[] tuple) {
      if (++nodes > SEARCH_NODES) {
        return false;
      }
      if (!s.consistency()) {
        return true;
      }
      if (k == n) {
        String text = values(tuple);
        if (!active || in.relation().test(tuple.clone())) {
          found.add(text);
        } else {
          int completes = completes();
          if (completes > 0) {
            found.add(text);
          } else if (completes < 0) {
            unknown.add(text);
          }
        }
        return true;
      }
      long m = allowedMask(k);
      for (int j = 0; j < 64; j++) {
        if ((m >> j & 1) == 0) {
          continue;
        }
        int level = s.level + 1;
        s.setLevel(level);
        boolean complete = true;
        try {
          fix(level, x[k], d[k].get(j));
          tuple[k] = j;
          complete = label(found, unknown, k + 1, tuple);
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

    /**
     * Whether the other variables of the store (auxiliary ones) have a consistent completion: 1 if
     * they do, 0 if not, -1 if that cannot be told (an auxiliary set variable or a large search).
     */
    private int completes() {
      List<IntVar> rest = new ArrayList<>();
      for (int i = 0; i < s.size(); i++) {
        Var v = s.vars[i];
        if (!v.singleton()) {
          if (v instanceof IntVar iv) {
            rest.add(iv);
          } else {
            return -1;
          }
        }
      }
      if (rest.isEmpty()) {
        return 1;
      }
      int base = s.level;
      int[] count = {0};
      boolean result = complete(rest, 0, count);
      backTo(base);
      return result ? 1 : count[0] > 2000 ? -1 : 0;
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
}
