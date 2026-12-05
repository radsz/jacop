/*
 * ReimposeTest.java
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

import static org.junit.jupiter.api.Assertions.fail;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Predicate;
import java.util.stream.Stream;
import org.jacop.ImposeGroundingHarness.Case;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.regular.LayeredGraphConstraint;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

/**
 * Constraints removed at the root and imposed again, as the same objects, after the root was
 * narrowed.
 *
 * <p>Each trial imposes the constraints of a case (from {@link ImposeGroundingTest} and {@link
 * ConsistencyChecker}) at the root, propagates, removes a random subset of them with {@link
 * Constraint#removeConstraint()}, narrows the root by random decisions with propagation, and
 * imposes the removed objects again: at the root (as {@code LcgSolver} releases a constraint), or
 * three times on a level above the root that is then removed (as it lends one). A constraint
 * imposed again must act as a fresh one: what it remembered of its first imposition (an
 * initialisation done once, values checked once, contributions evaluated once) must not let a
 * search accept a non-solution or lose a solution. Constraints that never prune stay on every
 * variable for every pruning event, so that a removed constraint has others imposed beside it on
 * its variables. After every imposition a full search over all variables of the store must find
 * exactly the brute-force solutions within the current domains.
 *
 * <pre>
 * mvn -Pmin -Pnocs -pl jacop-core -am test -Dtest=ReimposeTest \
 *     -Dsurefire.failIfNoSpecifiedTests=false -Dsurefire.rerunFailingTestsCount=0 \
 *     -Dreimpose.cases=Routes,ArcTimes -Dreimpose.trials=500
 * </pre>
 */
class ReimposeTest {

  /** Random instances per case and mode. */
  private static final int TRIALS = Integer.getInteger("reimpose.trials", 40);

  /** Comma-separated parts of case names to run, e.g. {@code -Dreimpose.cases=Routes}. */
  private static final String FILTER = System.getProperty("reimpose.cases", "");

  /**
   * Cases left out: redundant constraints that do not enforce their relation on their own (they
   * accept non-solutions whenever the constraints they serve are removed; documented).
   */
  private static final List<String> EXCLUDED = List.of("DifferenceCycles", "EnergyPrecedence");

  /** Cases left out of the walks above the root: they reject an imposition above level 0. */
  private static final List<String> ROOT_ONLY = List.of("ExactCover", "BoolWatched");

  /** Largest box of the brute force, and nodes of one full search before it is given up. */
  private static final int LIMIT = 20000;

  /** A store that records the constraints imposed through it. */
  private static final class RecordingStore extends Store {
    private final List<Constraint> posted = new ArrayList<>();

    @Override
    public void impose(Constraint c) {
      posted.add(c);
      super.impose(c);
    }

    @Override
    public void impose(Constraint c, int queueIndex) {
      posted.add(c);
      super.impose(c, queueIndex);
    }
  }

  /** One instance: a store with its constraints imposed, the scope and the relation. */
  private record Instance(
      RecordingStore store, IntVar[] x, Predicate<int[]> relation, String description) {}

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
    // constraints that neither imposes, from FirstRunAboveRootTest
    List<Arguments> extras =
        List.of(
            Arguments.of(
                "RestartNogoodStore",
                (Function<Random, Case>) FirstRunAboveRootTest::restartNoGoods),
            Arguments.of(
                "LinearRelaxation",
                (Function<Random, Case>) FirstRunAboveRootTest::linearRelaxation),
            Arguments.of(
                "ArithmeticFlow",
                (Function<Random, Case>) r -> FirstRunAboveRootTest.arithmetic(r, false)),
            Arguments.of(
                "ArithmeticPrimitive",
                (Function<Random, Case>) r -> FirstRunAboveRootTest.arithmetic(r, true)));
    for (Arguments a : extras) {
      @SuppressWarnings("unchecked")
      Function<Random, Case> generator = (Function<Random, Case>) a.get()[1];
      Function<Long, Instance> make = seed -> grounding(generator.apply(new Random(seed)));
      cases.add(Arguments.of("extra " + a.get()[0], make));
    }
    for (ConsistencyChecker.Case c : ConsistencyChecker.cases()) {
      Function<Long, Instance> make =
          seed -> {
            RecordingStore store = new RecordingStore();
            ConsistencyChecker.Model m = c.generator().apply(store, new Random(seed));
            if (m.repeats()) {
              return null;
            }
            store.posted.clear();
            m.post(store);
            return new Instance(store, m.vars(), m.relation(), String.valueOf(m.constraint()));
          };
      cases.add(Arguments.of("checker " + c.name(), make));
    }
    return cases.stream()
        .filter(a -> EXCLUDED.stream().noneMatch(e -> a.get()[0].toString().contains(e)))
        .filter(
            a ->
                FILTER.isEmpty()
                    || Arrays.stream(FILTER.split(","))
                        .anyMatch(part -> a.get()[0].toString().contains(part)));
  }

  static Stream<Arguments> casesAboveRoot() {
    return cases()
        .filter(a -> ROOT_ONLY.stream().noneMatch(e -> a.get()[0].toString().contains(e)));
  }

  private static Instance grounding(Case c) {
    RecordingStore store = new RecordingStore();
    int[][] d = c.domains();
    IntVar[] x = new IntVar[d.length];
    for (int i = 0; i < d.length; i++) {
      IntervalDomain dom = new IntervalDomain();
      for (int v : d[i]) {
        dom.unionAdapt(v, v);
      }
      x[i] = new IntVar(store, "x" + i, dom);
    }
    c.impose().accept(store, x);
    return new Instance(store, x, c.semantics(), c.description());
  }

  /** The removed constraints imposed again at the root. */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void imposedAgainAtTheRoot(String name, Function<Long, Instance> make) {
    run(name, make, false);
  }

  /** The removed constraints imposed again on a level above the root, three times. */
  @ParameterizedTest(name = "{0}")
  @MethodSource("casesAboveRoot")
  void imposedAgainAboveTheRoot(String name, Function<Long, Instance> make) {
    run(name, make, true);
  }

  private static void run(String name, Function<Long, Instance> make, boolean above) {
    Random random = new Random(name.hashCode() + (above ? 1 : 0));
    for (int trial = 0; trial < TRIALS; trial++) {
      long seed = random.nextLong();
      Instance in;
      try {
        in = make.apply(seed);
      } catch (IllegalArgumentException | FailException e) {
        continue;
      }
      if (in == null) {
        continue;
      }
      String failure = trial(in, new Random(seed), above);
      if (failure != null) {
        fail(name + " instance " + seed + ": " + failure + "\n  case: " + in.description());
      }
    }
  }

  /** A constraint that never prunes, subscribed to one pruning event. */
  private static final class Bystander extends Constraint {
    private final int event;

    Bystander(Var[] x, int event) {
      this.event = event;
      numberId = event;
      setScope(x);
    }

    @Override
    public void consistency(Store store) {
      // never prunes
    }

    @Override
    public int getConsistencyPruningEvent(Var var) {
      return event;
    }

    @Override
    public int getDefaultConsistencyPruningEvent() {
      return IntDomain.ANY;
    }

    @Override
    public String toString() {
      return "Bystander" + event;
    }
  }

  /** Returns null when the trial passed, or what went wrong. */
  private static String trial(Instance in, Random r, boolean above) {
    Store s = in.store();
    StringBuilder trace = new StringBuilder();
    try {
      // constraints that stay on every variable for each pruning event, so that a removed
      // constraint is put past constraints that remain imposed on its variables
      for (int event = 0; event <= IntDomain.ANY; event++) {
        new Bystander(in.x(), event).impose(s);
      }
      if (!s.consistency()) {
        return null;
      }
      List<Constraint> removed = new ArrayList<>();
      for (Constraint c : in.store().posted) {
        if (r.nextInt(3) != 0) {
          c.removeConstraint();
          removed.add(c);
        }
      }
      trace.append("removed ").append(removed).append(';');
      if (!narrow(in, r, trace)) {
        return null;
      }
      if (!above) {
        for (Constraint c : removed) {
          imposeAgain(s, c);
        }
        trace.append("imposed again;");
        return check(in, trace);
      }
      for (int round = 0; round < 3; round++) {
        int root = s.level;
        int[] entailedAt = new int[removed.size()];
        for (int q = 0; q < entailedAt.length; q++) {
          entailedAt[q] = removed.get(q).entailedAt();
        }
        s.setLevel(root + 1);
        for (Constraint c : removed) {
          imposeAgain(s, c);
        }
        trace.append("imposed again at ").append(root + 1).append(';');
        String failure = check(in, trace);
        if (failure != null) {
          return failure;
        }
        s.removeLevel(root + 1);
        s.setLevel(root);
        for (int q = 0; q < entailedAt.length; q++) {
          removed.get(q).setEntailedAt(entailedAt[q]);
        }
        if (!narrow(in, r, trace)) {
          return null;
        }
      }
      return null;
    } catch (FailException e) {
      // an imposition that fails at once
      return null;
    }
  }

  private static void imposeAgain(Store s, Constraint c) {
    if (c instanceof LayeredGraphConstraint g) {
      g.restoreConstraint(s);
    } else {
      s.clearEntailed(c);
      c.impose(s);
    }
  }

  /** Up to two random decisions at the current level, each propagated; false on a failure. */
  private static boolean narrow(Instance in, Random r, StringBuilder trace) {
    Store s = in.store();
    for (int j = 1 + r.nextInt(2); j > 0; j--) {
      IntVar v = in.x()[r.nextInt(in.x().length)];
      if (v.singleton()) {
        continue;
      }
      int[] values = v.dom().toIntArray();
      int value = values[r.nextInt(values.length)];
      try {
        if (r.nextBoolean()) {
          v.domain.in(s.level, v, value, value);
          trace.append(v.id()).append('=').append(value).append(';');
        } else {
          v.domain.inComplement(s.level, v, value);
          trace.append(v.id()).append("!=").append(value).append(';');
        }
      } catch (FailException e) {
        return false;
      }
      if (!s.consistency()) {
        return false;
      }
    }
    return true;
  }

  /** A full search below the current level against the brute force; null when they agree. */
  private static String check(Instance in, StringBuilder trace) {
    Store s = in.store();
    int n = in.x().length;
    int[][] d = new int[n][];
    long size = 1;
    for (int i = 0; i < n; i++) {
      d[i] = in.x()[i].dom().toIntArray();
      size *= d[i].length;
    }
    if (size > LIMIT) {
      return null;
    }
    Set<String> want = new HashSet<>();
    int[] index = new int[n];
    while (true) {
      int[] t = new int[n];
      for (int i = 0; i < n; i++) {
        t[i] = d[i][index[i]];
      }
      if (in.relation().test(t.clone())) {
        want.add(Arrays.toString(t));
      }
      int k = n - 1;
      while (k >= 0 && ++index[k] == d[k].length) {
        index[k] = 0;
        k--;
      }
      if (k < 0) {
        break;
      }
    }
    List<IntVar> all = new ArrayList<>(Arrays.asList(in.x()));
    for (int i = 0; i < s.size(); i++) {
      Var v = s.vars[i];
      if (v instanceof IntVar iv && !all.contains(iv)) {
        all.add(iv);
      }
    }
    Set<String> found = new HashSet<>();
    int base = s.level;
    int[] nodes = {0};
    boolean complete = label(s, all, n, found, nodes);
    for (int l = s.level; l > base; l--) {
      s.removeLevel(l);
      s.setLevel(l - 1);
    }
    if (!complete) {
      return null;
    }
    for (String w : want) {
      if (!found.contains(w)) {
        return "lost " + w + " after " + trace;
      }
    }
    for (String f : found) {
      if (!want.contains(f)) {
        return "accepted " + f + " after " + trace;
      }
    }
    return null;
  }

  private static boolean label(Store s, List<IntVar> all, int n, Set<String> found, int[] nodes) {
    if (++nodes[0] > LIMIT) {
      return false;
    }
    if (!s.consistency()) {
      return true;
    }
    IntVar pick = null;
    for (IntVar v : all) {
      if (!v.singleton()) {
        pick = v;
        break;
      }
    }
    if (pick == null) {
      int[] t = new int[n];
      for (int i = 0; i < n; i++) {
        t[i] = all.get(i).value();
      }
      found.add(Arrays.toString(t));
      return true;
    }
    if (pick.getSize() > 200) {
      return false;
    }
    for (int value : pick.dom().toIntArray()) {
      int level = s.level + 1;
      s.setLevel(level);
      boolean complete = true;
      try {
        pick.domain.in(level, pick, value, value);
        complete = label(s, all, n, found, nodes);
      } catch (FailException e) {
        // the value fails
      }
      s.removeLevel(level);
      s.setLevel(level - 1);
      if (!complete) {
        return false;
      }
    }
    return true;
  }
}
