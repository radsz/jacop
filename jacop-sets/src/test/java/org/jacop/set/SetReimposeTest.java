/*
 * SetReimposeTest.java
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
import java.util.function.Function;
import java.util.stream.Stream;
import org.jacop.constraints.Constraint;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.set.SetFirstRunAboveRootTest.Instance;
import org.jacop.set.core.SetDomain;
import org.jacop.set.core.SetVar;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

/**
 * Set constraints removed at the root and imposed again, as the same objects, after the root was
 * narrowed: the set counterpart of {@code ReimposeTest} in jacop-core, over the cases of {@link
 * SetFirstRunAboveRootTest}.
 *
 * <p>Each trial imposes the constraints of a case at the root, propagates, removes a random subset
 * of them with {@link Constraint#removeConstraint()}, narrows the root by random propagated
 * decisions (an int variable fixed or denied a value, a set variable given or denied an element),
 * and imposes the removed objects again, at the root or three times on a level above the root that
 * is then removed. Constraints that never prune stay on every variable for every pruning event, so
 * that a removed constraint has others imposed beside it on its variables. After every imposition a
 * full search over the variables of the case must find exactly the brute-force solutions within the
 * current domains.
 *
 * <pre>
 * mvn -Pmin -Pnocs -pl jacop-sets -am test -Dtest=SetReimposeTest \
 *     -Dsurefire.failIfNoSpecifiedTests=false -Dsurefire.rerunFailingTestsCount=0 \
 *     -Dset.reimpose.cases=Match,ElementSet -Dset.reimpose.trials=500
 * </pre>
 */
class SetReimposeTest {

  /** Random instances per case and mode. */
  private static final int TRIALS = Integer.getInteger("set.reimpose.trials", 200);

  /** Comma-separated parts of case names to run, e.g. {@code -Dset.reimpose.cases=Match}. */
  private static final String FILTER = System.getProperty("set.reimpose.cases", "");

  /** Prints per case how many searches were compared, e.g. {@code -Dset.reimpose.report=true}. */
  private static final boolean REPORT = Boolean.getBoolean("set.reimpose.report");

  /** Nodes of one full search, and of one completion of the auxiliary variables. */
  private static final int SEARCH_NODES = 3000;

  static Stream<Arguments> cases() {
    return SetFirstRunAboveRootTest.cases()
        .filter(
            a ->
                FILTER.isEmpty()
                    || Arrays.stream(FILTER.split(","))
                        .anyMatch(part -> a.get()[0].toString().contains(part)));
  }

  /** The removed constraints imposed again at the root. */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void imposedAgainAtTheRoot(String name, Function<Long, Instance> make) {
    run(name, make, false);
  }

  /** The removed constraints imposed again on a level above the root, three times. */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void imposedAgainAboveTheRoot(String name, Function<Long, Instance> make) {
    run(name, make, true);
  }

  private static void run(String name, Function<Long, Instance> make, boolean above) {
    Random random = new Random(name.hashCode() + (above ? 1 : 0));
    int compared = 0;
    for (int trial = 0; trial < TRIALS; trial++) {
      long seed = random.nextLong();
      Instance in;
      try {
        in = make.apply(seed);
      } catch (IllegalArgumentException e) {
        continue;
      }
      if (in == null) {
        continue;
      }
      List<int[]> solutions = SetFirstRunAboveRootTest.bruteForce(in.values(), in.relation());
      if (solutions == null) {
        continue;
      }
      Trial t = new Trial(in, solutions, new Random(seed));
      String failure = t.run(above);
      compared += t.compared;
      if (failure != null) {
        fail(
            name
                + " instance "
                + seed
                + ": "
                + failure
                + "\n  trace: "
                + t.trace
                + "\n  case: "
                + in.description()
                + " values="
                + SetFirstRunAboveRootTest.show(in.values()));
      }
    }
    if (REPORT) {
      System.out.printf("compared %s%s: %d searches%n", name, above ? " (above)" : "", compared);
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
      return var instanceof SetVar ? event : Math.min(event, IntDomain.ANY);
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

  /** One trial over one instance. */
  private static final class Trial {
    private final Instance in;
    private final Store s;
    private final Var[] x;
    private final List<Object>[] d;
    private final List<int[]> solutions;
    private final Random r;
    private final StringBuilder trace = new StringBuilder();
    private int nodes;
    private int compared;

    Trial(Instance in, List<int[]> solutions, Random r) {
      this.in = in;
      this.s = in.store();
      this.x = in.x();
      this.d = in.values();
      this.solutions = solutions;
      this.r = r;
    }

    String run(boolean above) {
      List<Constraint> posted = new ArrayList<>();
      try {
        // constraints that stay on every variable for each pruning event, so that a removed
        // constraint is put past constraints that remain imposed on its variables
        for (int event = 0; event <= SetDomain.CARDINALITY_EVENT; event++) {
          new Bystander(x, event).impose(s);
        }
        s.recordModel(true);
        try {
          in.post().run();
        } finally {
          posted.addAll(s.model());
          s.recordModel(false);
        }
        if (!s.consistency()) {
          return null;
        }
        List<Constraint> removed = new ArrayList<>();
        for (Constraint c : posted) {
          if (r.nextInt(3) != 0) {
            c.removeConstraint();
            removed.add(c);
          }
        }
        trace.append("removed ").append(removed).append(';');
        if (!narrow()) {
          return null;
        }
        if (!above) {
          for (Constraint c : removed) {
            s.clearEntailed(c);
            c.impose(s);
          }
          trace.append("imposed again;");
          return search();
        }
        for (int round = 0; round < 3; round++) {
          int root = s.level;
          int[] entailedAt = new int[removed.size()];
          for (int q = 0; q < entailedAt.length; q++) {
            entailedAt[q] = removed.get(q).entailedAt();
          }
          s.setLevel(root + 1);
          for (Constraint c : removed) {
            s.clearEntailed(c);
            c.impose(s);
          }
          trace.append("imposed again at ").append(root + 1).append(';');
          String failure = search();
          if (failure != null) {
            return failure;
          }
          s.removeLevel(root + 1);
          s.setLevel(root);
          for (int q = 0; q < entailedAt.length; q++) {
            removed.get(q).setEntailedAt(entailedAt[q]);
          }
          if (!narrow()) {
            return null;
          }
        }
        return null;
      } catch (FailException e) {
        // an imposition that fails at once
        return null;
      } catch (IllegalStateException e) {
        // constraints that must be imposed at the root say so
        if (String.valueOf(e.getMessage()).contains("level 0")) {
          return null;
        }
        throw e;
      }
    }

    /** One or two random decisions at the current level, each propagated; false on a failure. */
    private boolean narrow() {
      for (int j = 1 + r.nextInt(2); j > 0; j--) {
        Var v = x[r.nextInt(x.length)];
        if (v.singleton()) {
          continue;
        }
        int level = s.level;
        try {
          if (v instanceof IntVar iv) {
            int[] values = iv.dom().toIntArray();
            int value = values[r.nextInt(values.length)];
            if (r.nextBoolean()) {
              iv.domain.in(level, iv, value, value);
              trace.append(iv.id()).append('=').append(value).append(';');
            } else {
              iv.domain.inComplement(level, iv, value);
              trace.append(iv.id()).append("!=").append(value).append(';');
            }
          } else {
            SetVar sv = (SetVar) v;
            IntDomain open = sv.domain.lub().subtract(sv.domain.glb());
            if (open.isEmpty()) {
              continue;
            }
            int[] values = open.toIntArray();
            int e = values[r.nextInt(values.length)];
            if (r.nextBoolean()) {
              sv.domain.inGlb(level, sv, e);
              trace.append(sv.id()).append('+').append(e).append(';');
            } else {
              sv.domain.inLubComplement(level, sv, e);
              trace.append(sv.id()).append('-').append(e).append(';');
            }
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

    private String values(int[] t) {
      StringBuilder b = new StringBuilder("[");
      for (int i = 0; i < t.length; i++) {
        b.append(i == 0 ? "" : ", ").append(SetFirstRunAboveRootTest.show(d[i].get(t[i])));
      }
      return b.append(']').toString();
    }

    /** A full search below the current level against the brute force; null when they agree. */
    private String search() {
      int n = x.length;
      Set<String> want = new HashSet<>();
      for (int[] t : solutions) {
        boolean inside = true;
        for (int i = 0; i < n && inside; i++) {
          inside = SetFirstRunAboveRootTest.allows(x[i], d[i].get(t[i]));
        }
        if (inside) {
          want.add(values(t));
        }
      }
      Set<String> found = new HashSet<>();
      Set<String> unknown = new HashSet<>();
      int base = s.level;
      nodes = 0;
      boolean complete = label(found, unknown, 0, new int[n]);
      backTo(base);
      if (!complete) {
        return null;
      }
      compared++;
      for (String w : want) {
        if (!found.contains(w) && !unknown.contains(w)) {
          return "lost " + w;
        }
      }
      for (String f : found) {
        if (!want.contains(f)) {
          return "accepted " + f;
        }
      }
      return null;
    }

    private void backTo(int target) {
      for (int l = s.level; l > target; l--) {
        s.removeLevel(l);
        s.setLevel(l - 1);
      }
    }

    private boolean label(Set<String> found, Set<String> unknown, int k, int[] tuple) {
      if (++nodes > SEARCH_NODES) {
        return false;
      }
      if (!s.consistency()) {
        return true;
      }
      if (k == x.length) {
        int completes = in.relation().test(tuple.clone()) ? 1 : completes();
        if (completes > 0) {
          found.add(values(tuple));
        } else if (completes < 0) {
          unknown.add(values(tuple));
        }
        return true;
      }
      for (int j = 0; j < d[k].size(); j++) {
        if (!SetFirstRunAboveRootTest.allows(x[k], d[k].get(j))) {
          continue;
        }
        int level = s.level + 1;
        s.setLevel(level);
        boolean complete = true;
        try {
          SetFirstRunAboveRootTest.fix(level, x[k], d[k].get(j));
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
      return result ? 1 : count[0] > SEARCH_NODES ? -1 : 0;
    }

    private boolean complete(List<IntVar> rest, int k, int[] count) {
      if (++count[0] > SEARCH_NODES) {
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
