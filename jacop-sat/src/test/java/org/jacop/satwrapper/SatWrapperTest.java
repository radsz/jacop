/*
 * SatWrapperTest.java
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
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.satwrapper;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.time.Duration;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.XltY;
import org.jacop.constraints.XneqY;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMin;
import org.jacop.search.IndomainRandom;
import org.jacop.search.InputOrderSelect;
import org.jacop.search.SelectChoicePoint;
import org.junit.jupiter.api.Test;

/**
 * Tests of {@link SatWrapper}: random clauses over boolean and small integer variables, mixed with
 * CP constraints, solved by CP search with all solutions counted and compared with brute force.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class SatWrapperTest {

  private static final int INT_MAX = 3;

  /** A clause literal: variable index, kind (0 is x=1 for booleans, 1 is y=v, 2 is y<=v), sign. */
  private record Lit(int variable, int kind, int value, boolean positive) {

    boolean holds(int[] assignment) {
      int x = assignment[variable];
      boolean atom =
          switch (kind) {
            case 0 -> x == 1;
            case 1 -> x == value;
            default -> x <= value;
          };
      return atom == positive;
    }
  }

  /** A CP constraint between two variables: 0 is x != y, 1 is x < y. */
  private record Pair(int x, int y, int kind) {

    boolean holds(int[] assignment) {
      return kind == 0 ? assignment[x] != assignment[y] : assignment[x] < assignment[y];
    }
  }

  private static long bruteForce(int[] max, List<Lit[]> clauses, List<Pair> pairs) {
    int[] a = new int[max.length];
    long count = 0;
    while (true) {
      if (clauses.stream().allMatch(c -> anyHolds(c, a))
          && pairs.stream().allMatch(p -> p.holds(a))) {
        count++;
      }
      int i = 0;
      while (i < a.length && a[i] == max[i]) {
        a[i++] = 0;
      }
      if (i == a.length) {
        return count;
      }
      a[i]++;
    }
  }

  private static boolean anyHolds(Lit[] clause, int[] assignment) {
    for (Lit l : clause) {
      if (l.holds(assignment)) {
        return true;
      }
    }
    return false;
  }

  private static long countWithWrapper(
      int[] max, List<Lit[]> clauses, List<Pair> pairs, boolean random, long seed) {
    Store store = new Store();
    IntVar[] vars = new IntVar[max.length];
    SatWrapper wrapper = new SatWrapper();
    store.impose(wrapper);
    for (int i = 0; i < max.length; i++) {
      vars[i] =
          max[i] == 1 ? new BooleanVar(store, "b" + i) : new IntVar(store, "y" + i, 0, max[i]);
      wrapper.register(vars[i]);
    }
    for (Lit[] clause : clauses) {
      int[] c = new int[clause.length];
      for (int k = 0; k < clause.length; k++) {
        Lit l = clause[k];
        int boolVar =
            wrapper.cpVarToBoolVar(
                vars[l.variable()], l.kind() == 0 ? 1 : l.value(), l.kind() != 2);
        c[k] = l.positive() ? boolVar : -boolVar;
      }
      wrapper.addModelClause(c);
    }
    for (Pair p : pairs) {
      if (p.kind() == 0) {
        store.impose(new XneqY(vars[p.x()], vars[p.y()]));
      } else {
        store.impose(new XltY(vars[p.x()], vars[p.y()]));
      }
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    SelectChoicePoint<IntVar> select =
        new InputOrderSelect<>(
            store, vars, random ? new IndomainRandom<>((int) seed) : new IndomainMin<>());
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.setPrintInfo(false);
    search.labeling(store, select);
    return search.getSolutionListener().solutionsNo();
  }

  @Test
  void solutionCountsAgreeWithBruteForce() {
    Random rnd = new Random(3);
    for (int run = 0; run < 1500; run++) {
      int numBools = 1 + rnd.nextInt(6);
      int numInts = rnd.nextInt(4);
      int[] max = new int[numBools + numInts];
      for (int i = 0; i < max.length; i++) {
        max[i] = i < numBools ? 1 : INT_MAX;
      }
      List<Lit[]> clauses = new ArrayList<>();
      int numClauses = 1 + rnd.nextInt(4 * max.length);
      for (int c = 0; c < numClauses; c++) {
        Lit[] clause = new Lit[1 + rnd.nextInt(3)];
        for (int k = 0; k < clause.length; k++) {
          int v = rnd.nextInt(max.length);
          int kind = max[v] == 1 ? 0 : 1 + rnd.nextInt(2);
          clause[k] = new Lit(v, kind, rnd.nextInt(INT_MAX + 1), rnd.nextBoolean());
        }
        clauses.add(clause);
      }
      List<Pair> pairs = new ArrayList<>();
      for (int p = rnd.nextInt(3); p > 0 && max.length > 1; p--) {
        int x = rnd.nextInt(max.length);
        int y = rnd.nextInt(max.length);
        if (x != y) {
          pairs.add(new Pair(x, y, rnd.nextInt(2)));
        }
      }
      long expected = bruteForce(max, clauses, pairs);
      assertEquals(expected, countWithWrapper(max, clauses, pairs, false, 0), "run " + run);
      assertEquals(expected, countWithWrapper(max, clauses, pairs, true, run), "random run " + run);
    }
  }

  @Test
  void decisionsOfALevelBelowTheFirstPropagationStayAfterItsBacktrack() {
    // a, b fixed at level 1 and first propagated at level 2: the wrapper asserted them on SAT
    // levels
    // that it undid with level 2, so c = 1 then made the clause not(a and b and c) false unseen
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 1);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar c = new IntVar(store, "c", 0, 1);
    SatWrapper wrapper = new SatWrapper();
    store.impose(wrapper);
    for (IntVar v : new IntVar[] {a, b, c}) {
      wrapper.register(v);
    }
    wrapper.addModelClause(
        new int[] {
          -wrapper.cpVarToBoolVar(a, 1, true),
          -wrapper.cpVarToBoolVar(b, 1, true),
          -wrapper.cpVarToBoolVar(c, 1, true)
        });
    store.setLevel(1);
    a.domain.in(1, a, 1, 1);
    b.domain.in(1, b, 1, 1);
    store.setLevel(2);
    assertTrue(store.consistency());
    assertEquals(0, c.value());
    store.removeLevel(2);
    store.setLevel(1);
    store.setLevel(2);
    c.domain.in(2, c, 1, 1);
    assertFalse(store.consistency());
  }

  /**
   * Random walks: decisions on levels without propagation, the first consistency deeper (sometimes
   * cut short by another constraint that fails), backtracks below it; no solution within the
   * decisions may be lost, and at the end a search must find exactly the brute-force solutions
   * within the decisions left. Instances: {@code -Dsatwrapper.walks=N} (default 300).
   */
  @Test
  void walksAboveTheRootKeepTheSolutions() {
    int walks = Integer.getInteger("satwrapper.walks", 300);
    Random seeds = new Random(11);
    for (int run = 0; run < walks; run++) {
      long seed = seeds.nextLong();
      String failure = new Walk(new Random(seed)).run();
      if (failure != null) {
        throw new AssertionError("walk " + run + " seed " + seed + ": " + failure);
      }
    }
  }

  /** A constraint run before the wrapper that fails at its given run once armed. */
  private static final class Tripwire extends Constraint {
    private int countdown;
    private boolean fired;

    Tripwire(IntVar[] x) {
      numberId = 0;
      queueIndex = 0;
      setScope(x);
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

  /** One random walk over a random clause set. */
  private static final class Walk {
    private final Random rnd;
    private final int[] max;
    private final List<Lit[]> clauses = new ArrayList<>();
    private final Store store = new Store();
    private final IntVar[] vars;
    private final Tripwire trip;
    // the values the decisions of each level allow, as bits per variable
    private final List<int[]> allowed = new ArrayList<>();
    private final StringBuilder trace = new StringBuilder();

    Walk(Random rnd) {
      this.rnd = rnd;
      int n = 2 + rnd.nextInt(4);
      max = new int[n];
      for (int i = 0; i < n; i++) {
        max[i] = rnd.nextBoolean() ? 1 : INT_MAX;
      }
      for (int c = 1 + rnd.nextInt(3 * n); c > 0; c--) {
        Lit[] clause = new Lit[1 + rnd.nextInt(3)];
        for (int k = 0; k < clause.length; k++) {
          int v = rnd.nextInt(n);
          int kind = max[v] == 1 ? 0 : 1 + rnd.nextInt(2);
          clause[k] = new Lit(v, kind, rnd.nextInt(INT_MAX + 1), rnd.nextBoolean());
        }
        clauses.add(clause);
      }
      vars = new IntVar[n];
      for (int i = 0; i < n; i++) {
        vars[i] =
            max[i] == 1 ? new BooleanVar(store, "b" + i) : new IntVar(store, "y" + i, 0, max[i]);
      }
      trip = new Tripwire(vars);
      store.impose(trip);
      SatWrapper wrapper = new SatWrapper();
      store.impose(wrapper);
      for (IntVar v : vars) {
        wrapper.register(v);
      }
      for (Lit[] clause : clauses) {
        int[] c = new int[clause.length];
        for (int k = 0; k < clause.length; k++) {
          Lit l = clause[k];
          int boolVar =
              wrapper.cpVarToBoolVar(
                  vars[l.variable()], l.kind() == 0 ? 1 : l.value(), l.kind() != 2);
          c[k] = l.positive() ? boolVar : -boolVar;
        }
        wrapper.addModelClause(c);
      }
      int[] all = new int[n];
      for (int i = 0; i < n; i++) {
        all[i] = (1 << (max[i] + 1)) - 1;
      }
      allowed.add(all);
    }

    String run() {
      try {
        for (int step = 1 + rnd.nextInt(4); step > 0; step--) {
          boolean ok = true;
          for (int depth = 1 + rnd.nextInt(3); depth > 0 && ok; depth--) {
            store.setLevel(store.level + 1);
            allowed.add(allowed.get(allowed.size() - 1).clone());
            trace.append("level ").append(store.level).append(';');
            ok = decide(depth == 1 ? 1 + rnd.nextInt(2) : rnd.nextInt(3));
          }
          if (ok) {
            consistency();
          }
          backTo(rnd.nextInt(store.level));
        }
        int expected = solutions().size();
        trace.append("search at ").append(store.level);
        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.getSolutionListener().searchAll(true);
        search.getSolutionListener().recordSolutions(false);
        search.setPrintInfo(false);
        boolean found =
            search.labeling(store, new InputOrderSelect<>(store, vars, new IndomainMin<>()));
        int count = found ? search.getSolutionListener().solutionsNo() : 0;
        if (count != expected) {
          return count + " solutions instead of " + expected + " " + this;
        }
        return null;
      } catch (FailException e) {
        return "FailException out of a call that does not fail " + this;
      }
    }

    private void backTo(int target) {
      trace.append("back to ").append(target).append(';');
      for (int l = store.level; l > target; l--) {
        store.removeLevel(l);
        store.setLevel(l - 1);
      }
      while (allowed.size() > target + 1) {
        allowed.remove(allowed.size() - 1);
      }
    }

    private boolean decide(int count) {
      for (int c = 0; c < count; c++) {
        int i = rnd.nextInt(vars.length);
        IntVar x = vars[i];
        if (x.singleton()) {
          continue;
        }
        int v = x.min() + rnd.nextInt(x.max() - x.min() + 1);
        int keep = 0;
        int kind = rnd.nextInt(4);
        for (int w = 0; w <= max[i]; w++) {
          boolean in =
              switch (kind) {
                case 0 -> w == v;
                case 1 -> w != v;
                case 2 -> w <= v;
                default -> w >= v;
              };
          keep |= in ? 1 << w : 0;
        }
        trace.append('x').append(i).append(" kind ").append(kind).append(' ').append(v);
        trace.append(';');
        allowed.get(store.level)[i] &= keep;
        try {
          switch (kind) {
            case 0 -> x.domain.in(store.level, x, v, v);
            case 1 -> x.domain.inComplement(store.level, x, v);
            case 2 -> x.domain.inMax(store.level, x, v);
            default -> x.domain.inMin(store.level, x, v);
          }
        } catch (FailException e) {
          return checkFailure();
        }
      }
      return true;
    }

    private void consistency() {
      boolean armed = rnd.nextInt(3) == 0;
      if (armed) {
        trip.countdown = 1 + rnd.nextInt(3);
        trip.fired = false;
      }
      trace.append("consistency at ").append(store.level).append(';');
      boolean ok = store.consistency();
      boolean fired = trip.fired;
      trip.countdown = 0;
      trip.fired = false;
      if (fired) {
        trace.append("tripped;");
        return;
      }
      if (!ok) {
        checkFailure();
        return;
      }
      for (int[] t : solutions()) {
        for (int i = 0; i < vars.length; i++) {
          if (!vars[i].domain.contains(t[i])) {
            throw new IllegalStateException("lost " + Arrays.toString(t) + " " + this);
          }
        }
      }
    }

    private boolean checkFailure() {
      List<int[]> s = solutions();
      if (!s.isEmpty()) {
        throw new IllegalStateException("failed with " + Arrays.toString(s.get(0)) + " " + this);
      }
      return false;
    }

    /** The solutions within the decisions of the current level. */
    private List<int[]> solutions() {
      int[] mask = allowed.get(store.level);
      List<int[]> out = new ArrayList<>();
      int[] a = new int[max.length];
      while (true) {
        boolean in = true;
        for (int i = 0; i < a.length && in; i++) {
          in = (mask[i] >> a[i] & 1) != 0;
        }
        if (in && clauses.stream().allMatch(c -> anyHolds(c, a))) {
          out.add(a.clone());
        }
        int i = 0;
        while (i < a.length && a[i] == max[i]) {
          a[i++] = 0;
        }
        if (i == a.length) {
          return out;
        }
        a[i]++;
      }
    }

    @Override
    public String toString() {
      StringBuilder b = new StringBuilder("max=").append(Arrays.toString(max)).append(" clauses=");
      for (Lit[] c : clauses) {
        b.append(Arrays.toString(c));
      }
      return b.append(" trace: ").append(trace).toString();
    }
  }

  @Test
  void variablesEndingAtMaxValueAreRegistered() {
    // registering a variable wrote the clauses not [x = d] or not [x <= d - 1] for d up to the
    // maximum with an int, which never passes Integer.MAX_VALUE: the walk went on adding clauses
    int max = Integer.MAX_VALUE;
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          IntVar x = new IntVar(store, "x", max - 2, max);
          IntVar y = new IntVar(store, "y", max - 2, max);
          SatWrapper wrapper = new SatWrapper();
          store.impose(wrapper);
          wrapper.register(x);
          wrapper.register(y);
          for (int v = max - 2; v != Integer.MIN_VALUE; v++) {
            wrapper.addModelClause(
                new int[] {
                  -wrapper.cpVarToBoolVar(x, v, true), -wrapper.cpVarToBoolVar(y, v, true)
                });
          }
          DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
          search.setPrintInfo(false);
          search.setAssignSolution(false);
          search.getSolutionListener().searchAll(true);
          search.labeling(
              store, new InputOrderSelect<>(store, new IntVar[] {x, y}, new IndomainMin<>()));
          assertEquals(6, search.getSolutionListener().solutionsNo());
        });
  }
}
