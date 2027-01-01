/*
 * GraphMatchTest.java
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

package org.jacop.constraints.graph;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.DecomposedConstraint;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.ExplanationChecker;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMin;
import org.jacop.search.InputOrderSelect;
import org.junit.jupiter.api.Test;

/**
 * Tests of {@link GraphMatch}, {@link SubGraphMatch} and {@link GraphIsomorphism}: on random small
 * graphs the solutions are exactly the injective, type-keeping, relation-keeping maps a brute force
 * finds, and the explanations of {@link InducedSubgraphMatch} are sound.
 */
class GraphMatchTest {

  private static final int TRIALS = Integer.getInteger("graphmatch.trials", 400);

  /** A random graph: n nodes numbered from base, edges, types. */
  private record Graph(int n, int base, int[] from, int[] to, int[] type) {

    static Graph random(Random random, int n, int base, int types) {
      int m = n == 0 ? 0 : random.nextInt(n * n / 2 + 2);
      int[] from = new int[m];
      int[] to = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = base + random.nextInt(n);
        to[e] = base + random.nextInt(n);
      }
      int[] type = new int[n];
      for (int i = 0; i < n; i++) {
        type[i] = 1 + random.nextInt(types);
      }
      return new Graph(n, base, from, to, type);
    }

    boolean edge(int u, int v, boolean directed) {
      for (int e = 0; e < from.length; e++) {
        if (from[e] - base == u && to[e] - base == v
            || !directed && from[e] - base == v && to[e] - base == u) {
          return true;
        }
      }
      return false;
    }

    IntDomain[] outSets() {
      IntDomain[] out = new IntDomain[n];
      for (int u = 0; u < n; u++) {
        out[u] = new IntervalDomain();
      }
      for (int e = 0; e < from.length; e++) {
        out[from[e] - base].unionAdapt(to[e], to[e]);
      }
      return out;
    }
  }

  // the number of injective maps of the source nodes into the target nodes that keep the types and
  // the relations of every two distinct nodes
  private static int bruteForce(Graph source, Graph target, boolean directed) {
    return extend(source, target, directed, new int[source.n()], new boolean[target.n()], 0);
  }

  private static int extend(
      Graph s, Graph t, boolean directed, int[] image, boolean[] used, int i) {
    if (i == s.n()) {
      return 1;
    }
    int count = 0;
    for (int a = 0; a < t.n(); a++) {
      if (used[a] || s.type()[i] != t.type()[a]) {
        continue;
      }
      boolean ok = true;
      for (int j = 0; j < i && ok; j++) {
        ok =
            s.edge(i, j, directed) == t.edge(a, image[j], directed)
                && s.edge(j, i, directed) == t.edge(image[j], a, directed);
      }
      if (ok) {
        used[a] = true;
        image[i] = a;
        count += extend(s, t, directed, image, used, i + 1);
        used[a] = false;
      }
    }
    return count;
  }

  private static int solutions(Store store, DecomposedConstraint<Constraint> c, IntVar[] vars) {
    store.imposeDecomposition(c);
    if (!store.consistency()) {
      return 0;
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    boolean found =
        search.labeling(store, new InputOrderSelect<>(store, vars, new IndomainMin<>()));
    return found ? search.getSolutionListener().solutionsNo() : 0;
  }

  private static IntVar[] vars(Store store, int n, int lo, int hi) {
    IntVar[] x = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "m" + i, lo, hi);
    }
    return x;
  }

  @Test
  void graphMatchFindsTheMapsOfABruteForce() {
    Random random = new Random(1);
    for (int trial = 0; trial < TRIALS; trial++) {
      boolean directed = random.nextBoolean();
      int base = random.nextInt(3);
      int n = 1 + random.nextInt(4);
      int m = n + random.nextInt(2);
      Graph target = Graph.random(random, n, base, 1 + random.nextInt(2));
      Graph pattern = Graph.random(random, m, base, 1 + random.nextInt(2));
      Store store = new Store();
      // values a little wider than the pattern nodes, which the constraint must cut off
      IntVar[] match = vars(store, n, base - 1, base + m);
      GraphMatch c =
          new GraphMatch(
              target.from(),
              target.to(),
              pattern.from(),
              pattern.to(),
              target.type(),
              pattern.type(),
              match,
              base,
              directed);
      assertEquals(
          bruteForce(target, pattern, directed),
          solutions(store, c, match),
          "trial " + trial + " directed " + directed);
    }
  }

  @Test
  void subGraphMatchFindsTheMapsOfABruteForce() {
    Random random = new Random(2);
    for (int trial = 0; trial < TRIALS; trial++) {
      boolean directed = random.nextBoolean();
      int patternBase = random.nextInt(3);
      int targetBase = random.nextInt(3);
      int n = 1 + random.nextInt(3);
      int m = n + random.nextInt(3);
      Graph pattern = Graph.random(random, n, patternBase, 1 + random.nextInt(2));
      Graph target = Graph.random(random, m, targetBase, 1 + random.nextInt(2));
      Store store = new Store();
      IntVar[] match = vars(store, n, targetBase, targetBase + m - 1);
      SubGraphMatch c =
          new SubGraphMatch(
              target.from(),
              target.to(),
              pattern.from(),
              pattern.to(),
              target.type(),
              pattern.type(),
              match,
              patternBase,
              targetBase,
              directed);
      assertEquals(
          bruteForce(pattern, target, directed),
          solutions(store, c, match),
          "trial " + trial + " directed " + directed);
    }
  }

  @Test
  void graphIsomorphismFindsTheMapsOfABruteForce() {
    Random random = new Random(3);
    for (int trial = 0; trial < TRIALS; trial++) {
      int patternBase = random.nextInt(3);
      int targetBase = random.nextInt(3);
      int n = 1 + random.nextInt(4);
      int m = n + (random.nextInt(3) == 0 ? 1 : 0);
      Graph pattern = Graph.random(random, n, patternBase, 1 + random.nextInt(2));
      Graph target = Graph.random(random, m, targetBase, 1 + random.nextInt(2));
      Store store = new Store();
      IntVar[] map = vars(store, n, targetBase, targetBase + m - 1);
      GraphIsomorphism c =
          new GraphIsomorphism(
              target.outSets(),
              pattern.outSets(),
              target.type(),
              pattern.type(),
              map,
              targetBase,
              patternBase);
      assertEquals(bruteForce(pattern, target, true), solutions(store, c, map), "trial " + trial);
    }
  }

  @Test
  void aPathMapsOntoAPathBothWays() {
    // the path 1-2-3 into the path 1-2-3: the identity and the reversal
    Store store = new Store();
    IntVar[] match = vars(store, 3, 1, 3);
    int[] from = {1, 2};
    int[] to = {2, 3};
    int[] type = {1, 1, 1};
    GraphMatch c = new GraphMatch(from, to, from, to, type, type, match, 1, false);
    assertEquals(2, solutions(store, c, match));
    // the middle node keeps its two neighbours, so it maps to the middle node at the root
    Store again = new Store();
    IntVar[] x = vars(again, 3, 1, 3);
    again.imposeDecomposition(new GraphMatch(from, to, from, to, type, type, x, 1, false));
    assertTrue(again.consistency());
    assertEquals(2, x[1].value());
    // directed, only the identity is left
    Store directed = new Store();
    IntVar[] y = vars(directed, 3, 1, 3);
    assertEquals(
        1, solutions(directed, new GraphMatch(from, to, from, to, type, type, y, 1, true), y));
  }

  @Test
  void aRepeatedVariableCannotTakeTwoNodes() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 2);
    IntVar[] match = {x, x};
    int[] type = {1, 1};
    GraphMatch c =
        new GraphMatch(
            new int[] {1},
            new int[] {2},
            new int[] {1},
            new int[] {2},
            type,
            type,
            match,
            1,
            false);
    assertEquals(0, solutions(store, c, match));
  }

  @Test
  void rejectsAnEdgeOutsideTheNodes() {
    Store store = new Store();
    IntVar[] match = vars(store, 2, 1, 2);
    int[] type = {1, 1};
    assertThrows(
        IllegalArgumentException.class,
        () ->
            new GraphMatch(
                new int[] {1},
                new int[] {3},
                new int[] {1},
                new int[] {2},
                type,
                type,
                match,
                1,
                false));
  }

  @Test
  void randomDivesHaveSoundExplanations() {
    Random random = new Random(11);
    int explained = 0;
    for (int trial = 0; trial < TRIALS; trial++) {
      boolean directed = random.nextBoolean();
      int n = 2 + random.nextInt(4);
      int m = n + random.nextInt(3);
      Graph pattern = Graph.random(random, n, 0, 1);
      Graph target = Graph.random(random, m, 0, 1);
      Store store = new Store();
      IntVar[] match = vars(store, n, 0, m - 1);
      AtomicTrail trail = new AtomicTrail(store);
      ExplanationChecker checker = new ExplanationChecker(trail);
      // the propagator alone, so that its own pruning is checked, not the Alldistinct's
      InducedSubgraphMatch c =
          new InducedSubgraphMatch(
              MatchGraph.ofEdges("t", "pattern", n, pattern.from(), pattern.to(), 0, directed),
              MatchGraph.ofEdges("t", "target", m, target.from(), target.to(), 0, directed),
              match,
              0);
      store.impose(c);
      boolean ok = store.consistency();
      int level = 0;
      while (ok) {
        List<IntVar> open = new ArrayList<>();
        for (IntVar v : match) {
          if (!v.singleton()) {
            open.add(v);
          }
        }
        if (open.isEmpty()) {
          assertTrue(c.satisfied(), "trial " + trial);
          break;
        }
        store.setLevel(++level);
        IntVar v = open.get(random.nextInt(open.size()));
        int before = trail.size();
        int value = v.min() + random.nextInt(v.max() - v.min() + 1);
        if (random.nextInt(3) == 0) {
          v.domain.inComplement(level, v, value);
        } else if (v.domain.contains(value)) {
          v.domain.in(level, v, value, value);
        } else {
          v.domain.in(level, v, v.min(), v.min());
        }
        ok = store.consistency();
        for (int entry = before + 1; entry < trail.size(); entry++) {
          if (trail.reason(entry) == c) {
            EntryList out = new EntryList();
            assertTrue(c.explain(trail, entry, out), "no reason, trial " + trial);
            assertNull(checker.checkReason(entry, out), "trial " + trial);
            explained++;
          }
        }
        if (!ok) {
          EntryList out = new EntryList();
          assertTrue(c.explainFailure(trail, out), "no failure reason, trial " + trial);
          assertNull(checker.checkFailure(c, out), "trial " + trial);
          explained++;
        }
      }
      trail.detach();
    }
    assertTrue(explained > 200, "explained " + explained);
  }

  @Test
  void aSolvedMatchIsSatisfiedAndAWrongOneIsNot() {
    Store store = new Store();
    IntVar[] match = {new IntVar(store, "a", 1, 1), new IntVar(store, "b", 2, 2)};
    InducedSubgraphMatch c =
        new InducedSubgraphMatch(
            MatchGraph.ofEdges("t", "p", 2, new int[] {0}, new int[] {1}, 0, true),
            MatchGraph.ofEdges("t", "q", 3, new int[] {1}, new int[] {2}, 0, true),
            match,
            0);
    assertTrue(c.satisfied());
    IntVar[] reversed = {new IntVar(store, "c", 2, 2), new IntVar(store, "d", 1, 1)};
    InducedSubgraphMatch d =
        new InducedSubgraphMatch(
            MatchGraph.ofEdges("t", "p", 2, new int[] {0}, new int[] {1}, 0, true),
            MatchGraph.ofEdges("t", "q", 3, new int[] {1}, new int[] {2}, 0, true),
            reversed,
            0);
    assertFalse(d.satisfied());
  }
}
