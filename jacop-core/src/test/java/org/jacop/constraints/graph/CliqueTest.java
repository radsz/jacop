/*
 * CliqueTest.java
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
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.ExplanationChecker;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMin;
import org.jacop.search.InputOrderSelect;
import org.junit.jupiter.api.Test;

/**
 * Tests of {@link Clique}: on random graphs its solutions are the cliques (the empty set included)
 * a brute force counts, it leaves out the non-neighbours of a selected node, and its explanations
 * are sound.
 */
class CliqueTest {

  private static final int TRIALS = Integer.getInteger("clique.trials", 400);

  private static boolean[][] adjacency(int n, int base, int[] from, int[] to) {
    boolean[][] a = new boolean[n][n];
    for (int e = 0; e < from.length; e++) {
      a[from[e] - base][to[e] - base] = true;
      a[to[e] - base][from[e] - base] = true;
    }
    return a;
  }

  private static int cliques(boolean[][] a) {
    int n = a.length;
    int count = 0;
    for (int set = 0; set < 1 << n; set++) {
      boolean ok = true;
      for (int i = 0; i < n && ok; i++) {
        for (int j = i + 1; j < n && ok; j++) {
          ok = (set >> i & 1) == 0 || (set >> j & 1) == 0 || a[i][j];
        }
      }
      if (ok) {
        count++;
      }
    }
    return count;
  }

  private static IntVar[] booleans(Store store, int n) {
    IntVar[] c = new IntVar[n];
    for (int i = 0; i < n; i++) {
      c[i] = new IntVar(store, "c" + i, 0, 1);
    }
    return c;
  }

  @Test
  void findsTheCliquesOfABruteForce() {
    Random random = new Random(5);
    for (int trial = 0; trial < TRIALS; trial++) {
      int n = 1 + random.nextInt(7);
      int base = random.nextInt(3);
      int m = random.nextInt(n * n / 2 + 2);
      int[] from = new int[m];
      int[] to = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = base + random.nextInt(n);
        to[e] = base + random.nextInt(n);
      }
      Store store = new Store();
      IntVar[] c = booleans(store, n);
      store.impose(new Clique(from, to, c, base));
      assertTrue(store.consistency());
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      search.labeling(store, new InputOrderSelect<>(store, c, new IndomainMin<>()));
      assertEquals(
          cliques(adjacency(n, base, from, to)),
          search.getSolutionListener().solutionsNo(),
          "trial " + trial);
    }
  }

  @Test
  void aSelectedNodeLeavesOutItsNonNeighbours() {
    // a triangle 0-1-2 and a node 3 adjacent to 0 only
    Store store = new Store();
    IntVar[] c = booleans(store, 4);
    Clique clique = new Clique(new int[] {0, 1, 2, 0}, new int[] {1, 2, 0, 3}, c);
    store.impose(clique);
    assertTrue(store.consistency());
    store.setLevel(1);
    c[3].domain.in(1, c[3], 1, 1);
    assertTrue(store.consistency());
    assertEquals(0, c[1].max());
    assertEquals(0, c[2].max());
    assertEquals(1, c[0].max());
    // node 0 is adjacent to the only other node left, so every completion is a clique
    assertTrue(clique.satisfied());
    store.setLevel(2);
    c[1].domain.in(2, c[1], 0, 0);
    Store other = new Store();
    IntVar[] d = booleans(other, 3);
    // a path 0-1-2: with 0 and 2 open, not every completion is a clique
    Clique path = new Clique(new int[] {0, 1}, new int[] {1, 2}, d);
    other.impose(path);
    assertTrue(other.consistency());
    assertFalse(path.satisfied());
  }

  @Test
  void randomDivesHaveSoundExplanations() {
    Random random = new Random(9);
    int explained = 0;
    for (int trial = 0; trial < TRIALS; trial++) {
      int n = 2 + random.nextInt(6);
      int m = random.nextInt(n * n / 2 + 1);
      int[] from = new int[m];
      int[] to = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = random.nextInt(n);
        to[e] = random.nextInt(n);
      }
      Store store = new Store();
      IntVar[] c = booleans(store, n);
      AtomicTrail trail = new AtomicTrail(store);
      ExplanationChecker checker = new ExplanationChecker(trail);
      Clique clique = new Clique(from, to, c);
      store.impose(clique);
      boolean ok = store.consistency();
      int level = 0;
      while (ok) {
        List<IntVar> open = new ArrayList<>();
        for (IntVar v : c) {
          if (!v.singleton()) {
            open.add(v);
          }
        }
        if (open.isEmpty()) {
          assertTrue(clique.satisfied());
          break;
        }
        store.setLevel(++level);
        IntVar v = open.get(random.nextInt(open.size()));
        int before = trail.size();
        int value = random.nextInt(4) == 0 ? 0 : 1;
        v.domain.in(level, v, value, value);
        ok = store.consistency();
        for (int entry = before + 1; entry < trail.size(); entry++) {
          if (trail.reason(entry) == clique) {
            EntryList out = new EntryList();
            assertTrue(clique.explain(trail, entry, out));
            assertNull(checker.checkReason(entry, out));
            explained++;
          }
        }
        if (!ok) {
          EntryList out = new EntryList();
          if (clique.explainFailure(trail, out)) {
            assertNull(checker.checkFailure(clique, out));
            explained++;
          }
        }
      }
      trail.detach();
    }
    assertTrue(explained > 200, "explained " + explained);
  }
}
