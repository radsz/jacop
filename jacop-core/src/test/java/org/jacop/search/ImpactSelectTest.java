/*
 * ImpactSelectTest.java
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

package org.jacop.search;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.List;
import java.util.Random;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.Not;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.XplusCeqZ;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

/**
 * Impact-Based Search (Refalo, CP 2004): the sums over the domains read from the impact tables, and
 * the search, plain and split, finding every solution and the optimum.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
@Timeout(60)
class ImpactSelectTest {

  @Test
  void estimateIsTheSumOverTheDomain() {
    Random random = new Random(7);
    for (int round = 0; round < 50; round++) {
      Store store = new Store();
      IntVar[] x = {
        new IntVar(store, "x0", 0, 9),
        new IntVar(store, "x1", -500, 1499),
        new IntVar(store, "x2", 3, 3 + random.nextInt(2000)),
        new IntVar(store, "x3", 0, 1)
      };
      Impacts impacts = new Impacts(x);
      for (int k = 0; k < 200; k++) {
        int i = random.nextInt(x.length);
        int lo = x[i].min() + random.nextInt(x[i].getSize());
        int hi = Math.min(x[i].max(), lo + random.nextInt(30));
        impacts.observe(i, lo, hi, hi - lo + 1, random.nextDouble());
      }
      store.setLevel(1);
      for (IntVar v : x) {
        // holes and new bounds
        int a = v.min() + random.nextInt(v.getSize());
        int b = Math.min(v.max(), a + random.nextInt(50));
        if (v.getSize() > b - a + 1) {
          v.domain.inComplement(1, v, a);
          if (b > a + 1) {
            v.domain.in(1, v, v.min(), b);
          }
        }
      }
      for (IntVar v : x) {
        double brute = 0.0d;
        for (int a = v.min(); a <= v.max(); a++) {
          if (v.domain.contains(a)) {
            brute += 1.0d - impacts.impact(v, a);
          }
        }
        assertEquals(brute, impacts.estimate(v), 1e-6 * Math.max(1.0d, brute), v.toString());
      }
    }
  }

  private static IntVar[] queens(Store store, int n) {
    IntVar[] q = new IntVar[n];
    for (int i = 0; i < n; i++) {
      q[i] = new IntVar(store, "q" + i, 0, n - 1);
    }
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        store.impose(new XneqY(q[i], q[j]));
        store.impose(new Not(new XplusCeqZ(q[i], j - i, q[j])));
        store.impose(new Not(new XplusCeqZ(q[j], j - i, q[i])));
      }
    }
    return q;
  }

  private static int allSolutions(Store store, SelectChoicePoint<IntVar> select) {
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.labeling(store, select);
    return search.getSolutionListener().solutionsNo();
  }

  @Test
  void findsEveryQueensSolution() {
    Store store = new Store();
    IntVar[] q = queens(store, 8);
    Impacts impacts = new Impacts(q);
    assertEquals(
        92, allSolutions(store, ImpactSelect.of(q, new IndomainImpact<>(impacts), impacts)));
    assertTrue(impacts.probes > 0, impacts.toString());
    assertTrue(impacts.observations > 0, impacts.toString());
  }

  @Test
  void findsEveryQueensSolutionWithSplits() {
    Store store = new Store();
    IntVar[] q = queens(store, 7);
    Impacts impacts = new Impacts(q);
    SelectChoicePoint<IntVar> split =
        new ImpactSelect<>(
            impacts, new SplitSelect<>(q, new ImpactBased<>(impacts), new IndomainMiddle<>()));
    assertEquals(40, allSolutions(store, split));
    assertTrue(impacts.observations > 0, impacts.toString());
  }

  @Test
  void findsEveryQueensSolutionWithNodeImpacts() {
    Store store = new Store();
    IntVar[] q = queens(store, 8);
    Impacts impacts = new Impacts(q).setNodeImpacts(true);
    assertEquals(
        92, allSolutions(store, ImpactSelect.of(q, new IndomainImpact<>(impacts), impacts)));
    assertTrue(impacts.nodeImpactNodes > 0, impacts.toString());
    assertEquals(0, store.level);
  }

  @Test
  void findsEveryQueensSolutionWithAverageImpacts() {
    Store store = new Store();
    IntVar[] q = queens(store, 7);
    VarImpacts<IntVar> impacts =
        new VarImpacts<>(
            q,
            x -> Math.log(x.getSize()),
            x -> List.of(new XeqC(x, x.min()), new XeqC(x, x.max())));
    SelectChoicePoint<IntVar> select =
        new VarImpactSelect<>(
            impacts,
            new SimpleSelect<>(
                q,
                new ImpactAverage<IntVar>(impacts),
                new ImpactRandomTie<IntVar>(impacts),
                new IndomainMin<>()),
            (x, a) -> x.singleton(a));
    assertEquals(40, allSolutions(store, select));
    assertTrue(impacts.probes > 0, impacts.toString());
    assertTrue(impacts.observations > 0, impacts.toString());
  }

  @Test
  void probingLeavesTheStoreAsItWas() {
    Store store = new Store();
    IntVar[] q = queens(store, 6);
    assertTrue(store.consistency());
    store.setLevel(1);
    store.impose(new XneqY(q[0], q[1]));
    Impacts impacts = new Impacts(q);
    impacts.initialise(store);
    assertEquals(1, store.level);
    for (IntVar v : q) {
      assertEquals(6, v.getSize());
    }
    // every first queen in a corner fails nothing at the root, but removes more than a middle one
    assertTrue(impacts.probes >= 36, impacts.toString());
    assertTrue(impacts.impact(q[0], 0) > 1.0d - 1.0d / 6, impacts.toString());
  }

  @Test
  void findsTheOptimum() {
    Random random = new Random(3);
    for (int round = 0; round < 10; round++) {
      int n = 10;
      int[] w = new int[n];
      int[] p = new int[n];
      for (int i = 0; i < n; i++) {
        w[i] = 1 + random.nextInt(20);
        p[i] = 1 + random.nextInt(20);
      }
      int[] optimum = new int[2];
      for (int mode = 0; mode < 2; mode++) {
        Store store = new Store();
        IntVar[] x = new IntVar[n];
        for (int i = 0; i < n; i++) {
          x[i] = new IntVar(store, "x" + i, 0, 2);
        }
        store.impose(new LinearInt(x, w, "<=", 40));
        IntVar cost = new IntVar(store, "cost", -1000, 0);
        int[] np = new int[n + 1];
        IntVar[] all = new IntVar[n + 1];
        for (int i = 0; i < n; i++) {
          np[i] = p[i];
          all[i] = x[i];
        }
        np[n] = 1;
        all[n] = cost;
        store.impose(new LinearInt(all, np, "==", 0));
        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);
        Impacts impacts = new Impacts(x);
        SelectChoicePoint<IntVar> select =
            mode == 0
                ? new SimpleSelect<>(x, null, new IndomainMin<>())
                : ImpactSelect.of(x, new IndomainMax<>(), impacts);
        assertTrue(search.labeling(store, select, cost));
        optimum[mode] = cost.value();
      }
      assertEquals(optimum[0], optimum[1]);
    }
  }
}
