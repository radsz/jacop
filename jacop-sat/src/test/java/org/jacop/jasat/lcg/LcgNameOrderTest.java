/*
 * LcgNameOrderTest.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2008 Krzysztof Kuchcinski and Radoslaw Szymanek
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
 * preservation of specified reasonable legal notices and author attributions
 * in accordance with Section 7 of the License.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.jasat.lcg;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.Random;
import java.util.function.IntFunction;
import org.jacop.constraints.LinearInt;
import org.jacop.core.BooleanVar;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.jasat.cdcl.CdclSolver;
import org.junit.jupiter.api.Test;

/**
 * The search of lazy clause generation does not depend on the names of the variables (issue #1020):
 * the same model, made in the same order under other names, makes the same conflicts and finds the
 * same optimum. Ties between equal activities went to the shapes of the activity heaps, which
 * followed walks over hash maps keyed by the names.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class LcgNameOrderTest {

  @Test
  void renamedModelsSearchTheSame() {
    for (long seed = 1; seed <= 8; seed++) {
      long[] plain = solve(seed, i -> "b" + i);
      long[] renamed = solve(seed, i -> "q" + Integer.toHexString(i * 0x9E3779B1) + "_" + i);
      assertEquals(plain[0], renamed[0], "seed " + seed + ": status");
      assertEquals(plain[1], renamed[1], "seed " + seed + ": optimum");
      assertEquals(plain[2], renamed[2], "seed " + seed + ": conflicts");
      assertTrue(plain[2] > 0, "seed " + seed + ": no search");
    }
  }

  // random pseudo-Boolean rows over 0/1 variables, the most often walked through the store's map of
  // names: minimise the number of true variables
  private static long[] solve(long seed, IntFunction<String> name) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int n = 24;
    BooleanVar[] b = new BooleanVar[n];
    for (int i = 0; i < n; i++) {
      b[i] = new BooleanVar(store, name.apply(i));
    }
    for (int k = 0; k < 2 * n; k++) {
      IntVar[] row = new IntVar[4];
      int[] w = new int[4];
      for (int j = 0; j < 4; j++) {
        row[j] = b[rnd.nextInt(n)];
        w[j] = 1 + rnd.nextInt(3);
      }
      store.impose(new LinearInt(row, w, ">=", 2 + rnd.nextInt(3)));
    }
    IntVar cost = new IntVar(store, "cost", 0, n);
    IntVar[] all = new IntVar[n + 1];
    int[] w = new int[n + 1];
    for (int i = 0; i < n; i++) {
      all[i] = b[i];
      w[i] = 1;
    }
    all[n] = cost;
    w[n] = -1;
    store.impose(new LinearInt(all, w, "==", 0));
    LcgSolver solver = new LcgSolver(store);
    int status = solver.minimize(cost);
    long optimum = status == CdclSolver.SAT ? solver.value(cost) : -1;
    return new long[] {status, optimum, solver.sat().conflicts};
  }
}
