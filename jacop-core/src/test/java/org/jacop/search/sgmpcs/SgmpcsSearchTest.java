/*
 * SgmpcsSearchTest.java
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

package org.jacop.search.sgmpcs;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;

import org.jacop.constraints.LinearInt;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.junit.jupiter.api.Test;

/** Solution-guided multi-point constructive search against brute force on small models. */
class SgmpcsSearchTest {

  /**
   * When no search improves on the best elite solution, that solution is the result, also without
   * printing.
   */
  @Test
  void bestEliteSolutionIsReportedWithoutPrinting() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {1, 1, -1}, "==", 0));
    SgmpcsSearch search = new SgmpcsSearch(store, new IntVar[] {x, y}, cost);
    search.setPrintInfo(false);
    search.setTimeOut(5);
    search.search();
    assertNotNull(search.lastSolution());
    assertArrayEquals(new int[] {0, 0}, search.lastSolution());
    assertEquals(0, search.lastCost());
  }
}
