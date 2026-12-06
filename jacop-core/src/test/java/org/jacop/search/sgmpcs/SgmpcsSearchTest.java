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
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.time.Duration;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.SumInt;
import org.jacop.constraints.XneqY;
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

  /**
   * A problem with fewer solutions than elite solutions keeps all of them as elite, and one without
   * solution is reported as such.
   */
  @Test
  void fewerSolutionsThanEliteSize() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", -20, 20);
    store.impose(new LinearInt(new IntVar[] {x, y}, new int[] {1, 1}, "==", 3));
    store.impose(new LinearInt(new IntVar[] {x, y}, new int[] {1, -1}, ">=", 2));
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {1, 2, -1}, "==", 0));
    // the only solution is (3,0) with cost 3
    SgmpcsSearch search = new SgmpcsSearch(store, new IntVar[] {x, y}, cost);
    search.setPrintInfo(false);
    search.setTimeOut(5);
    assertTrue(search.search());
    assertArrayEquals(new int[] {3, 0}, search.lastSolution());
    assertEquals(3, search.lastCost());

    Store empty = new Store();
    IntVar a = new IntVar(empty, "a", 0, 3);
    IntVar b = new IntVar(empty, "b", 0, 3);
    IntVar c = new IntVar(empty, "c", 0, 20);
    empty.impose(new LinearInt(new IntVar[] {a, b, c}, new int[] {1, 1, -1}, "==", 0));
    empty.impose(new LinearInt(new IntVar[] {a, b}, new int[] {1, 1}, ">=", 7));
    SgmpcsSearch none = new SgmpcsSearch(empty, new IntVar[] {a, b}, c);
    none.setPrintInfo(false);
    none.setTimeOut(5);
    assertFalse(none.search());
    assertNull(none.lastSolution());
  }

  /** Elite solutions given by the caller hold the cost after the values of the variables. */
  @Test
  void givenEliteSolutionsReadTheCostAfterTheVariables() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {1, 1, -1}, "==", -5));
    SgmpcsSearch search = new SgmpcsSearch(store, new IntVar[] {x, y}, cost);
    search.setPrintInfo(false);
    search.setTimeOut(5);
    search.setEliteSolutions(new int[][] {{3, 3, 11}, {2, 3, 10}, {3, 2, 10}, {1, 3, 9}});
    assertTrue(search.search());
    assertArrayEquals(new int[] {0, 0}, search.lastSolution());
    assertEquals(5, search.lastCost());
  }

  /** The time-out covers the initial search for elite solutions. */
  @Test
  void timeOutStopsTheInitialSearch() {
    // 13 pigeons in 12 holes: plain depth-first search needs minutes to show there is no solution
    Store store = new Store();
    IntVar[] x = new IntVar[13];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, x.length - 2);
    }
    for (int i = 0; i < x.length; i++) {
      for (int j = i + 1; j < x.length; j++) {
        store.impose(new XneqY(x[i], x[j]));
      }
    }
    IntVar cost = new IntVar(store, "cost", 0, 1000);
    store.impose(new SumInt(x, "==", cost));
    SgmpcsSearch search = new SgmpcsSearch(store, x, cost);
    search.setPrintInfo(false);
    search.setTimeOut(1);
    assertFalse(assertTimeoutPreemptively(Duration.ofSeconds(20), search::search));
    assertNull(search.lastSolution());
  }
}
