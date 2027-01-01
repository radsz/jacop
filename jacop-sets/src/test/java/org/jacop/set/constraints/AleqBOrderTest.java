/*
 * AleqBOrderTest.java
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
package org.jacop.set.constraints;

import static org.junit.jupiter.api.Assertions.assertEquals;

import java.util.Arrays;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetVar;
import org.junit.jupiter.api.Test;

/** The order automaton of AltB and AleB, from issues found while porting JaCoP to Rust. */
class AleqBOrderTest {

  /**
   * propagateOrder compared the size of lub with itself after inLubComplement had narrowed the same
   * object in place, so it stopped before its fixpoint (#1048, #1052).
   */
  @Test
  void oneConsistencyReachesTheFixpoint() {
    Store store = new Store();
    IntervalDomain lub = new IntervalDomain(3, 4);
    lub.unionAdapt(6, 18);
    SetVar a = new SetVar(store, "a", new BoundSetDomain(new IntervalDomain(), lub));
    SetVar b =
        new SetVar(store, "b", new BoundSetDomain(new IntervalDomain(), new IntervalDomain(2, 8)));
    a.domain.inCardinality(store.level, a, 1, 15);
    b.domain.inCardinality(store.level, b, 6, 7);
    store.impose(new AltB(a, b));
    store.consistency();
    String once = a + "  " + b;
    store.impose(new AltB(a, b));
    store.consistency();
    assertEquals(a + "  " + b, once);
    assertEquals(3, a.domain.glb().min());
    assertEquals("{3..8}", b.domain.glb().toString());
  }

  /**
   * shift and unshift moved the 64-bit mask of the counts by nb = 64, which Java takes as 0: with b
   * able to take 63 more elements, an element of a whose cardinality is 0 was taken as possible
   * (#1049).
   */
  @Test
  void countsOfSixtyFourElementsOfB() {
    for (int open : new int[] {63, 64, 65}) {
      int[] a = new int[open + 1];
      int[] b = new int[open + 1];
      Arrays.fill(a, 1);
      Arrays.fill(b, 3);
      a[0] = 3;
      AbstractAleqB.Order r =
          AbstractAleqB.order(a, b, new int[] {0, 0}, new int[] {0, open - 1}, false);
      assertEquals(1, r.supA[0], "b can take " + (open - 1) + " elements");
    }
  }
}
