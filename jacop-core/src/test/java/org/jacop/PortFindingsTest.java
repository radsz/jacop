/*
 * PortFindingsTest.java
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

import static org.assertj.core.api.Assertions.assertThat;

import java.util.List;
import org.jacop.constraints.DisjointConditional;
import org.jacop.constraints.ExtensionalSupportMdd;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.search.sgmpcs.SimpleImprovementSearch;
import org.jacop.util.Mdd;
import org.jacop.util.fsm.Fsm;
import org.jacop.util.fsm.FsmState;
import org.jacop.util.fsm.FsmTransition;
import org.junit.jupiter.api.Test;

/** Bugs found while porting JaCoP to Rust (rucop), one small case each, as in their issues. */
class PortFindingsTest {

  private static boolean disjointConditional(int[] a, int[] b) {
    Store store = new Store();
    IntVar[][] r = new IntVar[2][4];
    for (int k = 0; k < 4; k++) {
      r[0][k] = new IntVar(store, "a" + k, a[k], a[k]);
      r[1][k] = new IntVar(store, "b" + k, b[k], b[k]);
    }
    IntVar c = new IntVar(store, "c", 1, 1);
    store.impose(new DisjointConditional(r, List.of(List.of(1, 2)), List.of(c)));
    return store.consistency();
  }

  /**
   * DisjointConditional took a forbidden interval ending at -1 for its "nothing forbidden" sentinel
   * and did not check a rectangle of length 0 strictly inside another (#1028).
   */
  @Test
  void disjointConditionalRejectsOverlappingRectangles() {
    assertThat(disjointConditional(new int[] {-3, -3, 2, 2}, new int[] {-2, -2, 2, 2})).isFalse();
    assertThat(disjointConditional(new int[] {7, 7, 2, 2}, new int[] {8, 8, 2, 2})).isFalse();
    assertThat(disjointConditional(new int[] {2, 2, 4, 4}, new int[] {3, 3, 0, 0})).isFalse();
    assertThat(disjointConditional(new int[] {2, 2, 4, 4}, new int[] {6, 3, 0, 0})).isTrue();
    assertThat(disjointConditional(new int[] {-3, -3, 2, 2}, new int[] {-1, -3, 2, 2})).isTrue();
  }

  /**
   * An Mdd built tuple by tuple, or by Fsm.transformDirectlyIntoMdd, could end with a node beyond
   * its array, which reduce() and describeMdd() read (#1035).
   */
  @Test
  void mddNodesStayInsideTheDiagram() {
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 1, 600), new IntVar(store, "x1", 1, 600)};
    Mdd mdd = new Mdd(x);
    mdd.addTuple(new int[] {1, 1});
    mdd.reduce();
    store.impose(new ExtensionalSupportMdd(mdd));
    assertThat(store.consistency()).isTrue();
    assertThat(x[0].singleton(1) && x[1].singleton(1)).isTrue();

    Store fsmStore = new Store();
    IntVar[] y = {new IntVar(fsmStore, "y0", 1, 600), new IntVar(fsmStore, "y1", 1, 600)};
    Fsm f = new Fsm();
    FsmState s = new FsmState();
    f.allStates.add(s);
    f.initState = s;
    f.finalStates.add(s);
    s.addTransition(new FsmTransition(new IntervalDomain(1, 1), s));
    fsmStore.impose(new ExtensionalSupportMdd(f.transformDirectlyIntoMdd(y)));
    assertThat(fsmStore.consistency()).isTrue();
    assertThat(y[0].singleton(1) && y[1].singleton(1)).isTrue();
  }

  /**
   * SGMPCS logs the failures of the improvement search when the elite solutions took the whole
   * time-out, before any improvement search ran (#1037).
   */
  @Test
  void sgmpcsFailsBeforeTheFirstImprovementSearch() {
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x", 0, 3)};
    SimpleImprovementSearch search = new SimpleImprovementSearch(store, x, x[0]);
    assertThat(search.getNumberFails()).isZero();
    assertThat(search.getFailLimit()).isZero();
  }
}
