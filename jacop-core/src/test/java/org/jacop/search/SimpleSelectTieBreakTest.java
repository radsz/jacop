/*
 * SimpleSelectTieBreakTest.java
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

package org.jacop.search;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.List;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.junit.jupiter.api.Test;

/**
 * Checks that input order tie-breaking follows the order the variables were given in, after the
 * selector has moved variables around in its search array.
 */
class SimpleSelectTieBreakTest {

  @Test
  void tieGoesToEarliestInputVariableAfterSwaps() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 4);
    }
    SimpleSelect<IntVar> select =
        new SimpleSelect<>(x, new SmallestDomain<>(), new IndomainMin<>());

    // the search array is now x3, x1, x2, x0; every domain has the same size
    select.placeSearchVariable(0, 3);

    assertSame(x[0], select.getChoiceVariable(0));
    assertSame(x[1], select.getChoiceVariable(1));
  }

  @Test
  void smallerDomainWinsOverInputOrder() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, i == 2 ? 2 : 4);
    }
    SimpleSelect<IntVar> select =
        new SimpleSelect<>(x, new SmallestDomain<>(), new IndomainMin<>());

    assertSame(x[2], select.getChoiceVariable(0));
    // x2 moved to the front and x0 to its place: x2, x1, x0
    assertSame(x[0], select.getChoiceVariable(1));
  }

  @Test
  void smallestSpanBreaksTiesOfSmallestDomain() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    // three values each: x0 = {0, 4, 8} spans 9, x1 = {1, 2, 3} spans 3, x2 = {0..9} has ten
    x[0] = new IntVar(store, "x0", 0, 0);
    x[0].addDom(4, 4);
    x[0].addDom(8, 8);
    x[1] = new IntVar(store, "x1", 1, 3);
    x[2] = new IntVar(store, "x2", 0, 9);
    SimpleSelect<IntVar> select =
        new SimpleSelect<>(x, new SmallestDomain<>(), new SmallestSpan<>(), new IndomainMin<>());
    assertSame(x[1], select.getChoiceVariable(0));

    // without the tie-breaker the first of the smallest domains is chosen
    SimpleSelect<IntVar> plain = new SimpleSelect<>(x, new SmallestDomain<>(), new IndomainMin<>());
    assertSame(x[0], plain.getChoiceVariable(0));
  }

  @Test
  void splitSearchFixesAVariableToItsMaximumBeyondTheIntegerRangeOfDomains() {
    // SplitSelect with the right branch first fixes a variable whose chosen value is its maximum
    // by x = value; XeqC rejected a constant beyond MIN_INT..MAX_INT, which a domain can hold, so
    // the search threw IllegalArgumentException
    for (int top : new int[] {600_000_001, Integer.MAX_VALUE}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", top - 1, top);
      SplitSelect<IntVar> select =
          new SplitSelect<>(new IntVar[] {x}, null, new IndomainMax<IntVar>());
      select.leftFirst = false;
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.setAssignSolution(false);
      search.labeling(store, select);
      assertEquals(2, search.getSolutionListener().solutionsNo());
    }
  }

  @Test
  void valueSelectorsPickAValueOfADomainOfMoreThan2To31Values() {
    // IndomainMiddle, IndomainMedian and IntervalDomain.getRandomValue computed the span of the
    // domain in int: on -2^31..-1, 1..2^31-1 the middle wrapped and the interval walk threw
    // ArrayIndexOutOfBoundsException, the median fell through to 0, which the domain does not
    // hold, and the random value threw IllegalArgumentException (bound must be positive)
    Store store = new Store();
    IntervalDomain[] domains = {
      new IntervalDomain(Integer.MIN_VALUE, Integer.MAX_VALUE),
      new IntervalDomain(-2_000_000_000, 2_000_000_000),
      new IntervalDomain(-2_000_000_000, 2_000_000_000)
    };
    domains[0] = (IntervalDomain) domains[0].subtract(0, 0);
    domains[2] = (IntervalDomain) domains[2].subtract(-5, 5);
    for (IntervalDomain d : domains) {
      IntVar x = new IntVar(store, d);
      for (Indomain<IntVar> select :
          List.<Indomain<IntVar>>of(
              new IndomainMiddle<>(),
              new IndomainMedian<>(),
              new IndomainRandom<>(1),
              new IndomainSimpleRandom<>())) {
        for (int k = 0; k < 20; k++) {
          int v = select.indomain(x);
          assertTrue(d.contains(v), select.getClass().getSimpleName() + " " + v + " on " + d);
        }
      }
    }
  }
}
