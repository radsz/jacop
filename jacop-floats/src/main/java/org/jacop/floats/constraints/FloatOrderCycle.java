/*
 * FloatOrderCycle.java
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
package org.jacop.floats.constraints;

import java.util.ArrayDeque;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Set;
import org.jacop.constraints.AbstractReifiedConstraint;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.Implies;
import org.jacop.constraints.Reified;
import org.jacop.core.Domain;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;

/**
 * Finds a cycle of float orders through a strict one, which interval propagation refutes only one
 * ulp per pass: x {@literal <} y with y {@literal <=} x over 1e15..2e15 moves each bound by 0.125
 * per pass, about 10^16 passes. The cycle is followed over the imposed orders {@link PltQ}, {@link
 * PlteqQ}, {@link PgtQ}, {@link PgteqQ} and {@link PeqQ}, their reifications whose 0/1 variable is
 * fixed (the negation for 0) and their implications from a 0/1 variable fixed to 1, and only
 * through variables whose every value has an ulp above the precision and above the coarsest
 * precision declared for later searches ({@link FloatDomain#declarePrecisionBound}, off while none
 * is declared): there a variable is a singleton only within one ulp, no two floats are equal within
 * the precision, every narrowing of the cycle removes at least a ulp and is applied, so each leaf
 * of the search fails and failing at once changes no answer. Below that (domains near 0) a strict
 * order is decided within the precision, which is left as it is.
 */
final class FloatOrderCycle {

  /** The calls of a strict order within one propagation after which a cycle is looked for once. */
  static final int CRAWL_CALLS = 100;

  /**
   * The constraints a search looks at, at most: a longer cycle is not found, so a chain of strict
   * orders crawling through n constraints costs O(n) per propagation and not O(n^2).
   */
  static final int SCAN_BUDGET = 512;

  private FloatOrderCycle() {}

  /**
   * Tells whether imposed orders lead from {@code from} back to {@code to} through variables whose
   * values all have an ulp above the current and the declared coarsest precision, looking at no
   * more than {@link #SCAN_BUDGET} constraints.
   *
   * @param from the larger variable of the strict order
   * @param to the smaller variable of the strict order
   * @return true when to {@literal <=} ... {@literal <=} from holds by imposed orders
   */
  static boolean closes(FloatVar from, FloatVar to) {
    if (Double.isNaN(FloatDomain.precisionBound()) || !coarse(from) || !coarse(to)) {
      return false;
    }
    Set<FloatVar> visited = Collections.newSetFromMap(new IdentityHashMap<>());
    ArrayDeque<FloatVar> stack = new ArrayDeque<>();
    visited.add(from);
    stack.push(from);
    int scanned = 0;
    while (!stack.isEmpty() && scanned < SCAN_BUDGET) {
      int n = pushAbove(stack.pop(), to, visited, stack, SCAN_BUDGET - scanned);
      if (n < 0) {
        return true;
      }
      scanned += n;
    }
    return false;
  }

  // pushes the unvisited variables that orders make at least u, looking at no more than budget of
  // its constraints (a hub variable has many): -1 when to is one of them, else the number of
  // constraints looked at
  private static int pushAbove(
      FloatVar u, FloatVar to, Set<FloatVar> visited, ArrayDeque<FloatVar> stack, int budget) {
    Domain d = u.dom();
    if (d.modelConstraints == null) {
      return 0;
    }
    int scanned = 0;
    for (int i = 0; i < d.modelConstraints.length; i++) {
      for (int j = 0; j < d.modelConstraintsToEvaluate[i]; j++) {
        if (scanned++ >= budget) {
          return scanned;
        }
        FloatVar w = above(d.modelConstraints[i][j], u);
        if (w == to) {
          return -1;
        }
        if (w != null && coarse(w) && visited.add(w)) {
          stack.push(w);
        }
      }
    }
    return scanned;
  }

  // the variable that an imposed order, or a reified one whose 0/1 variable is fixed, makes at
  // least u, or null
  private static FloatVar above(Constraint c, FloatVar u) {
    if (c instanceof AbstractReifiedConstraint r && r.b.singleton()) {
      boolean holds = r.b.value() == 1;
      if (holds && (r.getClass() == Reified.class || r.getClass() == Implies.class)) {
        return above(r.c, u, true);
      }
      if (!holds && r.getClass() == Reified.class) {
        return above(r.c, u, false);
      }
      return null;
    }
    return above(c, u, true);
  }

  // the same for an order that holds (or, negated, whose negation holds)
  private static FloatVar above(Constraint c, FloatVar u, boolean holds) {
    if (c instanceof PltQ || c instanceof PlteqQ) {
      AbstractPcompQ o = (AbstractPcompQ) c;
      return other(o.p, o.q, u, holds);
    }
    if (c instanceof PgtQ || c instanceof PgteqQ) {
      AbstractPcompQ o = (AbstractPcompQ) c;
      return other(o.q, o.p, u, holds);
    }
    if (c instanceof PeqQ e && holds) {
      return e.p == u ? e.q : e.p;
    }
    return null;
  }

  // lower <= upper (negated: upper <= lower): the variable above u
  private static FloatVar other(FloatVar lower, FloatVar upper, FloatVar u, boolean holds) {
    if (holds) {
      return lower == u ? upper : null;
    }
    return upper == u ? lower : null;
  }

  // every value of x has an ulp above the precision, now and in any later search, so x is a
  // singleton only within a ulp and no two floats of it are equal within the precision
  // (PeqQ.satisfied takes |x - y| <= precision as equal, which a precision equal to the ulp allows
  // for neighbours)
  private static boolean coarse(FloatVar x) {
    double min = x.min();
    double max = x.max();
    if (min <= 0.0 && max >= 0.0 || !Double.isFinite(min) || !Double.isFinite(max)) {
      return false;
    }
    double nearest = min > 0.0 ? min : -max;
    return Math.ulp(nearest) > Math.max(FloatDomain.precision(), FloatDomain.precisionBound());
  }
}
