/*
 * XneqY.java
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

package org.jacop.constraints;

import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.Copyable;
import org.jacop.api.VarMap;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.LinearExplainable;
import org.jacop.lcg.LinearForm;
import org.jacop.lcg.ShiftExplanation;

/**
 * Constraints X #\= Y.
 *
 * <p>Domain consistency is used.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class XneqY extends AbstractConstraintXandY implements Copyable<XneqY>, LinearExplainable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /**
   * It constructs X != Y constraint.
   *
   * @param x variable x.
   * @param y variable y.
   */
  public XneqY(IntVar x, IntVar y) {

    super(idNumber, x, y);
  }

  @Override
  public void consistency(final Store store) {
    if (x == y) {
      // x != x never holds
      throw Store.failException;
    }

    if (y.singleton()) {
      x.domain.inComplement(store.level, x, y.min());
    }

    if (x.singleton()) {
      y.domain.inComplement(store.level, y, x.min());
    }

    // with one variable fixed, the other no longer holds its value: no change can prune
    if (x.singleton() || y.singleton()) {
      removeConstraint();
    }
  }

  @Override
  protected int getDefaultNestedNotConsistencyPruningEvent() {
    return IntDomain.GROUND;
  }

  @Override
  protected int getDefaultNestedConsistencyPruningEvent() {
    return IntDomain.ANY;
  }

  @Override
  protected int getDefaultNotConsistencyPruningEvent() {
    return IntDomain.ANY;
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.GROUND;
  }

  @Override
  public void notConsistency(final Store store) {

    // under lazy clause generation a large variable takes only the bounds of a sparse one, as in
    // XeqY: every value removed between them would be an atom
    AtomicTrail.equate(store, x, y);
  }

  @Override
  public boolean notSatisfied() {
    return x == y || x.singleton() && y.singleton() && x.min() == y.min();
  }

  @Override
  public boolean satisfied() {
    return !x.domain.isIntersecting(y.domain);
  }

  @Override
  public String toString() {
    return id() + " : XneqY(" + x + ", " + y + " )";
  }

  @Override
  public XneqY copy(VarMap map) {
    return new XneqY(map.get(x), map.get(y));
  }

  @Override
  public LinearForm linearForm() {
    return getClass() == XneqY.class && x != y
        ? new LinearForm(new IntVar[] {x, y}, new long[] {1, -1}, 0, LinearForm.NE)
        : null;
  }

  // the negation x = y propagates on domains
  @Override
  public boolean explainNegated(AtomicTrail trail, int entry, EntryList out) {
    if (getClass() != XneqY.class || x == y) {
      return false;
    }
    return trail.variable(entry) == x
        ? ShiftExplanation.explain(trail, entry, x, y, 0, out)
        : ShiftExplanation.explain(trail, entry, y, x, 0, out);
  }

  @Override
  public boolean explainNegatedFailure(AtomicTrail trail, EntryList out) {
    return getClass() == XneqY.class
        && x != y
        && ShiftExplanation.explainFailure(trail, x, y, 0, out);
  }
}
