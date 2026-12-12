/*
 * XplusCneqZ.java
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
 * Constraint X + C {@literal !=} Z.
 *
 * <p>Domain consistency is used: a value is removed once the other variable is fixed.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class XplusCneqZ extends AbstractConstraintXandCandZ
    implements Copyable<XplusCneqZ>, LinearExplainable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /**
   * It constructs constraint X + C {@literal !=} Z.
   *
   * @param x variable x.
   * @param c constant c.
   * @param z variable z.
   */
  public XplusCneqZ(IntVar x, int c, IntVar z) {

    super(idNumber, x, c, z);

    checkSumOverflow(x.min(), x.max(), c, c, z.min(), z.max());
  }

  @Override
  public void impose(Store store) {

    if (x == z) {
      if (c == 0) {
        throw new IllegalArgumentException(
            "Arguments to XplusCneqZ are the same and C is 0, the model is trivially inconsistent.");
      }
      // x + c != x holds for every c other than 0.
      return;
    }

    super.impose(store);
  }

  @Override
  public void consistency(final Store store) {
    if (x == z) {
      // x + c != x holds for every c other than 0
      if (c == 0) {
        throw Store.failException;
      }
      return;
    }

    // in long: z - c is no int for c = Integer.MIN_VALUE and z >= 0, and then no value of x
    if (z.singleton() && (long) z.min() - c <= Integer.MAX_VALUE) {
      x.domain.inComplement(store.level, x, z.min() - c);
    }

    if (x.singleton()) {
      z.domain.inComplement(store.level, z, x.min() + c);
    }
  }

  @Override
  protected int getDefaultNestedNotConsistencyPruningEvent() {
    return IntDomain.ANY;
  }

  @Override
  protected int getDefaultNestedConsistencyPruningEvent() {
    return IntDomain.GROUND;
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
    if (x == z) {
      // x + c = x holds only for c = 0; the shifts below would not reach a fixpoint, since the
      // constraint is not woken by its own pruning
      if (c != 0) {
        throw Store.failException;
      }
      return;
    }

    if (store.domainChangeRecorder != null && c != Integer.MIN_VALUE) {
      // under lazy clause generation a large variable takes only the bounds of the shifted other
      // (AtomicTrail.inShift): every value removed between them would be an atom
      do {
        AtomicTrail.inShift(store, x, z.domain, -c);
        AtomicTrail.inShift(store, z, x.domain, c);
      } while ((long) x.min() + c != z.min() || (long) x.max() + c != z.max());
      return;
    }

    // after the two shifts z equals x shifted by c, a fixpoint unless x only keeps its bounds
    if (c == Integer.MIN_VALUE) {
      XplusCeqZ.inShiftedByTwoTo31(store.level, x, z);
    } else {
      x.domain.inShift(store.level, x, z.domain, -c);
    }
    z.domain.inShift(store.level, z, x.domain, c);
    if (x.domain.domainId() == IntDomain.BOUND_DOMAIN_ID) {
      if (c == Integer.MIN_VALUE) {
        XplusCeqZ.inShiftedByTwoTo31(store.level, x, z);
      } else {
        x.domain.inShift(store.level, x, z.domain, -c);
      }
    }
  }

  @Override
  public boolean notSatisfied() {
    if (x == z) {
      return c == 0;
    }
    int xMin = x.min();
    int zMin = z.min();
    return x.singleton(xMin) && z.singleton(zMin) && xMin + c == zMin;
  }

  @Override
  public boolean satisfied() {
    if (x == z) {
      return c != 0;
    }
    return x.max() + c < z.min() || x.min() + c > z.max();
  }

  @Override
  public String toString() {

    return id() + " : XplusCneqZ(" + x + ", " + c + ", " + z + " )";
  }

  @Override
  public XplusCneqZ copy(VarMap map) {
    return new XplusCneqZ(map.get(x), c, map.get(z));
  }

  @Override
  public LinearForm linearForm() {
    return getClass() == XplusCneqZ.class && x != z
        ? new LinearForm(new IntVar[] {x, z}, new long[] {1, -1}, -(long) c, LinearForm.NE)
        : null;
  }

  // the negation x + c = z propagates on domains
  @Override
  public boolean explainNegated(AtomicTrail trail, int entry, EntryList out) {
    if (getClass() != XplusCneqZ.class || x == z) {
      return false;
    }
    return trail.variable(entry) == z
        ? ShiftExplanation.explain(trail, entry, z, x, c, out)
        : ShiftExplanation.explain(trail, entry, x, z, -(long) c, out);
  }

  @Override
  public boolean explainNegatedFailure(AtomicTrail trail, EntryList out) {
    return getClass() == XplusCneqZ.class
        && x != z
        && ShiftExplanation.explainFailure(trail, z, x, c, out);
  }
}
