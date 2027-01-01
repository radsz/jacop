/*
 * IndomainMedian.java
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

import static org.jacop.core.Store.ASSERTS_ENABLED;

import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.core.IntervalEnumeration;
import org.jacop.core.ValueEnumeration;

/**
 * IndomainMedian - implements enumeration method based on the selection of the median value in the
 * domain of FD variable and then right and left values.
 *
 * @param <T> type of variable being used in search.
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class IndomainMedian<T extends IntVar> implements Indomain<T> {

  /** It creates Indomain heuristic which chooses the middle value. */
  public IndomainMedian() {
    // Intentionally empty: default constructor requires no initialization.
  }

  /** It requires IntVar variable. */
  public int indomain(IntVar v) {

    if (ASSERTS_ENABLED && v.singleton()) {
      throw new IllegalStateException(
          String.valueOf("indomain does not work with singleton variables."));
    }

    int size = v.getSize();
    if (size == Integer.MAX_VALUE) {
      // the size saturates: the median of a domain of 2^31 values or more is counted in long
      return medianFromIntervalEnumeration(v.dom(), medianPosition(sizeOf(v.dom())));
    }
    int position = (int) medianPosition(size);
    return medianForDomain(v, position);
  }

  private static long sizeOf(IntDomain dom) {
    long n = 0;
    for (IntervalEnumeration e = dom.intervalEnumeration(); e.hasMoreElements(); ) {
      Interval next = e.nextElement();
      n += (long) next.max() - next.min() + 1;
    }
    return n;
  }

  private int medianForDomain(IntVar v, int position) {
    if (v.domain.domainId() == IntDomain.INTERVAL_DOMAIN_ID) {
      return medianFromIntervalDomain((IntervalDomain) v.domain, position);
    }
    IntDomain dom = v.dom();
    if (dom.isSparseRepresentation()) {
      return medianFromSparseDomain(dom, position);
    }
    return medianFromIntervalEnumeration(dom, position);
  }

  private static long medianPosition(long size) {
    if (size % 2 == 0) {
      return (size >> 1) - 1;
    }
    return size >> 1;
  }

  private static int medianFromIntervalDomain(IntervalDomain domain, int position) {
    for (int i = 0; i < domain.size; i++) {
      int intervalSize = domain.rightElement(i) - domain.leftElement(i) + 1;
      if (intervalSize <= position) {
        position -= intervalSize;
      } else {
        return domain.leftElement(i) + position;
      }
    }
    if (ASSERTS_ENABLED) {
      throw new IllegalStateException(String.valueOf("Indomain Median does not work properly."));
    }
    return 0;
  }

  private static int medianFromSparseDomain(IntDomain dom, int position) {
    ValueEnumeration enumer = dom.valueEnumeration();
    while (enumer.hasMoreElements() && position > 0) {
      enumer.nextElement();
      position--;
    }
    return enumer.nextElement();
  }

  private static int medianFromIntervalEnumeration(IntDomain dom, long position) {
    IntervalEnumeration enumer = dom.intervalEnumeration();
    while (enumer.hasMoreElements()) {
      Interval next = enumer.nextElement();
      long intervalSize = (long) next.max() - next.min() + 1;
      if (intervalSize <= position) {
        position -= intervalSize;
      } else {
        return (int) (next.min() + position);
      }
    }
    if (ASSERTS_ENABLED) {
      throw new IllegalStateException(String.valueOf("Indomain Median does not work properly."));
    }
    return 0;
  }
}
