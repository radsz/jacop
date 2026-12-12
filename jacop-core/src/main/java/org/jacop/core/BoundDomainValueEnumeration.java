/*
 * BoundDomainValueEnumeration.java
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

package org.jacop.core;

import static org.jacop.core.Store.ASSERTS_ENABLED;

/**
 * Defines a methods for enumerating values contained in the BoundDomain.
 *
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
public class BoundDomainValueEnumeration extends ValueEnumeration {

  final BoundDomain domain;
  // long, so that min - 1 does not wrap at Integer.MIN_VALUE
  long current;
  int min;
  int max;

  /**
   * Constructs an enumeration for the specified BoundDomain.
   *
   * @param dom It specifies the BoundDomain for which enumeration of values is performed.
   */
  public BoundDomainValueEnumeration(BoundDomain dom) {
    min = dom.min();
    current = min - 1L;
    max = dom.max();
    domain = dom;
  }

  @Override
  public boolean hasMoreElements() {
    return current < max;
  }

  @Override
  public int nextElement() {
    if (ASSERTS_ENABLED && current >= max) {
      throw new IllegalStateException("Assertion failed");
    }
    return (int) ++current;
  }

  @Override
  public void domainHasChanged() {
    min = domain.min();
    max = domain.max();
    if (current < min - 1L) {
      current = min - 1L;
    }
  }
}
