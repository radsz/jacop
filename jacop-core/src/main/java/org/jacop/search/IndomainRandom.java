/*
 * IndomainRandom.java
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

import java.util.Random;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;

/**
 * IndomainRandom - implements enumeration method based on the selection of the random value in the
 * domain of FD variable. Can split domains into multiple intervals
 *
 * @param <T> type of variable being used in the search.
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
public class IndomainRandom<T extends IntVar> implements Indomain<T> {

  private final Random generator;

  /** It specifies Indomain function, which assigns values randomly. */
  public IndomainRandom() {
    generator = Store.getRandom();
  }

  /**
   * It specifies Indomain function, which assigns values randomly.
   *
   * @param seed it specifies the seed of the random generator.
   */
  public IndomainRandom(int seed) {
    generator = new Random(seed); // NOSONAR not used for security
  }

  /**
   * It returns a randomly selected value from the domain of the variable with uniform probability
   * distribution.
   *
   * @param v the variable for which a value is being selected.
   * @return a randomly selected value from the variable domain.
   */
  public int indomain(IntVar v) {

    if (ASSERTS_ENABLED && v.singleton()) {
      throw new IllegalStateException(
          String.valueOf("Indomain should not be called with singleton domain"));
    }

    IntDomain dom = v.domain;

    int min = dom.min();
    int size = dom.getSize();

    if (size == 0) {
      return min;
    }

    int domainSize = dom.noIntervals();
    long value;
    if (size < Integer.MAX_VALUE) {
      value = generator.nextInt(size);
    } else {
      // the size saturates: a domain of 2^31 values or more is counted in long
      long n = 0;
      for (int i = 0; i < domainSize; i++) {
        n += (long) dom.rightElement(i) - dom.leftElement(i) + 1;
      }
      value = generator.nextLong(n);
    }

    if (domainSize == 1) {
      return (int) (value + min);
    }

    for (int i = 0; i < domainSize; i++) {

      int currentMin = dom.leftElement(i);
      int currentMax = dom.rightElement(i);

      if ((long) currentMax - currentMin + 1 > value) {
        return (int) (currentMin + value);
      } else {
        value -= (long) currentMax - currentMin + 1;
      }
    }

    // Only to satisfy the compiler.
    if (ASSERTS_ENABLED) {
      throw new IllegalStateException(String.valueOf("Error. This code should not be reached."));
    }
    return Integer.MAX_VALUE;
  }
}
