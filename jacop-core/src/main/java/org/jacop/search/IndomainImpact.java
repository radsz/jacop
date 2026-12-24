/*
 * IndomainImpact.java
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

import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;

/**
 * Selects the value with the smallest impact (P. Refalo, "Impact-Based Search Strategies for
 * Constraint Programming", CP 2004, Section 5.3): the decision that keeps most of the search space,
 * which for a problem with solutions leaves the most possibilities for the next decisions. Ties go
 * to a value drawn at random (Section 5.3). A variable that is not one of the impacts' variables
 * takes its minimum.
 *
 * @param <T> the type of the variables.
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class IndomainImpact<T extends IntVar> implements Indomain<T> {

  /** Domains larger than this take the value with the smallest impact among their bounds. */
  static final int MAX_SCAN = 4096;

  private final Impacts impacts;

  /**
   * Creates the value heuristic.
   *
   * @param impacts the impacts of the search variables.
   */
  public IndomainImpact(Impacts impacts) {
    this.impacts = impacts;
  }

  @Override
  public int indomain(T v) {
    if (impacts.position(v) < 0) {
      return v.min();
    }
    IntDomain d = v.domain;
    if (d.getSize() > MAX_SCAN) {
      return impacts.impact(v, v.max()) < impacts.impact(v, v.min()) ? v.max() : v.min();
    }
    int best = v.min();
    double bestImpact = Double.POSITIVE_INFINITY;
    int ties = 0;
    for (int k = 0; k < d.noIntervals(); k++) {
      int r = d.rightElement(k);
      for (long a = d.leftElement(k); a <= r; a++) {
        double i = impacts.impact(v, (int) a);
        if (ties > 0 && ImpactsBase.equivalent(i, bestImpact)) {
          // each of the equivalent values is kept with the same probability
          ties++;
          if (Store.getRandom().nextInt(ties) == 0) {
            best = (int) a;
          }
        } else if (i < bestImpact) {
          bestImpact = i;
          best = (int) a;
          ties = 1;
        }
      }
    }
    return best;
  }

  @Override
  public String toString() {
    return "IndomainImpact";
  }
}
