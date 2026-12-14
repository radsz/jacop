/*
 * SetImpacts.java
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

package org.jacop.set.search;

import java.util.ArrayList;
import java.util.List;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.IntDomain;
import org.jacop.core.ValueEnumeration;
import org.jacop.search.VarImpacts;
import org.jacop.set.constraints.EinA;
import org.jacop.set.core.SetVar;

/**
 * The impacts of Impact-Based Search (P. Refalo, "Impact-Based Search Strategies for Constraint
 * Programming", CP 2004) over set variables, for {@link org.jacop.search.VarImpactSelect}: the size
 * of a domain is the number of sets between its greatest lower bound and least upper bound,
 * 2<sup>u</sup> for u undecided elements, and each variable is probed before search with the
 * decisions that an undecided element is in the set, at most 2<sup>4</sup> of them spread over the
 * undecided elements (Section 4.3: s = 4).
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class SetImpacts {

  private static final int MAX_PROBES = 16;

  private static final double LOG2 = Math.log(2.0d);

  private SetImpacts() {}

  /**
   * Creates the impacts of the given set variables.
   *
   * @param vars the search variables.
   * @return the impacts.
   */
  public static VarImpacts<SetVar> of(SetVar[] vars) {
    return new VarImpacts<>(vars, SetImpacts::logSize, SetImpacts::elements);
  }

  /**
   * Returns whether the decision that an element is in a set holds: the element is in its greatest
   * lower bound.
   *
   * @param x the set variable.
   * @param element the element.
   * @return whether it holds.
   */
  public static boolean inSet(SetVar x, int element) {
    return x.dom().glb().contains(element);
  }

  static double logSize(SetVar x) {
    return (x.dom().lub().getSize() - x.dom().glb().getSize()) * LOG2;
  }

  private static List<PrimitiveConstraint> elements(SetVar x) {
    IntDomain undecided = x.dom().lub().subtract(x.dom().glb());
    int n = undecided.getSize();
    List<PrimitiveConstraint> probes = new ArrayList<>();
    int step = Math.max(1, (n + MAX_PROBES - 1) / MAX_PROBES);
    int k = 0;
    for (ValueEnumeration e = undecided.valueEnumeration(); e.hasMoreElements(); k++) {
      int element = e.nextElement();
      if (k % step == 0) {
        probes.add(new EinA(element, x));
      }
    }
    return probes;
  }
}
