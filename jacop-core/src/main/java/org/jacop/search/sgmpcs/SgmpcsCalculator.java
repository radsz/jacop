/*
 * SgmpcsCalculator.java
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

package org.jacop.search.sgmpcs;

import lombok.Getter;
import lombok.Setter;
import org.jacop.core.Var;
import org.jacop.search.ConsistencyListener;

/**
 * Defines functionality for SGMPCS search.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class SgmpcsCalculator<T extends Var> implements ConsistencyListener {

  @Getter int numberFails;

  @Getter @Setter int failLimit;

  private ConsistencyListener[] children;

  /**
   * Constructs an SGMPCS calculator with the specified fail limit.
   *
   * @param limit the maximum number of fails allowed.
   */
  public SgmpcsCalculator(int limit) {
    failLimit = limit;
  }

  /**
   * It is executed right after consistency of the current search node. The return code specifies if
   * the search should continue with or exit the current search node.
   */
  public boolean executeAfterConsistency(boolean consistent) {

    if (children != null) {
      boolean code = false;
      for (ConsistencyListener child : children) {
        code |= child.executeAfterConsistency(consistent);
      }
      consistent &= code;
    }

    if (numberFails >= failLimit) {
      return false;
    } else {
      if (!consistent) {
        numberFails++;
      }

      return consistent;
    }
  }

  /**
   * Sets an array of children consistency listeners.
   *
   * @param children the array of consistency listeners to be set as children.
   */
  public void setChildrenListeners(ConsistencyListener[] children) {
    this.children = children;
  }

  /**
   * Sets a single child consistency listener.
   *
   * @param child the consistency listener to be set as a child.
   */
  public void setChildrenListeners(ConsistencyListener child) {
    this.children = new ConsistencyListener[] {child};
  }
}
