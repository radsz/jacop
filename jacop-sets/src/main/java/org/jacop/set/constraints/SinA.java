/*
 * SinA.java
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

package org.jacop.set.constraints;

import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.IntDomain;
import org.jacop.core.Store;
import org.jacop.set.core.SetDomain;
import org.jacop.set.core.SetVar;

/**
 * It creates an inclusion set constraint to make sure that provided set is included in a set
 * variable a.
 *
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
public class SinA extends PrimitiveConstraint {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** It specifies the set s which must be in variable a. */
  private final IntDomain set;

  /** It specifies variable a within which it must contains set s. */
  private final SetVar a;

  /** It specifies if the inclusion relation is strict. */
  private final boolean strict;

  /**
   * It creates a set inclusion constraint.
   *
   * @param a variable which value must include a provided set.
   * @param set a set that must be included within a provided set variable a.
   * @param strict it specifies if the inclusion relation is strict.
   */
  public SinA(IntDomain set, SetVar a, boolean strict) {

    checkInputForNullness(new String[] {"set", "a"}, new Object[] {set, a});

    numberId = idNumber.incrementAndGet();

    this.a = a;
    this.set = set;
    this.strict = strict;

    setScope(a);
  }

  /**
   * It creates a set inclusion constraint. It is not strict by default.
   *
   * @param a variable which value must include a provided set.
   * @param set a set that must be included within a provided set variable a.
   */
  public SinA(IntDomain set, SetVar a) {

    this(set, a, false);
  }

  @Override
  public void consistency(Store store) {

    a.domain.inGlb(store.level, a, set);

    if (strict) {
      if (set.getSize() < Integer.MAX_VALUE) {
        a.domain.inCardinality(store.level, a, set.getSize() + 1, Integer.MAX_VALUE);
      } else if (a.domain.lub().eq(set)) {
        // a saturated size has no successor to bound the cardinality with: a holds no more than set
        throw Store.failException;
      }
    }
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return SetDomain.ANY;
  }

  @Override
  public boolean satisfied() {
    return a.domain.glb().contains(set)
        && (!strict
            || a.domain.glb().getSize() > set.getSize()
            || a.domain.card().min() > set.getSize());
  }

  @Override
  public String toString() {
    return id() + " : SinA(" + set + " '< " + a + ")";
  }

  @Override
  protected int getDefaultNestedNotConsistencyPruningEvent() {
    return SetDomain.ANY;
  }

  @Override
  protected int getDefaultNestedConsistencyPruningEvent() {
    return SetDomain.ANY;
  }

  @Override
  protected int getDefaultNotConsistencyPruningEvent() {
    return SetDomain.ANY;
  }

  @Override
  public void notConsistency(Store store) {

    if (set.getSize() > a.domain.lub().getSize() + 1L) {
      return;
    }

    if (!a.domain.lub().contains(set)) {
      return;
    }

    IntDomain result = set.subtract(a.domain.glb());

    if (result.isEmpty()) {
      if (strict) {
        if (set.getSize() < a.domain.glb().getSize()) {
          throw Store.failException;
        } else {
          // set contains only elements within a.domain.glb()
          // set does not have less elements a.domain.glb()
          // => a must be equal to set to make strict relation not true.
          a.domain.inLub(store.level, a, set);
        }
      } else {
        throw Store.failException;
      }
    }

    if (!strict && result.getSize() == 1) {
      a.domain.inLubComplement(store.level, a, result.value());
    }

    if (strict && result.getSize() == 1 && set.getSize() - 1 < a.domain.glb().getSize()) {
      a.domain.inLubComplement(store.level, a, result.value());
    }
  }

  @Override
  public boolean notSatisfied() {
    return !a.domain.lub().contains(set) || (strict && set.eq(a.domain.lub()));
  }
}
