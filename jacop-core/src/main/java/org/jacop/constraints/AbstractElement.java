/*
 * AbstractElement.java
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

import java.util.function.IntConsumer;
import org.jacop.core.InitOnce;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;

/**
 * Abstract base class for Element constraints that define a relation list[index - indexOffset] =
 * value. Provides shared fields and methods common to all Element constraint variants.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public abstract class AbstractElement extends Constraint {

  /** It specifies variable index within an element constraint list[index - indexOffset] = value. */
  protected final IntVar index;

  /** It specifies indexOffset within an element constraint list[index - indexOffset] = value. */
  protected final int indexOffset;

  /** Restricts the index to the positions of the list, in the first consistency call. */
  protected final InitOnce init = new InitOnce();

  /**
   * Constructs the common part of an element constraint.
   *
   * @param index variable index
   * @param indexOffset shift applied to index variable.
   */
  protected AbstractElement(IntVar index, int indexOffset) {
    this.index = index;
    this.indexOffset = indexOffset;
  }

  /**
   * Returns the length of the list array.
   *
   * @return length of list array.
   */
  protected abstract int listLength();

  /**
   * Checks if the index can still take a value outside the positions of the list, as it can before
   * the first consistency call.
   *
   * @return true if the index has a value outside the list.
   */
  protected boolean indexOutsideList() {
    // in long: with an offset near the ends of the int range the positions pass them
    return index.min() < 1L + indexOffset || index.max() > (long) listLength() + indexOffset;
  }

  /**
   * Tells whether the index can take the value of a position of the list. A position whose value
   * index = position + 1 + indexOffset passes Integer.MAX_VALUE has none: in int it wrapped to a
   * value near Integer.MIN_VALUE.
   *
   * @param position the position, from 0.
   * @return true if the index holds the value of the position.
   */
  protected boolean indexContains(int position) {
    long v = (long) position + 1 + indexOffset;
    return v <= Integer.MAX_VALUE && index.domain.contains((int) v);
  }

  /**
   * Returns the number of positions of the list whose index value is an int: all of them unless the
   * offset is within the list length of Integer.MAX_VALUE.
   *
   * @return the number of positions the index can address.
   */
  protected int addressablePositions() {
    return (int) Math.min(listLength(), Math.max(0L, (long) Integer.MAX_VALUE - indexOffset));
  }

  /**
   * Common impose logic of the element constraints.
   *
   * @param store the constraint store.
   */
  protected void imposeInit(Store store) {
    super.impose(store);
  }

  /**
   * Performs the first consistency check initialization: narrows index domain to valid range.
   *
   * @param store the constraint store.
   */
  protected void initFirstConsistencyCheck(Store store) {
    // the positions whose index value passes Integer.MAX_VALUE cannot be taken
    int addressable = addressablePositions();
    if (addressable == 0) {
      throw Store.failException;
    }
    index.domain.in(store.level, index, 1 + indexOffset, addressable + indexOffset);
  }

  /**
   * Checks if two integer variable domains are disjoint.
   *
   * @param v1 the first variable
   * @param v2 the second variable
   * @return true if the domains are disjoint, false otherwise
   */
  protected static boolean disjoint(IntVar v1, IntVar v2) {
    return v1.min() > v2.max() || v2.min() > v1.max() || !v2.domain.isIntersecting(v1.domain);
  }

  /**
   * Checks if an integer variable domain and an integer value are disjoint.
   *
   * @param v1 the variable domain
   * @param v2 the integer value
   * @return true if the domain and value are disjoint, false otherwise
   */
  protected static boolean disjoint(IntDomain v1, int v2) {
    if (v1.min() > v2 || v2 > v1.max()) {
      return true;
    } else {
      return !v1.contains(v2);
    }
  }

  /**
   * Checks if an integer variable and an integer value are disjoint.
   *
   * @param v1 the variable
   * @param v2 the integer value
   * @return true if the variable domain and value are disjoint, false otherwise
   */
  protected static boolean disjoint(IntVar v1, int v2) {
    return disjoint(v1.domain, v2);
  }

  /**
   * Checks if the constraint is satisfied for element constraints with variable lists. The value
   * must be singleton, and for each index in the index domain, the corresponding list element must
   * be singleton and equal to the value.
   *
   * @param list the list of variables
   * @param value the value variable
   * @return true if the constraint is satisfied, false otherwise
   */
  protected boolean satisfiedForVariableList(IntVar[] list, IntVar value) {
    boolean sat = value.singleton();
    if (sat) {
      int v = value.min();
      ValueEnumeration e = index.domain.valueEnumeration();
      while (sat && e.hasMoreElements()) {
        IntVar fdv = list[e.nextElement() - 1 - indexOffset];
        sat = fdv.singleton() && fdv.min() == v;
      }
    }
    return sat;
  }

  /**
   * Checks if the constraint is satisfied for element constraints with integer lists. The value
   * must be singleton, and for each index in the index domain, the corresponding list element must
   * equal the value.
   *
   * @param list the list of integers
   * @param value the value variable
   * @return true if the constraint is satisfied, false otherwise
   */
  protected boolean satisfiedForIntegerList(int[] list, IntVar value) {
    boolean sat = value.singleton();
    if (sat) {
      int v = value.min();
      ValueEnumeration e = index.domain.valueEnumeration();
      while (sat && e.hasMoreElements()) {
        int fdv = list[e.nextElement() - 1 - indexOffset];
        sat = fdv == v;
      }
    }
    return sat;
  }

  /**
   * Builds the toString representation for this element constraint.
   *
   * @param constraintName the name of the specific element constraint variant.
   * @param listArray the list array (int[] or Object[]).
   * @param value the value variable.
   * @param includeOffset whether to include indexOffset in the output.
   * @return string representation of the constraint.
   */
  protected String buildToString(
      String constraintName, Object listArray, Object value, boolean includeOffset) {
    StringBuilder result = new StringBuilder(id());
    result.append(" : ").append(constraintName).append("( ").append(index).append(", [");
    appendList(result, listArray);
    result.append("], ").append(value);
    if (includeOffset) {
      result.append(", ").append(indexOffset);
    }
    result.append(" )");
    return result.toString();
  }

  private void appendList(StringBuilder sb, Object listArray) {
    if (listArray instanceof int[] intArr) {
      appendArrayWithCommas(sb, intArr.length, i -> sb.append(intArr[i]));
    } else if (listArray instanceof double[] doubleArr) {
      appendArrayWithCommas(sb, doubleArr.length, i -> sb.append(doubleArr[i]));
    } else if (listArray instanceof Object[] objArr) {
      appendArrayWithCommas(sb, objArr.length, i -> sb.append(objArr[i]));
    }
  }

  private void appendArrayWithCommas(StringBuilder sb, int length, IntConsumer appendElement) {
    for (int i = 0; i < length; i++) {
      if (i > 0) {
        sb.append(", ");
      }
      appendElement.accept(i);
    }
  }

  /**
   * Returns the index variable.
   *
   * @return the variable that selects the position in the list.
   */
  public IntVar index() {
    return index;
  }

  /**
   * Returns the shift applied to the index: the list is read at index - indexOffset, from 1.
   *
   * @return the index offset.
   */
  public int indexOffset() {
    return indexOffset;
  }
}
