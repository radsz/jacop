/*
 * ArgMax.java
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

import java.util.List;
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.Copyable;
import org.jacop.api.VarMap;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;

/**
 * ArgMax constraint provides the index of the maximum variable from all variables on the list.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class ArgMax extends AbstractArgMinMax implements Copyable<ArgMax> {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /**
   * It constructs max constraint.
   *
   * @param maxIndex variable denoting the index of the maximum value
   * @param list the array of variables for which the index of the maximum value is imposed.
   * @param indexOffset the offset for the index that is computed from 1 by default (if needed from
   *     0, use -1 for this parameter)
   */
  public ArgMax(IntVar[] list, IntVar maxIndex, int indexOffset) {
    this(list, maxIndex);
    this.indexOffset = indexOffset;
  }

  /**
   * It constructs max constraint with default index offset of 0.
   *
   * @param list the array of variables for which the index of the maximum value is imposed.
   * @param maxIndex variable denoting the index of the maximum value
   */
  public ArgMax(IntVar[] list, IntVar maxIndex) {
    super(idNumber, list, maxIndex);
  }

  /**
   * It constructs max constraint.
   *
   * @param maxIndex variable denoting index of the maximum value
   * @param variables the array of variables for which the maximum value is imposed.
   * @param indexOffset the offset for the index that is computed from 1 by default (if needed from
   *     0, use -1 for this parameter)
   */
  public ArgMax(List<? extends IntVar> variables, IntVar maxIndex, int indexOffset) {
    this(variables, maxIndex);
    this.indexOffset = indexOffset;
  }

  /**
   * It constructs max constraint with default index offset of 0.
   *
   * @param variables the list of variables for which the index of the maximum value is imposed.
   * @param maxIndex variable denoting the index of the maximum value
   */
  public ArgMax(List<? extends IntVar> variables, IntVar maxIndex) {
    this(variables.toArray(new IntVar[0]), maxIndex);
  }

  @Override
  public void consistency(Store store) {

    if (init.begin(store)) {
      extremeIndex.domain.in(store.level, extremeIndex, 1 + indexOffset, list.length + indexOffset);
    }

    do {
      store.propagationHasOccurred = false;
      propagateMax(store);
    } while (store.propagationHasOccurred);
  }

  private void propagateMax(Store store) {
    int[] lbUbPos = findLbUbPosForMax();
    int lb = lbUbPos[0];
    int ub = lbUbPos[1];
    int pos = lbUbPos[2];

    if (lb == ub) {
      extremeIndex.domain.inMax(store.level, extremeIndex, pos + 1 + indexOffset);
    }

    pruneIndexToFirstExtremum(store, true);

    int[] ubPos = findUbPosForMax();
    int ub2 = ubPos[0];
    int pos2 = ubPos[1];
    if (list[pos2].singleton()) {
      extremeIndex.domain.in(
          store.level, extremeIndex, pos2 + 1 + indexOffset, pos2 + 1 + indexOffset);
    }

    if (extremeIndex.singleton()) {
      pruneWhenExtremeIndexSingletonMax(store);
    } else {
      pruneWhenExtremeIndexNotSingletonMax(store, ub2);
    }
  }

  // the bounds start beyond every domain, so that a variable at the end of the range has a position
  private int[] findLbUbPosForMax() {
    int lb = Integer.MIN_VALUE;
    int ub = Integer.MIN_VALUE;
    int pos = -1;
    for (ValueEnumeration e = extremeIndex.dom().valueEnumeration(); e.hasMoreElements(); ) {
      int cp = e.nextElement();
      int i = cp - 1 - indexOffset;
      int vDomMin = list[i].min();
      if (pos < 0 || lb < vDomMin) {
        lb = vDomMin;
        pos = i;
      }
      int vDomMax = list[i].max();
      if (ub < vDomMax) {
        ub = vDomMax;
      }
    }
    return new int[] {lb, ub, pos};
  }

  private int[] findUbPosForMax() {
    int ub = Integer.MIN_VALUE;
    int pos = -1;
    for (ValueEnumeration e = extremeIndex.dom().valueEnumeration(); e.hasMoreElements(); ) {
      int i = e.nextElement() - 1 - indexOffset;
      int vDomMax = list[i].max();
      if (pos < 0 || ub < vDomMax) {
        ub = vDomMax;
        pos = i;
      }
    }
    return new int[] {ub, pos};
  }

  private void pruneWhenExtremeIndexSingletonMax(Store store) {
    int idx = extremeIndex.value() - 1 - indexOffset;
    IntVar y = list[idx];
    for (int i = 0; i < list.length; i++) {
      IntVar x = list[i];
      if (i < idx) {
        if (y.max() == Integer.MIN_VALUE || x.min() == Integer.MAX_VALUE) {
          throw Store.failException;
        }
        x.domain.inMax(store.level, x, y.max() - 1);
        y.domain.inMin(store.level, y, x.min() + 1);
      } else {
        x.domain.inMax(store.level, x, y.max());
        y.domain.inMin(store.level, y, x.min());
      }
    }
  }

  /*
   * Every variable is at most ub, the largest maximum over the positions left in the index. A
   * position k that is not in the index cannot be the first maximum, so some position j of the
   * index is at least x[k] before k, or above it after k: x[k] is at most the largest maximum of
   * the index positions before k, or one less than the largest after k.
   */
  private void pruneWhenExtremeIndexNotSingletonMax(Store store, int ub) {
    int n = list.length;
    long[] after = new long[n + 1];
    after[n] = Long.MIN_VALUE;
    for (int j = n - 1; j >= 0; j--) {
      after[j] = after[j + 1];
      if (extremeIndex.domain.contains(j + 1 + indexOffset)) {
        after[j] = Math.max(after[j], list[j].max());
      }
    }
    long before = Long.MIN_VALUE;
    for (int i = 0; i < n; i++) {
      IntVar v = list[i];
      if (extremeIndex.domain.contains(i + 1 + indexOffset)) {
        v.domain.inMax(store.level, v, ub);
        before = Math.max(before, v.max());
      } else {
        long bound =
            Math.max(before, after[i + 1] == Long.MIN_VALUE ? Long.MIN_VALUE : after[i + 1] - 1);
        if (bound < v.min()) {
          throw Store.failException;
        }
        v.domain.inMax(store.level, v, (int) Math.min(bound, ub));
      }
    }
  }

  @Override
  public boolean satisfied() {
    return firstExtremumEntailed(true);
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());

    result.append(" : ArgMax(  [ ");
    appendArrayToString(result, list);

    result.append("], ").append(this.extremeIndex);
    result.append(", ").append(indexOffset).append(")");

    return result.toString();
  }

  @Override
  public ArgMax copy(VarMap map) {
    return new ArgMax(map.get(list), map.get(extremeIndex), indexOffset);
  }
}
