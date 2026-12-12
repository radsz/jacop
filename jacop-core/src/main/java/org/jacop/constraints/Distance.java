/*
 * Distance.java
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
import org.jacop.core.InitOnce;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;

/**
 * Constraint |X - Y| #= Z.
 *
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
public class Distance extends AbstractConstraintXandYandZ {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** One-time work of the first consistency call. */
  final InitOnce init = new InitOnce();

  /**
   * Distance between x and y |x-y| = z.
   *
   * @param x first parameter
   * @param y second parameter
   * @param z result
   */
  public Distance(IntVar x, IntVar y, IntVar z) {

    super(idNumber, x, y, z);
  }

  @Override
  public void consistency(final Store store) {

    if (init.begin(store)) {
      z.domain.inMin(store.level, z, 0);
    }

    do {

      store.propagationHasOccurred = false;

      if (x.singleton()) {
        propagateWhenXsingleton(store);
      } else if (y.singleton()) {
        propagateWhenYsingleton(store);
      } else if (z.singleton()) {
        propagateWhenZsingleton(store);
      } else {
        propagateWhenNoneSingleton(store);
      }

    } while (store.propagationHasOccurred);
  }

  // the sums and differences below are long: near the ends of the int range they are no int, and
  // add() keeps only their part within the int range

  /** Adds lo..hi, clipped to the int range, to d. */
  private static void add(IntervalDomain d, long lo, long hi) {
    long l = Math.max(lo, Integer.MIN_VALUE);
    long h = Math.min(hi, Integer.MAX_VALUE);
    if (l <= h) {
      d.unionAdapt((int) l, (int) h);
    }
  }

  private void propagateWhenXsingleton(Store store) {
    long xValue = x.value();
    IntDomain yDom = y.dom();
    int ySize = yDom.noIntervals();
    IntervalDomain tempPlus4Z = new IntervalDomain(ySize);
    for (int i = ySize - 1; i >= 0; i--) {
      if (xValue >= yDom.rightElement(i)) {
        add(tempPlus4Z, xValue - yDom.rightElement(i), xValue - yDom.leftElement(i));
      } else if (xValue >= yDom.leftElement(i)) {
        add(tempPlus4Z, 0, xValue - yDom.leftElement(i));
      }
    }
    IntervalDomain tempMinus4Z = new IntervalDomain(ySize);
    for (int i = 0; i < ySize; i++) {
      if (xValue <= yDom.leftElement(i)) {
        add(tempMinus4Z, -xValue + yDom.leftElement(i), -xValue + yDom.rightElement(i));
      } else if (xValue <= yDom.rightElement(i)) {
        add(tempMinus4Z, 0, -xValue + yDom.rightElement(i));
      }
    }
    tempPlus4Z.addDom(tempMinus4Z);
    z.domain.in(store.level, z, tempPlus4Z);
    store.propagationHasOccurred = false;
    y.domain.in(store.level, y, plusMinus(z.dom(), xValue));
  }

  /**
   * Returns the values c + v and c - v for v in the (non-negative) domain d, within the int range.
   */
  private static IntervalDomain plusMinus(IntDomain d, long c) {
    int size = d.noIntervals();
    IntervalDomain result = new IntervalDomain(2 * size);
    for (int i = size - 1; i >= 0; i--) {
      add(result, c - d.rightElement(i), c - d.leftElement(i));
    }
    for (int i = 0; i < size; i++) {
      add(result, c + d.leftElement(i), c + d.rightElement(i));
    }
    return result;
  }

  private void propagateWhenYsingleton(Store store) {
    long yValue = y.value();
    IntDomain xDom = x.dom();
    int xSize = x.domain.noIntervals();
    IntervalDomain temp4PlusZ = new IntervalDomain(xSize);
    IntervalDomain temp4MinusZ = new IntervalDomain(xSize);
    for (int i = 0; i < xSize; i++) {
      if (xDom.leftElement(i) - yValue >= 0) {
        add(temp4PlusZ, xDom.leftElement(i) - yValue, xDom.rightElement(i) - yValue);
      } else if (xDom.rightElement(i) - yValue >= 0) {
        add(temp4PlusZ, 0, xDom.rightElement(i) - yValue);
      }
    }
    for (int i = xSize - 1; i >= 0; i--) {
      if (xDom.rightElement(i) - yValue <= 0) {
        add(temp4MinusZ, yValue - xDom.rightElement(i), yValue - xDom.leftElement(i));
      } else if (xDom.leftElement(i) - yValue <= 0) {
        add(temp4MinusZ, 0, yValue - xDom.leftElement(i));
      }
    }
    temp4PlusZ.addDom(temp4MinusZ);
    z.domain.in(store.level, z, temp4PlusZ);
    store.propagationHasOccurred = false;
    x.domain.in(store.level, x, plusMinus(z.dom(), yValue));
  }

  private void propagateWhenZsingleton(Store store) {
    long zValue = z.value();
    IntDomain xDom = x.dom();
    int xSize = xDom.noIntervals();
    IntervalDomain tempPlusC = new IntervalDomain(xSize);
    IntervalDomain tempMinusC = new IntervalDomain(xSize);
    for (int i = 0; i < xSize; i++) {
      add(tempPlusC, xDom.leftElement(i) + zValue, xDom.rightElement(i) + zValue);
      add(tempMinusC, xDom.leftElement(i) - zValue, xDom.rightElement(i) - zValue);
    }
    tempPlusC.addDom(tempMinusC);
    y.domain.in(store.level, y, tempPlusC);
    store.propagationHasOccurred = false;
    IntDomain yDom = y.dom();
    int ySize = yDom.noIntervals();
    IntervalDomain tempPlusC2 = new IntervalDomain(ySize);
    IntervalDomain tempMinusC2 = new IntervalDomain(ySize);
    for (int i = 0; i < ySize; i++) {
      add(tempPlusC2, yDom.leftElement(i) + zValue, yDom.rightElement(i) + zValue);
      add(tempMinusC2, yDom.leftElement(i) - zValue, yDom.rightElement(i) - zValue);
    }
    tempPlusC2.addDom(tempMinusC2);
    x.domain.in(store.level, x, tempPlusC2);
  }

  private void propagateWhenNoneSingleton(Store store) {
    long yMin = y.min();
    long yMax = y.max();
    long zMin = z.min();
    long zMax = z.max();
    IntervalDomain xDom1 = new IntervalDomain(2);
    add(xDom1, yMin - zMax, yMax - zMin);
    add(xDom1, yMin + zMin, yMax + zMax);
    // x can become a singleton here, and only the next round propagates on it with the domains
    x.domain.in(store.level, x, xDom1);
    long xMin = x.min();
    long xMax = x.max();
    IntervalDomain yDom1 = new IntervalDomain(2);
    add(yDom1, xMin + zMin, xMax + zMax);
    add(yDom1, xMin - zMax, xMax - zMin);
    y.domain.in(store.level, y, yDom1);
    yMin = y.min();
    yMax = y.max();
    IntervalDomain zDom1 = new IntervalDomain(2);
    add(zDom1, yMin - xMax, yMax - xMin);
    add(zDom1, xMin - yMax, xMax - yMin);
    z.domain.in(store.level, z, zDom1);
  }

  @Override
  protected int getDefaultNestedConsistencyPruningEvent() {
    return IntDomain.ANY;
  }

  @Override
  protected int getDefaultNestedNotConsistencyPruningEvent() {
    // notSatisfied() looks at the bounds and at the holes of the domains
    return IntDomain.ANY;
  }

  @Override
  public boolean satisfied() {
    IntDomain xDom = x.dom();
    IntDomain yDom = y.dom();
    IntDomain zDom = z.dom();
    return xDom.singleton()
        && yDom.singleton()
        && zDom.singleton()
        && Math.abs((long) xDom.min() - yDom.min()) == zDom.min();
  }

  @Override
  public String toString() {

    return id() + " : Distance(" + x + ", " + y + ", " + z + " )";
  }

  @Override
  public boolean notSatisfied() {

    if (x.singleton() && y.singleton()) {
      return !contains(z, Math.abs((long) x.value() - y.value()));
    }
    // |x - y| lies between these bounds
    long distanceMin = Math.max(0, Math.max((long) x.min() - y.max(), (long) y.min() - x.max()));
    long distanceMax = Math.max((long) x.max() - y.min(), (long) y.max() - x.min());
    if (distanceMin > Integer.MAX_VALUE
        || !z.domain.isIntersecting(
            (int) distanceMin, (int) Math.min(distanceMax, Integer.MAX_VALUE))) {
      return true;
    }
    if (z.singleton()) {
      long d = z.value();
      if (x.singleton()) {
        return !contains(y, x.value() - d) && !contains(y, x.value() + d);
      }
      if (y.singleton()) {
        return !contains(x, y.value() - d) && !contains(x, y.value() + d);
      }
    }
    return false;
  }

  /** Whether v, which may be no int, is a value of x. */
  private static boolean contains(IntVar x, long v) {
    return v == (int) v && x.domain.contains((int) v);
  }

  /** Removes v, which may be no int, from x. */
  private static void inComplement(Store store, IntVar x, long v) {
    if (v == (int) v) {
      x.domain.inComplement(store.level, x, (int) v);
    }
  }

  @Override
  public void notConsistency(final Store store) {

    do {

      store.propagationHasOccurred = false;

      if (z.singleton() && z.value() < 0) {
        // |X - Y| != Z holds for all X and Y
        return;
      }

      if (x.singleton()) {

        if (z.singleton()) {

          // |X - Y| = Z
          // X - Y = Z => Y = X - Z
          // -X + Y = Z => Y = X + Z

          inComplement(store, y, (long) x.value() - z.value());
          inComplement(store, y, (long) x.value() + z.value());

        } else if (y.singleton()) {

          inComplement(store, z, Math.abs((long) x.value() - y.value()));
        }

      } else if (z.singleton() && y.singleton()) {

        // |X - Y| = Z
        // -X + Y = Z => X = Y - Z, Y = X + Z
        // X - Y = Z => X = Y + Z, Y = X - Z

        inComplement(store, x, (long) y.value() - z.value());
        inComplement(store, x, (long) y.value() + z.value());
      }

    } while (store.propagationHasOccurred);
  }
}
