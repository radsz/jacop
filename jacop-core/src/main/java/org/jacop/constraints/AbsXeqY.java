/*
 * AbsXeqY.java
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
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.Copyable;
import org.jacop.api.VarMap;
import org.jacop.core.InitOnce;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.core.IntervalEnumeration;
import org.jacop.core.SmallDenseDomain;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.lcg.AbsExplanation;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;
import org.jacop.lcg.PbEncodable;
import org.jacop.lcg.PbModel;

/**
 * Constraints |X| #= Y.
 *
 * <p>Domain and bounds consistency can be used; third parameter of constructor controls this.
 *
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
@Slf4j
public class AbsXeqY extends AbstractConstraintXandY
    implements Copyable<AbsXeqY>, Explainable, PbEncodable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  static final boolean DEBUG_ALL = false;

  /** One-time work of the first consistency call. */
  final InitOnce init = new InitOnce();

  boolean domainConsistent;

  /**
   * It constructs |X| = Y constraints.
   *
   * @param x variable X1
   * @param y variable Y
   */
  public AbsXeqY(IntVar x, IntVar y) {

    super(idNumber, x, y);

    this.queueIndex = 0;
  }

  /**
   * It constructs |X| = Y constraints.
   *
   * @param x variable X1
   * @param y variable Y
   * @param domConsistency controls which consistency method is used; true = domain, false = bound
   */
  public AbsXeqY(IntVar x, IntVar y, boolean domConsistency) {
    this(x, y);

    domainConsistent = domConsistency;

    if (domainConsistent) {
      this.queueIndex = 1;
    } else {
      this.queueIndex = 0;
    }
  }

  @Override
  public void consistency(final Store store) {

    if (init.begin(store)) {
      y.domain.inMin(store.level, y, 0);
    }
    // |Integer.MIN_VALUE| is no int, so no y; without it every value of x has an int negation
    if (x.min() == Integer.MIN_VALUE) {
      x.domain.inMin(store.level, x, Integer.MIN_VALUE + 1);
    }

    if (domainConsistent) {
      domainConsistency(store);
    } else {
      boundConsistency(store);
    }
  }

  void domainConsistency(final Store store) {

    do {

      store.propagationHasOccurred = false;

      if (DEBUG_ALL) {
        log.debug("X {} Y {}", x, y);
      }

      IntervalDomain xDom = computeXdomainInterval();

      IntervalDomain yDom1 = computeYdom1FromX(xDom);
      IntervalDomain yDom = computeYdomFromX(xDom, yDom1);

      if (DEBUG_ALL) {
        log.debug("new Ydom {}", yDom);
      }

      y.domain.in(store.level, y, yDom);

      IntervalDomain yDomAsInterval = computeYdomainInterval();
      IntervalDomain xDomFromY = computeXdomFromY(yDomAsInterval);

      if (DEBUG_ALL) {
        log.debug("new Xdom {}", xDomFromY);
      }

      if (keepsGap(store)) {
        xDomFromY.unionAdapt(1 - y.min(), y.min() - 1);
      }
      x.domain.in(store.level, x, xDomFromY);

    } while (store.propagationHasOccurred);
  }

  private IntervalDomain computeXdomainInterval() {
    if (x.domain.domainId() == IntDomain.INTERVAL_DOMAIN_ID) {
      return (IntervalDomain) x.domain;
    }
    if (x.domain.domainId() == IntDomain.SMALL_DENSE_DOMAIN_ID) {
      return ((SmallDenseDomain) x.domain).toIntervalDomain();
    }
    IntervalDomain xDom = new IntervalDomain();
    IntervalEnumeration enumer = x.domain.intervalEnumeration();
    while (enumer.hasMoreElements()) {
      Interval next = enumer.nextElement();
      xDom.unionAdapt(next);
    }
    return xDom;
  }

  private IntervalDomain computeYdom1FromX(IntervalDomain xdomain) {
    IntervalDomain yDom1 = new IntervalDomain(xdomain.size + 1);
    int i = 0;
    for (; i < xdomain.size; i++) {
      if (xdomain.rightElement(i) > 0) {
        break;
      }
    }
    int j = i == xdomain.size ? i - 1 : i;
    for (; j >= 0; j--) {
      if (xdomain.rightElement(j) <= 0) {
        yDom1.unionAdapt(-xdomain.rightElement(j), -xdomain.leftElement(j));
      }
    }
    if (i < xdomain.size && xdomain.leftElement(i) < 0 && xdomain.rightElement(i) > 0) {
      if (-xdomain.leftElement(i) > xdomain.rightElement(i)) {
        yDom1.unionAdapt(0, -xdomain.leftElement(i));
      } else {
        yDom1.unionAdapt(0, xdomain.rightElement(i));
      }
    }
    return yDom1;
  }

  private IntervalDomain computeYdomFromX(IntervalDomain xdomain, IntervalDomain ydomain1) {
    int i = 0;
    for (; i < xdomain.size; i++) {
      if (xdomain.rightElement(i) > 0) {
        break;
      }
    }
    IntervalDomain yDom = new IntervalDomain(xdomain.size + 1);
    for (; i < xdomain.size; i++) {
      yDom.unionAdapt(xdomain.leftElement(i), xdomain.rightElement(i));
    }
    yDom.addDom(ydomain1);
    return yDom;
  }

  private IntervalDomain computeYdomainInterval() {
    if (y.domain.domainId() == IntDomain.INTERVAL_DOMAIN_ID) {
      return (IntervalDomain) y.domain;
    }
    if (y.domain.domainId() == IntDomain.SMALL_DENSE_DOMAIN_ID) {
      return ((SmallDenseDomain) y.domain).toIntervalDomain();
    }
    IntervalDomain yDom = new IntervalDomain();
    IntervalEnumeration enumer = y.domain.intervalEnumeration();
    while (enumer.hasMoreElements()) {
      Interval next = enumer.nextElement();
      yDom.unionAdapt(next);
    }
    return yDom;
  }

  private IntervalDomain computeXdomFromY(IntervalDomain ydomain) {
    IntervalDomain xDom = new IntervalDomain(ydomain.size + 1);
    for (int i = ydomain.size - 1; i >= 0; i--) {
      xDom.unionAdapt(-ydomain.rightElement(i), -ydomain.leftElement(i));
    }
    xDom.addDom(ydomain);
    return xDom;
  }

  /**
   * Whether the gap {@code (-min y, min y)} stays in x while x has values on both sides of it.
   * Under lazy clause generation every removed inner value is an atom of its own, so the gap would
   * cost one atom per value, and the propagators that skip it cite each one; kept, it costs one
   * bound atom when a bound of x enters it, as in Chuffed.
   */
  private boolean keepsGap(Store store) {
    int yMin = y.min();
    return store.domainChangeRecorder != null && yMin > 1 && x.min() <= -yMin && x.max() >= yMin;
  }

  void boundConsistency(final Store store) {

    do {

      if (x.min() >= 0) {
        // possible domain consistecny for this case

        // bounds consistency
        x.domain.in(store.level, x, y.min(), y.max());

        store.propagationHasOccurred = false;

        y.domain.in(store.level, y, x.min(), x.max());
      } else if (x.max() < 0) {
        x.domain.in(store.level, x, -y.max(), -y.min());

        store.propagationHasOccurred = false;

        y.domain.in(store.level, y, -x.max(), -x.min());
      } else { // x.min() < 0 && x.max() >= 0
        int yMin = y.min();
        int yMax = y.max();

        // y gets only its upper bound here, so a change of x must start another iteration: x may
        // no longer contain negative values, and then y needs the bounds of the first case.
        store.propagationHasOccurred = false;

        // x in -yMax..-yMin \/ yMin..yMax, as the bounds and the gap, without building the domain
        x.domain.in(store.level, x, -yMax, yMax);
        if (yMin > 0 && store.domainChangeRecorder == null) {
          x.domain.inComplement(store.level, x, 1 - yMin, yMin - 1);
        } else if (yMin > 0) {
          // under lazy clause generation every value of the gap would be a != atom: only the
          // bounds of x leave it, as in bounds consistency
          if (x.min() > -yMin) {
            x.domain.inMin(store.level, x, yMin);
          } else if (x.max() < yMin) {
            x.domain.inMax(store.level, x, -yMin);
          }
        }

        y.domain.inMax(store.level, y, Math.max(-x.min(), x.max()));
      }

    } while (store.propagationHasOccurred);
  }

  @Override
  protected int getDefaultNestedConsistencyPruningEvent() {
    if (domainConsistent) {
      return IntDomain.ANY;
    } else {
      return IntDomain.BOUND;
    }
  }

  @Override
  protected int getDefaultNestedNotConsistencyPruningEvent() {
    // notSatisfied() intersects y with the image of each interval of x, so a hole can decide it
    return IntDomain.ANY;
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    if (domainConsistent) {
      return IntDomain.ANY;
    } else {
      return IntDomain.BOUND;
    }
  }

  @Override
  public void notConsistency(final Store store) {

    do {
      store.propagationHasOccurred = false;
      applyNotConsistencyWhenYsingleton(store);
      applyNotConsistencyWhenXsingleton(store);
    } while (store.propagationHasOccurred);
  }

  private void applyNotConsistencyWhenYsingleton(Store store) {
    // |x| != y holds for every x when y is negative
    if (!y.singleton() || y.value() < 0) {
      return;
    }
    x.domain.inComplement(store.level, x, y.value());
    x.domain.inComplement(store.level, x, -y.value());
  }

  private void applyNotConsistencyWhenXsingleton(Store store) {
    // |x| != y holds for every y when x is Integer.MIN_VALUE, whose negation is no int
    if (!x.singleton() || x.value() == Integer.MIN_VALUE) {
      return;
    }
    if (x.value() >= 0) {
      y.domain.inComplement(store.level, y, x.value());
    } else {
      y.domain.inComplement(store.level, y, -x.value());
    }
  }

  @Override
  public boolean notSatisfied() {
    IntDomain xDom = x.domain;
    IntDomain yDom = y.domain;
    int xSize = xDom.noIntervals();
    for (int i = 0; i < xSize; i++) {
      if (checkYintersectsAbsImage(xDom, yDom, i)) {
        return false;
      }
    }
    return true;
  }

  /**
   * Returns true if yDom intersects the image of the i-th x-interval under the absolute value map.
   */
  private boolean checkYintersectsAbsImage(IntDomain xdomain, IntDomain ydomain, int i) {
    int right = xdomain.rightElement(i);
    int left = xdomain.leftElement(i);
    // -left as an int: |Integer.MIN_VALUE| = 2^31 is above every value of y
    int negLeft = left == Integer.MIN_VALUE ? Integer.MAX_VALUE : -left;
    if (right <= 0) {
      return right != Integer.MIN_VALUE && ydomain.isIntersecting(-right, negLeft);
    }
    if (left >= 0) {
      return ydomain.isIntersecting(left, right);
    }
    return ydomain.isIntersecting(0, negLeft) || ydomain.isIntersecting(0, right);
  }

  @Override
  public boolean satisfied() {
    return grounded() && y.min() >= 0 && (x.min() == y.min() || -x.min() == y.min());
  }

  @Override
  public String toString() {

    return id() + " : absXeqY(" + x + ", " + y + " )";
  }

  @Override
  public AbsXeqY copy(VarMap map) {
    return new AbsXeqY(map.get(x), map.get(y), domainConsistent);
  }

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    return getClass() == AbsXeqY.class && AbsExplanation.explain(trail, entry, x, y, out);
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    return getClass() == AbsXeqY.class && AbsExplanation.explainFailure(trail, x, y, out);
  }

  @Override
  public boolean explainEntailment(
      AtomicTrail trail, int position, boolean entailed, EntryList out) {
    if (getClass() != AbsXeqY.class) {
      return false;
    }
    return entailed
        ? AbsExplanation.entailedBefore(trail, position, x, y, out)
        : AbsExplanation.disjointBefore(trail, position, x, y, out);
  }

  // every reason is checked value by value, so a reason that does not hold is refused
  @Override
  public boolean checksReasons() {
    return true;
  }

  /**
   * States y = |x| by order literals ({@code [y >= v]} is {@code [x >= v]} or not {@code [x >= -v +
   * 1]}) and value literals (y takes |u| when x takes u, and x takes w or -w when y takes w).
   */
  @Override
  public boolean encode(PbModel model) {
    if (getClass() != AbsXeqY.class) {
      return false;
    }
    IntDomain dx = model.domain(x);
    IntDomain dy = model.domain(y);
    model.clause(model.atLeast(y, 0));
    long hi = Math.max(dy.max(), Math.max((long) dx.max(), -(long) dx.min()));
    // hi is 2^31 for x = Integer.MIN_VALUE: [y >= 2^31] and [x >= 2^31] are false
    for (long v = 1; v <= hi; v++) {
      String t = v > Integer.MAX_VALUE ? "0" : model.atLeast(y, (int) v);
      String above = v > Integer.MAX_VALUE ? "0" : model.atLeast(x, (int) v);
      String notBelow = model.atLeast(x, (int) (-v + 1));
      model.clause(PbModel.not(above), t);
      model.clause(notBelow, t);
      model.clause(PbModel.not(t), above, PbModel.not(notBelow));
      if (constant(t) && constant(above) && constant(notBelow)) {
        // the literals stay these constants up to the next bound of x, -x or y: skip to it, so
        // that a domain near the ends of the int range is not walked from 1
        v = nextThreshold(v, dx, dy) - 1;
      }
    }
    for (ValueEnumeration e = dx.valueEnumeration(); e.hasMoreElements(); ) {
      int u = e.nextElement();
      model.clause(PbModel.not(model.equalTo(x, u)), model.equalTo(y, Math.abs(u)));
    }
    for (ValueEnumeration e = dy.valueEnumeration(); e.hasMoreElements(); ) {
      int w = e.nextElement();
      if (w >= 0) {
        model.clause(PbModel.not(model.equalTo(y, w)), model.equalTo(x, w), model.equalTo(x, -w));
      }
    }
    return true;
  }

  private static boolean constant(String literal) {
    return "0".equals(literal) || "1".equals(literal);
  }

  // the least v' > v at which [y >= v'], [x >= v'] or [x >= -v' + 1] stops being a constant
  private static long nextThreshold(long v, IntDomain dx, IntDomain dy) {
    long next = Long.MAX_VALUE;
    for (long t :
        new long[] {
          dy.min() + 1L, dy.max() + 1L, dx.min() + 1L, dx.max() + 1L, 1L - dx.max(), 1L - dx.min()
        }) {
      if (t > v) {
        next = Math.min(next, t);
      }
    }
    return next;
  }
}
