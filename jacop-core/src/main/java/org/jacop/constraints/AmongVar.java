/*
 * AmongVar.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2008 Polina Maakeva and Radoslaw Szymanek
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

import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.util.Arrays;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Stream;
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.Copyable;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.Stateful;
import org.jacop.api.UsesQueueVariable;
import org.jacop.api.VarMap;
import org.jacop.core.AffineView;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.core.MutableDomain;
import org.jacop.core.MutableDomainValue;
import org.jacop.core.MutableVar;
import org.jacop.core.Store;
import org.jacop.core.TimeStampInt;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;

/**
 * Among constraint in its general form. It establishes the following relation. The given number N
 * of X`s take values from the set specified by Y`s.
 *
 * <p>This constraint significantly extends the algorithms presented in the literature as it does
 * not use the decomposition into simpler constraints.
 *
 * <p>Therefore as a result, it provides stronger pruning methods without noticeable increase in the
 * execution time. The large part of the computation is reused across following executions of the
 * consistency function. The strength of propagation algorithm is incomporable to BC.
 *
 * @author Polina Makeeva and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class AmongVar extends Constraint
    implements UsesQueueVariable, Stateful, SatisfiedPresent, Copyable<AmongVar> {

  /** It turns out printing debugging information. */
  public static final boolean DEBUG_ALL = false;

  /** Number of Among constraints created. */
  static final AtomicInteger idNumber = new AtomicInteger(0);

  /**
   * List of variables x which values are checked against values of variables y. Each x is counted
   * only once as equal to one of the elements of list y.
   */
  private final IntVar[] listOfX;

  /** It specifies what values we are counting in the list of x's. */
  private final IntVar[] listOfY;

  // Derived variables
  /**
   * It specifies the number of x variables equal to at least one value present in the list of y.
   */
  private final IntVar n;

  private final LinkedHashSet<Integer> variableQueueY = new LinkedHashSet<>();
  // All variables attributes
  private Map<IntVar, Integer> xIndex;
  private Map<IntVar, Integer> yIndex;
  private MutableVar lbS;
  private MutableVar futureLbS;
  // Time stamps
  private TimeStampInt lb0Ts;
  private TimeStampInt ub0Ts;
  private TimeStampInt yGrounded;

  // Scratch space of consistency: lb[v] and ub[v] of the values of ub(S) \ lb(S) of this call,
  // recorded per segment of values that share them, as first value -> {last value, lb, ub}, so
  // that a wide domain takes as much room as its segments
  private final TreeMap<Integer, int[]> computed = new TreeMap<>();
  // per position of listOfX: how many values the x shares with ub(S) and has outside lb(S),
  // 0, 1 or 2 for two or more, and the value when there is exactly one
  private int[] ubShared;
  private int[] ubSharedValue;
  private int[] lbOutside;
  private int[] lbOutsideValue;

  private static final String DEBUG_LEVEL = "--LEVEL : {}";
  private static final String DEBUG_SEPARATOR = "------------";
  private static final String DEBUG_SEPARATOR_SHORT = "--------";
  private static final String AMONG_ATTACHED = "       among attached : ";

  /**
   * It constructs an AmongVar constraint.
   *
   * @param listOfX the list of variables whose equality to other set of variables we count
   * @param listOfY the list of variable to which equality is counted.
   * @param n how many variables from list x are equal to at least one variable from list y. The
   *     lists and n must not share variables, nor hold a variable and an affine view of it or two
   *     views of one variable: the pruning of one would change the other within a pass.
   * @throws IllegalArgumentException if the lists and n share a variable or the base of a view.
   */
  public AmongVar(IntVar[] listOfX, IntVar[] listOfY, IntVar n) {

    checkInputForNullness(
        new String[] {"listOfX", "listOfY", "n"}, listOfX, listOfY, new Object[] {n});
    checkInputForDuplication("listOfX", listOfX);
    checkInputForDuplication("listOfY", listOfY);
    checkInputForDuplication(
        "listOfX, listOfY and n",
        Stream.concat(Stream.concat(Arrays.stream(listOfX), Arrays.stream(listOfY)), Stream.of(n))
            .toArray());
    checkInputForDuplication(
        "listOfX, listOfY and n (a view stands for its base)",
        Stream.concat(Stream.concat(Arrays.stream(listOfX), Arrays.stream(listOfY)), Stream.of(n))
            .map(v -> v instanceof AffineView view ? view.base() : v)
            .toArray());

    this.queueIndex = 1;

    numberId = idNumber.incrementAndGet();

    this.listOfX = Arrays.copyOf(listOfX, listOfX.length);
    this.listOfY = Arrays.copyOf(listOfY, listOfY.length);
    this.n = n;

    setScope(
        Stream.concat(Stream.concat(Arrays.stream(listOfX), Arrays.stream(listOfY)), Stream.of(n)));
  }

  /**
   * It constructs an AmongVar constraint.
   *
   * @param listOfX the list of variables whose equality to other set of variables we count
   * @param listOfY the list of variable to which equality is counted.
   * @param n how many variables from list x are equal to at least one variable from list y.
   */
  public AmongVar(List<? extends IntVar> listOfX, List<? extends IntVar> listOfY, IntVar n) {
    this(listOfX.toArray(IntVar[]::new), listOfY.toArray(IntVar[]::new), n);
  }

  @Override
  public void removeLevel(int level) {
    this.variableQueueY.clear();
  }

  /**
   * Is called when all y are grounded and amongForSet is equivalent to simple version of Among.
   *
   * @param store constraint store in which context that consistency function is being executed.
   */
  public void consistencyForX(Store store) {

    IntDomain lbSdom = (IntDomain) ((MutableDomainValue) lbS.value()).domain;

    int lb0 = lb0Ts.value();
    int ub0 = ub0Ts.value();

    int[] borders = reorderXbyLbUb(lbSdom, lb0, ub0);
    lb0 = borders[0];
    ub0 = borders[1];

    if (lb0 != lb0Ts.value()) {
      lb0Ts.update(lb0);
    }
    if (ub0 != ub0Ts.value()) {
      ub0Ts.update(ub0);
    }

    if (DEBUG_ALL) {
      log.debug("-------------Consistency FOR X -------------");
      log.debug(DEBUG_LEVEL, store.level);
      log.debug("{}", this);
      log.debug("--lbS = {}", lb0);
      log.debug("--ubS = {}", ub0);
      log.debug(DEBUG_SEPARATOR);
    }

    int minN = Math.max(n.min(), lb0);
    int maxN = Math.min(n.max(), ub0);

    if (minN > maxN) {
      throw Store.failException;
    }

    n.domain.in(store.level, n, minN, maxN);

    if (DEBUG_ALL) {
      log.debug("-- K =  {}", lbSdom);
    }

    if (n.domain.singleton()) {
      applyNsingletonPruningForX(store, lbSdom, lb0, ub0);
    }
  }

  private int[] reorderXbyLbUb(IntDomain lbSdom, int lb0, int ub0) {
    for (int i = lb0; i < ub0; i++) {
      IntVar x = listOfX[i];
      boolean inLb = false;
      if (lbSdom.getSize() > 0 && lbSdom.contains(x.domain)) {
        swapXtoFront(i, lb0);
        lb0++;
        inLb = true;
        x.removeConstraint(this);
      }
      if (!inLb && !lbSdom.isIntersecting(x.domain)) {
        swapXtoBack(i, ub0 - 1);
        ub0--;
        i--;
        x.removeConstraint(this);
      }
    }
    return new int[] {lb0, ub0};
  }

  private boolean applyNsingletonPruningForX(Store store, IntDomain lbSdom, int lb0, int ub0) {
    // under lazy clause generation the pruning of AmongVar changes a large variable by its bounds
    // only (AtomicTrail): every value removed from its middle would be an atom
    if (lb0 == n.min() && ub0 == n.min()) {
      removeConstraint();
      return true;
    }
    if (lb0 == n.min()) {
      for (int i = lb0; i < ub0; i++) {
        IntVar x = listOfX[i];
        AtomicTrail.inComplement(store, x, lbSdom);
        if (DEBUG_ALL) {
          log.debug("-- {} in {}", x.id(), x.domain);
        }
      }
    }
    if (ub0 == n.min()) {
      for (int i = lb0; i < ub0; i++) {
        IntVar x = listOfX[i];
        AtomicTrail.in(store, x, lbSdom);
        if (DEBUG_ALL) {
          log.debug("-- {} in {}", x.id(), x.domain);
        }
      }
    }
    return false;
  }

  /**
   * The number of x in lbsDom is equal to the number of X intersecting ubSdom.
   *
   * <p>1) If there are not enough of y to cover future domain then fail 2)
   *
   * @param store a constraint store in which context all prunings are executed.
   */
  public void consistencyWhenLb0EqUb0(Store store) {

    IntDomain futureDom = (IntDomain) ((MutableDomainValue) futureLbS.value()).domain;
    IntVar y;
    int i;
    // number of grounded Y
    int yGround = yGrounded.value();
    // number of Y that can potentially cover some X
    int potentialCover = 0;
    for (i = yGround; i < listOfY.length; i++) {
      y = listOfY[i];
      if (y.domain.isIntersecting(futureDom)) {
        potentialCover++;
      }
    }

    if (DEBUG_ALL) {
      log.debug("-------------Consistency when LB0 == UB0 -------------");
      log.debug(DEBUG_LEVEL, store.level);
      IntDomain lbSdom = (IntDomain) ((MutableDomainValue) lbS.value()).domain;
      log.debug("--lbSdom  = {}", lbSdom);
      log.debug("--futureDom  = {}", futureDom);
      log.debug("covered min {}", yGround);
      log.debug("left y that may play role{}", potentialCover);
      log.debug(DEBUG_SEPARATOR);
    }

    if (potentialCover < futureDom.getSize()) {
      if (DEBUG_ALL) {
        log.debug("Fail beacuase there are not enough of y to cover x");
      }
      throw Store.failException;
    }

    if (potentialCover == futureDom.getSize()) {
      if (DEBUG_ALL) {
        log.debug("if the number of y is just enough to cover future domain");
        log.debug("than we can decrease their domain to future dom");
        log.debug("and detauch those who are not intersecting the future dom");
      }

      pruneOrDetachYtoFutureDom(store, futureDom, yGround);
    }
  }

  private void pruneOrDetachYtoFutureDom(Store store, IntDomain futureDom, int ygroundedCount) {

    for (int i = ygroundedCount; i < listOfY.length; i++) {
      IntVar y = listOfY[i];
      if (y.domain.isIntersecting(futureDom)) {
        AtomicTrail.in(store, y, futureDom);
      } else {
        y.removeConstraint(this);
      }
    }
  }

  /**
   * It is a function which makes Y consistent if all X's are grounded.
   *
   * @param store a constraint store in which context all prunings are executed.
   */
  public void consistencyForY(Store store) {

    IntDomain k = buildKfromGroundedX();
    if (k == null) {
      return;
    }

    IntDomain lbSdom = (IntDomain) ((MutableDomainValue) lbS.value()).domain;
    IntDomain futureDomain = (IntDomain) ((MutableDomainValue) futureLbS.value()).domain;
    IntDomain u = computeU(lbSdom, futureDomain);

    if (DEBUG_ALL) {
      log.debug("-------------Consistency FOR Y -------------");
      log.debug(DEBUG_LEVEL, store.level);
      log.debug("{}", this);
      log.debug("--x formed K = {}", k);
      log.debug("--y formed U = {}", u);
      log.debug(DEBUG_SEPARATOR);
    }

    int yGr = this.yGrounded.value();
    int ub0 = this.ub0Ts.value();

    int countCoverMin = countXcoveredByU(ub0, u);
    int[] yCounts = countYcoverStats(yGr, k, u);

    int noRoleY = yCounts[0];
    int alreadyCover = yCounts[1];
    int potentialCover = yCounts[2];
    int disjointCover = yCounts[3];

    if (DEBUG_ALL) {
      log.debug("--number of x already covered=       {}", countCoverMin);
      log.debug("--number of y that already cover x = {}", alreadyCover);
      log.debug("--number of no role y=               {}", noRoleY);
      log.debug("--number of potential cover y=       {}", potentialCover);
      log.debug("--min nb of y for disjoint cover=    {}", disjointCover);
      log.debug("%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%");
    }

    if (countCoverMin > n.max()) {
      if (DEBUG_ALL) {
        log.debug("........Fail because the number of covered X is bigger than N........");
      }
      throw Store.failException;
    }

    if (noRoleY == (listOfY.length - alreadyCover)) {
      if (DEBUG_ALL) {
        log.debug("........N must be equal to {}", countCoverMin);
      }
      n.domain.inValue(store.level, n, countCoverMin);
    }

    k = k.subtract(u);

    if ((countCoverMin == n.min()) && n.singleton()) {
      if (DEBUG_ALL) {
        log.debug("--K \\ U = {}", k);
      }
      pruneYsubtractK(store, yGr, k);
      return;
    }

    int mayLeftToCover = listOfX.length - ub0;
    for (int i = 0; i < ub0; i++) {
      if (k.contains(listOfX[i].min())) {
        mayLeftToCover++;
      }
    }

    if (k.getSize() == mayLeftToCover) {
      n.domain.in(store.level, n, countCoverMin + disjointCover, countCoverMin + potentialCover);
    }

    if (n.singleton()) {
      pruneYwhenNsingleton(store, yGr, k, countCoverMin, potentialCover, mayLeftToCover);
    }
  }

  // checked directly instead of counted in queueVariable, since the store calls queueVariable again
  // for every variable when it redoes a first consistency whose level was removed
  private boolean allXGrounded() {
    for (IntVar x : listOfX) {
      if (!x.singleton()) {
        return false;
      }
    }
    return true;
  }

  private IntDomain buildKfromGroundedX() {
    IntDomain k = new IntervalDomain();
    for (IntVar x : listOfX) {
      if (x.singleton()) {
        k = k.union(x.min());
      } else {
        if (ASSERTS_ENABLED) {
          throw new IllegalStateException(
              String.valueOf("consistencyForY is called without all X being grounded"));
        }
        return null;
      }
    }
    return k;
  }

  private IntDomain computeU(IntDomain lbSdom, IntDomain futureDomain) {
    if (lbSdom.getSize() > 0) {
      if (futureDomain.getSize() > 0) {
        return lbSdom.subtract(futureDomain);
      }
      return lbSdom.copy();
    }
    return new IntervalDomain();
  }

  private int countXcoveredByU(int ub0, IntDomain u) {
    int countCoverMin = 0;
    for (int i = 0; i < ub0; i++) {
      if (u.contains(listOfX[i].value())) {
        countCoverMin++;
      }
    }
    return countCoverMin;
  }

  private int[] countYcoverStats(int ygroundedCount, IntDomain k, IntDomain u) {
    int noRoleY = 0;
    int alreadyCover = 0;
    for (int i = 0; i < ygroundedCount; i++) {
      IntVar y = listOfY[i];
      if (k.contains(y.domain)) {
        alreadyCover++;
      } else {
        noRoleY++;
      }
    }
    IntDomain disjoint = new IntervalDomain();
    int potentialCover = 0;
    int disjointCover = 0;
    for (int i = ygroundedCount; i < listOfY.length; i++) {
      IntVar y = listOfY[i];
      if (y.singleton()) {
        if (k.contains(y.domain)) {
          alreadyCover++;
        } else {
          noRoleY++;
        }
      } else {
        IntDomain intersectK = y.domain.intersect(k).subtract(u);
        if (intersectK.getSize() == 0) {
          noRoleY++;
        } else if (intersectK.getSize() == y.domain.getSize()) {
          potentialCover++;
          if (!disjoint.isIntersecting(y.domain)) {
            disjointCover++;
            disjoint = disjoint.union(y.domain);
          }
        } else {
          potentialCover++;
        }
      }
    }
    return new int[] {noRoleY, alreadyCover, potentialCover, disjointCover};
  }

  private void pruneYsubtractK(Store store, int ygroundedCount, IntDomain k) {
    for (int i = ygroundedCount; i < listOfY.length; i++) {
      IntVar y = listOfY[i];
      if (y.domain.isIntersecting(k)) {
        AtomicTrail.inComplement(store, y, k);
      }
    }
  }

  private void pruneYwhenNsingleton(
      Store store,
      int ygroundedCount,
      IntDomain k,
      int countCoverMin,
      int potentialCover,
      int mayLeftToCover) {
    if (potentialCover <= k.getSize()
        && mayLeftToCover == (n.min() - countCoverMin)
        && k.getSize() == mayLeftToCover) {
      for (int i = ygroundedCount; i < listOfY.length; i++) {
        IntVar y = listOfY[i];
        if (y.domain.isIntersecting(k)) {
          AtomicTrail.in(store, y, k);
        }
      }
    }
    if (potentialCover == n.min() - countCoverMin && k.getSize() == mayLeftToCover) {
      for (int i = ygroundedCount; i < listOfY.length; i++) {
        IntVar y = listOfY[i];
        if (y.domain.isIntersecting(k)) {
          AtomicTrail.in(store, y, k);
        }
      }
    }
  }

  /**
   * For each value in mustBeCoveredNow, counts how many Y can cover it; fails if 0, grounds Y if 1.
   * Updates lastIndexRef[0] when a Y is moved to front. Returns updated mustBeCoveredNow domain.
   */
  private IntervalDomain handleMustBeCoveredNow(
      Store store, IntervalDomain mustBeCoveredNow, int[] lastIndexRef) {
    if (mustBeCoveredNow.getSize() == 0) {
      return mustBeCoveredNow;
    }
    if (DEBUG_ALL) {
      log.debug("It appears that we must cover such values : {}", mustBeCoveredNow);
    }
    int lastIndex = lastIndexRef[0];
    for (int h = 0; h < mustBeCoveredNow.size; h++) {
      Interval inv = mustBeCoveredNow.getInterval(h);
      // a long counter: v++ past Integer.MAX_VALUE would wrap and never end
      for (long value = inv.min(); value <= inv.max(); value++) {
        int v = (int) value;
        int cardinalityV = 0;
        int last = -1;
        for (int i = yGrounded.value(); i < listOfY.length; i++) {
          IntVar y = listOfY[i];
          if (y.singleton() && y.min() == v) {
            mustBeCoveredNow = mustBeCoveredNow.subtract(v, v);
            cardinalityV = -1;
            break;
          }
          if (y.domain.contains(v)) {
            cardinalityV++;
            last = i;
          }
        }
        if (cardinalityV == 0) {
          if (DEBUG_ALL) {
            log.debug("Cardinality of {} is 0 => FAIL ", v);
          }
          throw Store.failException;
        }
        if (cardinalityV == 1) {
          IntVar yLast = listOfY[last];
          if (DEBUG_ALL) {
            log.debug("Cardinality of {} is 1 => Groud {}", v, yLast.id);
          }
          swapYtoFront(last, lastIndex);
          lastIndex++;
          yLast.domain.inValue(store.level, yLast, v);
          mustBeCoveredNow = mustBeCoveredNow.subtract(v, v);
        }
      }
    }
    lastIndexRef[0] = lastIndex;
    return mustBeCoveredNow;
  }

  @Override
  public void consistency(Store store) {
    // a pass prunes n after it has looked at X and Y, and the constraint is not woken again by its
    // own pruning, so a pass that pruned anything is repeated until nothing changes
    do {
      store.propagationHasOccurred = false;
      consistencyPass(store);
    } while (store.propagationHasOccurred);
  }

  private void consistencyPass(Store store) {

    // pureUbs ubs usually equals to ubs \ lbs and is used upon calculating
    // the lbV and ubV hashtables
    IntervalDomain pureUbs = new IntervalDomain();

    // Take the lbs domain computed on the previous level
    // it contain the Y values that will be or must be present in S domain
    IntDomain lbSdom = (IntDomain) ((MutableDomainValue) this.lbS.value()).domain;

    // Ubs domain must be recalculated on the each level because the
    // shrinking of the Y domain will cause ubs's decrease
    IntDomain ubSdom;
    if (lbSdom.getSize() > 0) {
      ubSdom = lbSdom.copy();
    } else {
      ubSdom = new IntervalDomain();
    }

    // Future domain contains the Y values that are not must be present in S
    // meaning that one (or more) Y must be grounded to such values
    IntDomain futureDom = (IntDomain) ((MutableDomainValue) this.futureLbS.value()).domain;

    // mustBeCoveredNow consists of the Y values that must be present in lbs
    // but they were pruned out from some Y domain, and thus need a check-up
    IntervalDomain mustBeCoveredNow = new IntervalDomain();

    // we will count the number of new grounded Y in order to move such Y
    // in the beginning of the array and move the pointer. It helps to avoid
    // some recalculations and give potential to fail if the number of ungrounded Y
    // is not enough to cover the future domain
    IntVar y;
    int lastIndex = yGrounded.value();
    IntervalDomain lbVubV = new IntervalDomain();

    boolean skipInitialLb0Ub0Calculation = false;

    boolean firstTimeWhileLoop = true;

    while (!variableQueueY.isEmpty() || firstTimeWhileLoop) {

      // ----------------------------------------------------------
      if (DEBUG_ALL) {
        log.debug("LEVEL : {}", store.level);
        log.debug("{}", this);
      }
      // ----------------------------------------------------------

      pureUbs.clear();
      // Construction of lbSdom
      while (!variableQueueY.isEmpty()) {
        for (IntVar queued : takeQueuedY()) {
          y = queued;
          int yi = yIndex.get(y);
          if (y.singleton()) {
            if (DEBUG_ALL) {
              log.debug("New y {} was grouded to {}", y.id, y.value());
            }
            // Increase the lbSdom with grounded y
            lbSdom = lbSdom.union(y.domain);
            if (futureDom.getSize() > 0) {
              futureDom = futureDom.subtract(y.value(), y.value());
            }
            if (y.domain.getPreviousDomain() != null) {
              mustBeCoveredNow =
                  (IntervalDomain) mustBeCoveredNow.union(y.domain.getPreviousDomain());
              if (!firstTimeWhileLoop) {
                pureUbs = (IntervalDomain) pureUbs.union(y.domain.getPreviousDomain());
              }
            }
            if (yi >= lastIndex) {
              if (yi != lastIndex) {
                IntVar tmp = listOfY[lastIndex];
                listOfY[lastIndex] = y;
                listOfY[yi] = tmp;
                yIndex.put(y, lastIndex);
                yIndex.put(tmp, yi);
              }
              lastIndex++;
            }
          } else {
            if (!firstTimeWhileLoop && y.domain.getPreviousDomain() != null) {
              pureUbs = (IntervalDomain) pureUbs.union(y.domain.getPreviousDomain());
            }
            if (y.domain.getPreviousDomain() != null) {
              mustBeCoveredNow =
                  (IntervalDomain) mustBeCoveredNow.union(y.domain.getPreviousDomain());
            }
          }
        }
        yGrounded.update(lastIndex);

        if (futureDom.getSize() > 0) {
          mustBeCoveredNow = (IntervalDomain) mustBeCoveredNow.intersect(futureDom);
        } else {
          mustBeCoveredNow = (IntervalDomain) futureDom;
        }

        int[] lastIndexRef = new int[] {lastIndex};
        mustBeCoveredNow = handleMustBeCoveredNow(store, mustBeCoveredNow, lastIndexRef);
        lastIndex = lastIndexRef[0];
      }
      lbS.update(new MutableDomainValue(lbSdom));
      mustBeCoveredNow = new IntervalDomain();
      futureLbS.update(new MutableDomainValue(futureDom));

      if (DEBUG_ALL) {
        log.debug("Future domain is {}", futureDom);
      }

      if (this.listOfY.length - this.yGrounded.value() < futureDom.getSize()) {
        if (DEBUG_ALL) {
          log.debug(
              "Fail because the number of not grounded y is not enough to cover future lbS domain");
        }
        throw Store.failException;
      }
      if (this.yGrounded.value() == this.listOfY.length) {
        if (DEBUG_ALL) {
          log.debug(
              "All Y were grounded, thus we can pass to simple ve rsion of Among contrians where GAC can be reached");
        }
        consistencyForX(store);
        return;
      }

      for (IntVar v : this.listOfY) {
        ubSdom = ubSdom.union(v.domain);
      }

      // ----------------------------------------------------------
      if (DEBUG_ALL) {
        log.debug("lbS = {}", lbSdom);
        log.debug("ubS = {}", ubSdom);
        log.debug(DEBUG_SEPARATOR_SHORT);
      }
      // ----------------------------------------------------------

      // Next part of consistency count occupy the X variables: count the lb0, glb0, ub0, lub0
      int lb0 = lb0Ts.value();
      int ub0 = ub0Ts.value();

      int glb0 = lb0;

      // [x1, x2, x3, ... x_lb0] ..... [ x_ub0 .... x_n]

      // lbSDOm and ubSdom are ready
      IntVar x;
      if (!skipInitialLb0Ub0Calculation) {
        for (int i = lb0; i < ub0; i++) {
          x = listOfX[i];
          // a) count the grounded x

          // b) watch the relation with lbS
          if (lbSdom.getSize() > 0) {
            if (lbSdom.contains(x.domain)) {
              swapXtoFront(i, lb0);
              lb0++;
              glb0++;
              x.removeConstraint(this);
            } else if (lbSdom.isIntersecting(x.domain)) {
              glb0++;
            }
          }

          if (!ubSdom.isIntersecting(x.domain)) {
            swapXtoBack(i, ub0 - 1);
            ub0--;
            i--;
            x.removeConstraint(this);
          }
        }

        if (lb0 != lb0Ts.value()) {
          lb0Ts.update(lb0);
        }
        if (ub0 != ub0Ts.value()) {
          ub0Ts.update(ub0);
        }
      }

      if (this.satisfied()) {
        return;
      }

      if (DEBUG_ALL) {
        log.debug(DEBUG_SEPARATOR_SHORT);
        log.debug("- lb0  = {}", lb0);
        log.debug("- glb0 = {}", glb0);
        log.debug("- ub0  = {}", ub0);
        log.debug(
            " domain of N {} is in [ {}, {} ]",
            n.domain,
            Math.max(n.min(), lb0),
            Math.min(n.max(), ub0));
        log.debug(DEBUG_SEPARATOR_SHORT);
      }

      int minN = Math.max(n.min(), lb0);
      int maxN = Math.min(n.max(), ub0);

      if (minN > maxN) {
        throw Store.failException;
      }

      n.domain.in(store.level, n, minN, maxN);

      /*----------------------------------------------------------
          Now we will enter the pruning N part
       For each value of UBS we will calculate :
       lbV - lower border on N if v was included into S
       weight - max number of X which can take value from S if v was included into S
       ubV - upper border on N if v as excluded from S
       _____________________________________________________
       lbV - lb0 gives min number of X which can take value from S if v was included into S

       N must be in the Union[ (lbV - lb0 ), weight] and their combinations


      */
      int lbTmp;
      int ubTmp;
      int weight;

      if (firstTimeWhileLoop) {
        lbVubV = new IntervalDomain(lb0, glb0);
        lbVubV = (IntervalDomain) lbVubV.union(ub0);
      }

      if (firstTimeWhileLoop) {
        pureUbs = (IntervalDomain) ubSdom.subtract(lbSdom);
        // later rounds of this call only look at values of this first set
        computed.clear();
      } else {
        pureUbs = (IntervalDomain) pureUbs.intersect(ubSdom.subtract(lbSdom));
      }

      countSharedAndOutside(pureUbs, ubSdom, lbSdom, lb0, ub0);
      // lb[v], ub[v] and the weight of v are the same for every value of a segment between these
      // cuts, so a wide domain is counted per segment, not per value
      int[] cuts = segmentCuts(lb0, ub0, firstTimeWhileLoop);

      Interval inv;

      for (int h = 0; h < pureUbs.size; h++) {
        inv = pureUbs.getInterval(h);
        // for each interval of UBS
        if (inv != null) {
          // For each segment of the interval
          int v = inv.min();
          while (true) {
            int segmentEnd = segmentEnd(cuts, v, inv.max());
            lbTmp = lb0;
            weight = 0;
            ubTmp = 0;

            for (int i = 0; i < lb0; i++) {
              if (intersectsUbWithout(i, v)) {
                ubTmp++;
              }
            }

            for (int i = lb0; i < ub0; i++) {
              x = listOfX[i];
              // a) count the weight
              if (firstTimeWhileLoop && x.domain.contains(v)) {
                weight++;
              }
              // b) x is within lb(S) U {v}
              if (withinLbWith(i, v)) {
                lbTmp++;
              }
              // c) x intersects ub(S) \ {v}
              if (intersectsUbWithout(i, v)) {
                ubTmp++;
              }
            }
            if (DEBUG_ALL) {
              log.debug("--- lb[{}..{}] = {}", v, segmentEnd, lbTmp);
              log.debug("--- ub[{}..{}] = {}", v, segmentEnd, ubTmp);
            }
            record(v, segmentEnd, lbTmp, ubTmp);

            if (DEBUG_ALL && firstTimeWhileLoop) {
              log.debug("--- weight[{}..{}] = {}", v, segmentEnd, weight);
            }

            // each value of the segment adds the same shifted copies; past ub0 - lb0 + 1 values
            // they add nothing more within [lb0, ub0]
            long times = Math.min((long) segmentEnd - v + 1, (long) ub0 - lb0 + 1);
            for (long t = 0;
                t < times && firstTimeWhileLoop && weight != 0 && !lbVubV.contains(n.domain);
                t++) {
              int max;
              int min;
              int lbShift = lbTmp - lb0;

              if (lbVubV.getSize() > 0) {
                IntervalDomain snapshot = lbVubV;
                for (int k = 0; k < snapshot.size; k++) {
                  Interval a = snapshot.getInterval(k);
                  max = Math.min(weight + a.max(), ub0);
                  min = Math.max(lbShift + a.min(), lb0);

                  if (min <= max) {
                    lbVubV = (IntervalDomain) lbVubV.union(min, max);
                    if (DEBUG_ALL) {
                      log.debug(" >>>> {} + [{}, {}] = [{}, {} ]", a, lbShift, weight, min, max);
                    }
                  } else if (DEBUG_ALL) {
                    log.debug(" >>>> {} + [{}, {}] = NOTHING", a, lbShift, weight);
                  }
                }
              }
            }
            if (segmentEnd == inv.max()) {
              break;
            }
            v = segmentEnd + 1;
          }
        }
      }

      if (DEBUG_ALL) {
        log.debug(" Made up n domain = {}", lbVubV);
      }

      if (firstTimeWhileLoop) {
        n.domain.in(store.level, n, lbVubV.intersect(n.domain));
      } else {
        n.domain.in(store.level, n, Math.max(lb0, n.min()), Math.min(ub0, n.max()));
      }

      boolean recalculateLb0 = false;
      boolean recalculateUb0 = false;

      pureUbs = (IntervalDomain) ubSdom.subtract(lbSdom);

      for (int h = 0; h < pureUbs.size; h++) {
        inv = pureUbs.getInterval(h);
        if (inv != null) {

          int a = inv.min();
          while (true) {
            int[] segment = computedSegment(a);
            int b = Math.min(inv.max(), segment[0]);
            int lbOfSegment = segment[1];
            int ubOfSegment = segment[2];
            if ((long) b - a + 1 > listOfY.length) {
              // a segment of more values than there are y: all of them in S fails, and out of S
              // they leave every y at once
              if (ubOfSegment < n.min()) {
                throw Store.failException;
              }
              if (lbOfSegment > n.max()) {
                ubSdom = ubSdom.subtract(a, b);
                recalculateUb0 = true;

                for (int i = yGrounded.value(); i < listOfY.length; i++) {
                  y = listOfY[i];

                  if (y.singleton()) {
                    if (y.value() >= a && y.value() <= b) {
                      throw Store.failException;
                    }
                  } else {
                    AtomicTrail.inComplement(store, y, new IntervalDomain(a, b));
                    if (y.singleton()) {
                      if (futureDom.getSize() > 0) {
                        futureDom = futureDom.subtract(y.value(), y.value());
                      }
                      lbSdom = lbSdom.union(y.value());
                      recalculateLb0 = true;

                      if (i != lastIndex) {
                        variableQueueY.remove(i);
                        IntVar tmp = listOfY[lastIndex];
                        listOfY[lastIndex] = y;
                        listOfY[i] = tmp;
                        yIndex.put(y, lastIndex);
                        variableQueueY.add(lastIndex);
                        yIndex.put(tmp, i);
                      }
                      lastIndex++;
                    }
                  }
                }
              }
            } else {
              for (long value = a; value <= b; value++) {
                int v = (int) value;
                if (DEBUG_ALL) {
                  log.debug(">>>>>>>>>>>>>>>>>>>{}", v);
                }
                if (ubOfSegment < n.min()) {
                  if (DEBUG_ALL) {
                    log.debug("{} must be be present in S", v);
                  }
                  lbSdom = lbSdom.union(v);
                  recalculateLb0 = true;

                  int cardinalityV = 0;
                  int last = -1;
                  IntVar yLast;
                  for (int i = this.yGrounded.value(); i < this.listOfY.length; i++) {
                    y = this.listOfY[i];

                    if (y.domain.contains(v)) {
                      cardinalityV++;
                      last = i;
                    }
                  }

                  if (cardinalityV == 1) {
                    yLast = this.listOfY[last];
                    if (!yLast.singleton()) {
                      yLast = this.listOfY[last];

                      if (DEBUG_ALL) {
                        log.debug("Only {} can cover {} so I ground it", yLast.id, v);
                      }

                      mustBeCoveredNow =
                          (IntervalDomain) mustBeCoveredNow.union(yLast.domain.subtract(v, v));

                      swapYtoFront(last, lastIndex);
                      lastIndex++;

                      yLast.domain.in(store.level, yLast, v, v);
                    }
                  } else {
                    if (cardinalityV == 0) {
                      throw Store.failException;
                    }
                    futureDom = futureDom.union(v);
                  }
                }

                if (lbOfSegment > n.max()) {
                  ubSdom = ubSdom.subtract(v, v);
                  recalculateUb0 = true;

                  if (DEBUG_ALL) {
                    log.debug("{} must be pruned out of all y", v);
                  }

                  for (int i = yGrounded.value(); i < listOfY.length; i++) {
                    y = listOfY[i];

                    if (y.singleton()) {
                      if (y.value() == v) {
                        throw Store.failException;
                      }
                    } else {
                      y.domain.inComplement(store.level, y, v);
                      if (y.singleton()) {
                        if (futureDom.getSize() > 0) {
                          futureDom = futureDom.subtract(y.value(), y.value());
                        }
                        lbSdom = lbSdom.union(y.value());
                        recalculateLb0 = true;

                        if (i != lastIndex) {
                          variableQueueY.remove(i);
                          IntVar tmp = listOfY[lastIndex];
                          listOfY[lastIndex] = y;
                          listOfY[i] = tmp;
                          yIndex.put(y, lastIndex);
                          variableQueueY.add(lastIndex);
                          yIndex.put(tmp, i);
                        }
                        lastIndex++;
                      }
                    }
                  }
                }
              }
            }
            if (b == inv.max()) {
              break;
            }
            a = b + 1;
          }
        }
      }

      if (DEBUG_ALL) {
        log.debug("Future domain is {}", futureDom);
      }
      this.futureLbS.update(new MutableDomainValue(futureDom));

      skipInitialLb0Ub0Calculation = false;
      if (recalculateLb0 || recalculateUb0) {
        skipInitialLb0Ub0Calculation = true;
        boolean inLb;
        for (int i = lb0; i < ub0; i++) {
          x = listOfX[i];
          inLb = false;

          // watch the relation with lbS
          if (lbSdom.getSize() > 0 && lbSdom.contains(x.domain)) {
            swapXtoFront(i, lb0);
            lb0++;
            inLb = true;
            x.removeConstraint(this);
          }

          if (!inLb && recalculateUb0 && !ubSdom.isIntersecting(x.domain)) {
            swapXtoBack(i, ub0 - 1);
            ub0--;
            i--;
            x.removeConstraint(this);
          }
        }

        if (lb0 != lb0Ts.value()) {
          lb0Ts.update(lb0);
        }
        if (ub0 != ub0Ts.value()) {
          ub0Ts.update(ub0);
        }
      }

      lbS.update(new MutableDomainValue(lbSdom));

      if (DEBUG_ALL) {
        log.debug("lb(S) := lb(S) U {{v | ub[v] < min(N) }} = {}", lbSdom);
        log.debug("ub(S) := ub(S) \\ {{v | lb[v] > max(N) }} = {}", ubSdom);
        log.debug("(min(N) = max(N)) = {}", n.singleton());
        log.debug("- lb0  = {}", lb0);
        log.debug("- ub0  = {}", ub0);
        log.debug(
            " domain of N {} is in [ {}, {} ]",
            n.domain,
            Math.max(n.min(), lb0),
            Math.min(n.max(), ub0));
      }

      narrowN(store, lb0, ub0);

      if (lbSdom.getSize() > ubSdom.getSize() || lbSdom.getSize() > listOfY.length) {
        if (DEBUG_ALL) {
          log.debug(
              "........Fail because lbSdom.getSize() > ubSdom.getSize()  || lbSdom.getSize() > this.yVarList.length........");
        }
        throw Store.failException;
      }

      if (n.singleton()) {
        if (lbSdom.getSize() > 0 && n.value() == lb0) {
          for (int i = lb0; i < ub0; i++) {
            x = listOfX[i];
            AtomicTrail.inComplement(store, x, lbSdom);
          }
        }
        if (n.value() == ub0) {
          for (int i = lb0; i < ub0; i++) {
            x = listOfX[i];
            AtomicTrail.in(store, x, ubSdom);
          }
        }
      }

      if (allXGrounded()) {
        consistencyForY(store);
      } else if (lb0 == ub0) {
        consistencyWhenLb0EqUb0(store);
      }

      if (satisfied()) {
        removeConstraint();
        return;
      }

      if (DEBUG_ALL) {
        log.debug("{}", this);
      }

      firstTimeWhileLoop = false;
    }
  }

  /** Counts, for each x of this round, its values shared with ub(S) and outside lb(S). */
  private void countSharedAndOutside(
      IntDomain pureUbs, IntDomain ubSdom, IntDomain lbSdom, int lb0, int ub0) {
    if (pureUbs.isEmpty()) {
      return;
    }
    for (int i = 0; i < ub0; i++) {
      ubShared[i] = countShared(listOfX[i].domain, ubSdom, ubSharedValue, i);
    }
    for (int i = lb0; i < ub0; i++) {
      lbOutside[i] = countOutside(listOfX[i].domain, lbSdom, lbOutsideValue, i);
    }
  }

  /** Whether listOfX[i] intersects ub(S) \ {v}, from the counts of this round. */
  private boolean intersectsUbWithout(int i, int v) {
    return ubShared[i] == 2 || (ubShared[i] == 1 && ubSharedValue[i] != v);
  }

  /** Whether listOfX[i] is within lb(S) U {v}, from the counts of this round. */
  private boolean withinLbWith(int i, int v) {
    return lbOutside[i] == 0 || (lbOutside[i] == 1 && lbOutsideValue[i] == v);
  }

  /** Records lb[v] and ub[v] of the values from..to, replacing what was recorded for them. */
  private void record(int from, int to, int lb, int ub) {
    Map.Entry<Integer, int[]> e;
    while ((e = computed.floorEntry(to)) != null && e.getValue()[0] >= from) {
      int low = e.getKey();
      int[] old = e.getValue();
      computed.remove(low);
      if (low < from) {
        computed.put(low, new int[] {from - 1, old[1], old[2]});
      }
      if (old[0] > to) {
        computed.put(to + 1, new int[] {old[0], old[1], old[2]});
      }
    }
    computed.put(from, new int[] {to, lb, ub});
  }

  /** The recorded segment {last value, lb, ub} that holds v. */
  private int[] computedSegment(int v) {
    Map.Entry<Integer, int[]> e = computed.floorEntry(v);
    if (e == null || e.getValue()[0] < v) {
      throw new IllegalStateException("lb[" + v + "] and ub[" + v + "] were not computed");
    }
    return e.getValue();
  }

  /**
   * The sorted first values of the segments over which lb[v], ub[v] and, in the first round, the
   * weight of v do not change: each single value that some x shares alone with ub(S) or has alone
   * outside lb(S), and the bounds of the intervals of the x counted for the weight.
   */
  private int[] segmentCuts(int lb0, int ub0, boolean withWeight) {
    int count = 0;
    int[] cuts = new int[4 * ub0 + 4];
    for (int i = 0; i < ub0; i++) {
      if (ubShared[i] == 1) {
        cuts = addCut(cuts, count, ubSharedValue[i]);
        count += 2;
      }
      if (i >= lb0 && lbOutside[i] == 1) {
        cuts = addCut(cuts, count, lbOutsideValue[i]);
        count += 2;
      }
      if (withWeight && i >= lb0) {
        IntDomain d = listOfX[i].domain;
        for (int k = 0; k < d.noIntervals(); k++) {
          cuts = addCut(cuts, count, d.leftElement(k));
          cuts[count + 1] = cutAfter(d.rightElement(k));
          count += 2;
        }
      }
    }
    cuts = Arrays.copyOf(cuts, count);
    Arrays.sort(cuts);
    return cuts;
  }

  /** Adds the cuts v and v + 1 at position count, growing the array when needed. */
  private static int[] addCut(int[] cuts, int count, int v) {
    int[] c = count + 2 > cuts.length ? Arrays.copyOf(cuts, 2 * cuts.length + 2) : cuts;
    c[count] = v;
    c[count + 1] = cutAfter(v);
    return c;
  }

  /** The cut after v, v + 1; no value follows Integer.MAX_VALUE, so it repeats v there. */
  private static int cutAfter(int v) {
    return v == Integer.MAX_VALUE ? v : v + 1;
  }

  /** The last value of the segment that starts at v, at most max. */
  private static int segmentEnd(int[] cuts, int v, int max) {
    if (v == max) {
      return max;
    }
    int k = Arrays.binarySearch(cuts, v + 1);
    if (k < 0) {
      k = -k - 1;
    }
    // cuts[k] is the first cut above v
    return k < cuts.length && cuts[k] - 1 < max ? cuts[k] - 1 : max;
  }

  // a domain of more values is counted by domain operations instead of value by value
  private static final int WIDE = 64;

  /** The size of d, 0, 1 or 2 for two or more; with exactly one value it is stored in value[i]. */
  private static int atMostTwo(IntDomain d, int[] value, int i) {
    int size = d.getSize();
    if (size == 1) {
      value[i] = d.min();
    }
    return Math.min(size, 2);
  }

  /**
   * The number of values d shares with s, 0, 1 or 2 for two or more; with exactly one it is stored
   * in value[i]. It enumerates the smaller of the two domains.
   */
  private static int countShared(IntDomain d, IntDomain s, int[] value, int i) {
    if (s.isEmpty() || !d.isIntersecting(s)) {
      return 0;
    }
    IntDomain small = d.getSize() <= s.getSize() ? d : s;
    IntDomain large = small == d ? s : d;
    if (small.getSize() > WIDE) {
      return atMostTwo(d.intersect(s), value, i);
    }
    int count = 0;
    for (int w = small.min(); ; w = small.nextValue(w)) {
      if (large.contains(w)) {
        if (++count == 2) {
          return 2;
        }
        value[i] = w;
      }
      if (w == small.max()) {
        return count;
      }
    }
  }

  /**
   * The number of values of d outside s, 0, 1 or 2 for two or more; with exactly one it is stored
   * in value[i].
   */
  private static int countOutside(IntDomain d, IntDomain s, int[] value, int i) {
    if (d.getSize() > s.getSize() + 1) {
      return 2;
    }
    if (d.getSize() > WIDE) {
      return atMostTwo(d.subtract(s), value, i);
    }
    int count = 0;
    for (int w = d.min(); ; w = d.nextValue(w)) {
      if (!s.contains(w)) {
        if (++count == 2) {
          return 2;
        }
        value[i] = w;
      }
      if (w == d.max()) {
        return count;
      }
    }
  }

  /**
   * It returns the queued Y variables and clears the queue. Grounded Y are swapped to the front of
   * listOfY during consistency, which changes the meaning of the queued indices, so the queued
   * variables are resolved before any of them is processed.
   */
  private IntVar[] takeQueuedY() {
    IntVar[] queuedY = new IntVar[variableQueueY.size()];
    int q = 0;
    for (Integer yi : variableQueueY) {
      queuedY[q++] = listOfY[yi];
    }
    variableQueueY.clear();
    return queuedY;
  }

  private void narrowN(Store store, int lb, int ub) {
    int minN = Math.max(n.min(), lb);
    int maxN = Math.min(n.max(), ub);
    if (minN > maxN) {
      throw Store.failException;
    }
    n.domain.in(store.level, n, minN, maxN);
  }

  @Override
  public void impose(Store store) {

    xIndex = Var.positionMapping(listOfX, false, this.getClass());

    yIndex = Var.positionMapping(listOfY, false, this.getClass());

    lbS = new MutableDomain(store);
    futureLbS = new MutableDomain(store);

    ubShared = new int[listOfX.length];
    ubSharedValue = new int[listOfX.length];
    lbOutside = new int[listOfX.length];
    lbOutsideValue = new int[listOfX.length];

    lb0Ts = new TimeStampInt(store, 0);
    ub0Ts = new TimeStampInt(store, listOfX.length);

    yGrounded = new TimeStampInt(store, 0);

    store.raiseLevelBeforeConsistency = true;

    super.impose(store);
  }

  @Override
  public void queueVariable(int level, Var variable) {
    if (variable instanceof IntVar intVar) {
      if (DEBUG_ALL) {
        log.debug(" %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%% ");
        log.debug("Var {}{}", intVar, intVar.recentDomainPruning());
      }

      Integer index = yIndex.get(intVar);
      if (index != null) {
        variableQueueY.add(index);
      }
    }
  }

  @Override
  public boolean satisfied() {

    if (n.singleton()) {

      int lb0 = lb0Ts.value();
      int ub0 = ub0Ts.value();

      boolean allYsGrounded = yGrounded.value() == listOfY.length;

      if (allYsGrounded && n.value() == lb0 && lb0 == ub0) {
        return true;
      }

      // the stamps lag behind the variables this constraint grounded itself, so a ground
      // assignment is counted directly (groundCount checks that every X and Y is ground)
      int count = groundCount();
      return count >= 0 && n.value() == count;
    }
    return false;
  }

  /** The number of X equal to some Y if all of them are ground, otherwise -1. */
  private int groundCount() {
    int count = 0;
    for (IntVar x : listOfX) {
      if (!x.singleton()) {
        return -1;
      }
      for (IntVar y : listOfY) {
        if (!y.singleton()) {
          return -1;
        }
        if (x.value() == y.value()) {
          count++;
          break;
        }
      }
    }
    return count;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id()).append("\n");

    for (IntVar v : this.listOfX) {
      result.append("X variable ").append(v.id).append(" : ").append(v.domain);
      result.append(AMONG_ATTACHED);
      result.append(v.domain.constraints().contains(this)).append(" \n");
    }

    for (IntVar v : this.listOfY) {
      result.append("Y variable ").append(v.id).append(" : ").append(v.domain);
      result.append(AMONG_ATTACHED);
      result.append(v.domain.constraints().contains(this)).append(" \n");
    }

    result.append("variable ").append(n.id).append(" : ").append(n.domain);
    result.append(AMONG_ATTACHED);
    result.append(n.domain.constraints().contains(this)).append("\n");

    return result.toString();
  }

  private void swapXtoFront(int fromIndex, int targetIndex) {
    if (fromIndex != targetIndex) {
      IntVar x = listOfX[fromIndex];
      IntVar tmp = listOfX[targetIndex];
      listOfX[targetIndex] = x;
      listOfX[fromIndex] = tmp;
      xIndex.put(x, targetIndex);
      xIndex.put(tmp, fromIndex);
    }
  }

  private void swapXtoBack(int fromIndex, int targetIndex) {
    if (fromIndex != targetIndex) {
      IntVar x = listOfX[fromIndex];
      IntVar tmp = listOfX[targetIndex];
      listOfX[targetIndex] = x;
      listOfX[fromIndex] = tmp;
      xIndex.put(x, targetIndex);
      xIndex.put(tmp, fromIndex);
    }
  }

  private void swapYtoFront(int fromIndex, int targetIndex) {
    if (fromIndex != targetIndex) {
      IntVar y = listOfY[fromIndex];
      IntVar tmp = listOfY[targetIndex];
      listOfY[targetIndex] = y;
      listOfY[fromIndex] = tmp;
      yIndex.put(y, targetIndex);
      yIndex.put(tmp, fromIndex);
    }
  }

  @Override
  public AmongVar copy(VarMap map) {
    return new AmongVar(map.get(listOfX), map.get(listOfY), map.get(n));
  }
}
