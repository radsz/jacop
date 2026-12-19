/*
 * SumInt.java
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

import java.util.Arrays;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Stream;
import org.jacop.api.Copyable;
import org.jacop.api.VarMap;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.LinearExplainable;
import org.jacop.lcg.LinearForm;

/**
 * SumInt constraint implements the summation over several variables.
 *
 * <p>sum(i in 1..N)(xi) = sum
 *
 * <p>It provides the sum from all variables on the list.
 *
 * <p>This implementaiton is based on "Bounds Consistency Techniques for Long Linear Constraints" by
 * Warwick Harvey and Joachim Schimpf
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class SumInt extends AbstractSum implements Copyable<SumInt>, LinearExplainable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** It specifies "variability" of each variable. */
  final long[] I;

  /** It specifies sum of lower bounds (min values) and sum of upper bounds (max values). */
  long sumXmin;

  long sumXmax;

  // an upper bound of I[i] over all i, the largest one computeInit found; pruning only lowers I
  private long maxVariability;

  // propagation reads x[0..free); the variables after it are fixed and their sum is in dropped
  private int free;

  // the fixed variables moved out of the free part of x, for an imposed constraint; otherwise null
  private DroppedTerms dropped;

  // a variable occurs twice (in the list, or in the list and as the sum): pruning one occurrence
  // changes the bounds of the other, so the sums are recomputed after each pruning
  private final boolean aliased;

  /**
   * Constructs a SumInt constraint with the specified relation.
   *
   * @param list variables which are being multiplied by weights.
   * @param rel the relation, one of "==", "{@literal <}", "{@literal >}", "{@literal <=}",
   *     "{@literal >=}", "{@literal !=}"
   * @param sum variable containing the sum of weighted variables.
   */
  public SumInt(IntVar[] list, String rel, IntVar sum) {
    super(parseRelation(rel), sum.getStore(), Arrays.copyOf(list, list.length), sum, list.length);
    checkInputForNullness(
        new String[] {"list", "rel", "sum"}, list, new Object[] {rel}, new Object[] {sum});

    numberId = idNumber.incrementAndGet();

    this.I = new long[l];

    Set<IntVar> distinct = Collections.newSetFromMap(new IdentityHashMap<>());
    distinct.add(sum);
    distinct.addAll(Arrays.asList(list));
    this.aliased = distinct.size() < l + 1;

    if (l <= 2) {
      queueIndex = 0;
    } else {
      queueIndex = 1;
    }

    setScope(Stream.concat(Arrays.stream(list), Stream.of(sum)));
  }

  /**
   * It constructs the constraint SumInt.
   *
   * @param variables variables which are being multiplied by weights.
   * @param rel the relation, one of "==", "{@literal <}", "{@literal >}", "{@literal <=}",
   *     "{@literal >=}", "{@literal !=}"
   * @param sum variable containing the sum of weighted variables.
   */
  public SumInt(List<? extends IntVar> variables, String rel, IntVar sum) {
    this(variables.toArray(IntVar[]::new), rel, sum);
  }

  @Override
  public int getBoundPruningEvent(Var v) {
    // sum(x) <= sum reads only the minima of x and the maximum of sum, >= the other bounds
    boolean lessThan = relationType == LE || relationType == LT;
    if (!lessThan && relationType != GE && relationType != GT) {
      return IntDomain.BOUND;
    }
    boolean inList = false;
    for (int i = 0; i < l; i++) {
      inList |= x[i] == v;
    }
    if (v != sum) {
      return lessThan ? IntDomain.MIN_EVENT : IntDomain.MAX_EVENT;
    }
    if (inList) {
      return IntDomain.BOUND;
    }
    return lessThan ? IntDomain.MAX_EVENT : IntDomain.MIN_EVENT;
  }

  @Override
  public void consistency(Store store) {
    propagate(relationType);
  }

  @Override
  public void notConsistency(Store store) {
    propagate(NEG_REL[relationType]);
  }

  /**
   * Propagates bounds consistency for the given relation type.
   *
   * @param rel the relation type code to propagate.
   */
  public void propagate(int rel) {
    computeInit();
    if (aliased || rel == NE) {
      do {
        store.propagationHasOccurred = false;
        applyRelation(rel);
      } while (store.propagationHasOccurred);
    } else if (rel == EQ) {
      // pruning the maxima reads the minimum of the sum of x and the maximum of sum, and pruning
      // the
      // minima has just run, so the pair is repeated only when one of them changed (the maximum of
      // sum can fall below the sum of the maxima of x when its domain has holes)
      long lastSumMin;
      int lastMax;
      do {
        pruneLtEq(0L);
        lastSumMin = sumXmin;
        lastMax = sum.max();
        pruneGtEq(0L);
      } while (sumXmin != lastSumMin || sum.max() != lastMax);
    } else {
      // an inequality prunes only the bounds its own sum bound does not read: one pass is a
      // fixpoint
      applyRelation(rel);
    }
  }

  private void applyRelation(int rel) {
    switch (rel) {
      case EQ:
        pruneLtEq(0L);
        pruneGtEq(0L);
        break;
      case LE:
        doRelationLe();
        break;
      case LT:
        doRelationLt();
        break;
      case NE:
        doRelationNe();
        break;
      case GT:
        doRelationGt();
        break;
      case GE:
        doRelationGe();
        break;
      default:
        throw new RuntimeException("Internal error in " + getClass().getName());
    }
  }

  private void doRelationLe() {
    pruneLtEq(0L);
    if (!reified && sumXmax <= sum.min()) {
      removeConstraint();
    }
  }

  private void doRelationLt() {
    pruneLtEq(1L);
    if (!reified && sumXmax < sum.min()) {
      removeConstraint();
    }
  }

  private void doRelationNe() {
    pruneNeq();
    if (!reified && (sumXmin > sum.max() || sumXmax < sum.min())) {
      removeConstraint();
    }
  }

  private void doRelationGt() {
    pruneGtEq(1L);
    if (!reified && sumXmin > sum.max()) {
      removeConstraint();
    }
  }

  private void doRelationGe() {
    pruneGtEq(0L);
    if (!reified && sumXmin >= sum.max()) {
      removeConstraint();
    }
  }

  private void computeInit() {
    if (dropped != null) {
      computeInitDropping();
      return;
    }
    long f = 0;
    long e = 0;
    long min;
    long max;

    long largest = 0;
    for (int i = 0; i < l; i++) {
      IntDomain xd = x[i].dom();
      min = xd.min();
      max = xd.max();
      f += min;
      e += max;
      I[i] = max - min;
      largest = Math.max(largest, max - min);
    }

    maxVariability = largest;
    free = l;
    sumXmin = f;
    sumXmax = e;
  }

  /** Computes the bounds of the sum of x like computeInit and moves the fixed variables out. */
  private void computeInitDropping() {
    long f = dropped.fixedSum;
    long e = f;
    long largest = 0;
    int i = 0;
    int end = dropped.freeFirst;
    while (i < end) {
      IntDomain xd = x[i].dom();
      long min = xd.min();
      long max = xd.max();
      f += min;
      e += max;
      if (min == max) {
        dropped.drop(min);
        end--;
        IntVar v = x[i];
        x[i] = x[end];
        x[end] = v;
        dropped.freeFirst = end;
      } else {
        I[i] = max - min;
        largest = Math.max(largest, max - min);
        i++;
      }
    }
    maxVariability = largest;
    free = end;
    sumXmin = f;
    sumXmax = e;
  }

  @Override
  public void impose(Store store) {
    // fixed variables are moved behind the free ones; short sums gain nothing from it, and with a
    // repeated variable the sums are recomputed after every pruning anyway
    if (getClass() == SumInt.class && !aliased && l > 3) {
      dropped = new DroppedTerms(store, l, 0);
    }
    super.impose(store);
  }

  private void pruneLtEq(long b) {
    pruneDirection(true, b);
  }

  private void pruneGtEq(long b) {
    pruneDirection(false, b);
  }

  /**
   * Prunes variables based on the direction of the constraint.
   *
   * @param isLtEq true for less-than-or-equal pruning, false for greater-than-or-equal pruning
   * @param b the offset value
   */
  private void pruneDirection(boolean isLtEq, long b) {
    if (isLtEq) {
      pruneMin(sum, sumXmin + b);
    } else {
      pruneMax(sum, sumXmax - b);
    }
    if (aliased) {
      computeInit();
    }
    long sumBound = isLtEq ? sum.max() : sum.min();
    if (!aliased
        && maxVariability <= (isLtEq ? sumBound - sumXmin - b : -(sumBound - sumXmax + b))) {
      return;
    }
    for (int i = 0; i < free; i++) {
      pruneVariableForDirection(i, isLtEq, b, sumBound);
    }
  }

  private void pruneVariableForDirection(int i, boolean isLtEq, long b, long sumBound) {
    boolean condition = isLtEq ? I[i] > (sumBound - sumXmin - b) : I[i] > -(sumBound - sumXmax + b);
    if (!condition) {
      return;
    }
    if (isLtEq) {
      long min = x[i].min();
      long max = min + I[i];
      if (pruneMax(x[i], sumBound - sumXmin + min - b)) {
        if (aliased) {
          computeInit();
          return;
        }
        long newMax = x[i].max();
        sumXmax -= max - newMax;
        I[i] = newMax - min;
      }
    } else {
      long max = x[i].max();
      long min = max - I[i];
      if (pruneMin(x[i], sumBound - sumXmax + max + b)) {
        if (aliased) {
          computeInit();
          return;
        }
        long newMin = x[i].min();
        sumXmin += newMin - min;
        I[i] = max - newMin;
      }
    }
  }

  private void pruneNeq() {

    if (sumXmin == sumXmax && sumXmin == (int) sumXmin) {
      sum.domain.inComplement(store.level, sum, (int) sumXmin);
      if (aliased) {
        computeInit();
      }
    }
    store.propagationHasOccurred = false;

    long min;
    long max;

    for (int i = 0; i < free; i++) {
      min = x[i].min();
      max = min + I[i];

      if (pruneNe(x[i], sum.min() - sumXmax + max, sum.max() - sumXmin + min)) {
        if (aliased) {
          computeInit();
          continue;
        }
        long newMin = x[i].min();
        long newMax = x[i].max();
        sumXmin += newMin - min;
        sumXmax += newMax - max;
        I[i] = newMax - newMin;
      }
    }
  }

  private boolean pruneMin(IntVar x, long min) {
    if (min > x.min()) {
      // a minimum above every int leaves x no value; clamped it would keep Integer.MAX_VALUE
      if (min > Integer.MAX_VALUE) {
        throw Store.failException;
      }
      x.domain.inMin(store.level, x, (int) min);
      return true;
    } else {
      return false;
    }
  }

  private boolean pruneMax(IntVar x, long max) {
    if (max < x.max()) {
      if (max < Integer.MIN_VALUE) {
        throw Store.failException;
      }
      x.domain.inMax(store.level, x, (int) max);
      return true;
    } else {
      return false;
    }
  }

  private boolean pruneNe(IntVar x, long min, long max) {

    if (min == max) {
      boolean boundsChanged = min == x.min() || max == x.max();

      // a value beyond the int range is no value of x; clamped it would remove an end of the range
      if (min == (int) min) {
        x.domain.inComplement(store.level, x, (int) min);
      }

      return boundsChanged;
    }

    return false;
  }

  /**
   * Computes the minimum and maximum sum bounds from all variables.
   *
   * @return a two-element array where [0] is sMin and [1] is sMax
   */
  private long[] computeSumBounds() {
    long sMin = 0;
    long sMax = 0;

    for (int i = 0; i < l; i++) {
      sMin += x[i].min();
      sMax += x[i].max();
    }

    return new long[] {sMin, sMax};
  }

  /**
   * Checks whether the equality relation is satisfied.
   *
   * @return true if the sum of variables equals the sum variable.
   */
  public boolean satisfiedEq() {

    long[] bounds = computeSumBounds();
    long sMin = bounds[0];
    long sMax = bounds[1];

    return sMax <= sum.min() && sMin >= sum.max();
  }

  /**
   * Checks whether the not-equal relation is satisfied.
   *
   * @return true if the sum of variables is guaranteed to differ from the sum variable.
   */
  public boolean satisfiedNeq() {

    long[] bounds = computeSumBounds();
    long sMin = bounds[0];
    long sMax = bounds[1];

    return sMin > sum.max() || sMax < sum.min();
  }

  /**
   * Computes the sum of variable bounds in the specified direction.
   *
   * @param useMax true to compute sum of max values, false to compute sum of min values
   * @return the computed sum
   */
  private long computeSumBound(boolean useMax) {
    long sumBound = 0;

    for (int i = 0; i < l; i++) {
      sumBound += useMax ? x[i].max() : x[i].min();
    }

    return sumBound;
  }

  /**
   * Checks whether the less-than or equal relation is satisfied, with an optional offset.
   *
   * @param b the offset (0 for less-or-equal, 1 for strictly less-than).
   * @return true if the relation is satisfied.
   */
  public boolean satisfiedLtEq(int b) {

    long sMax = computeSumBound(true);

    return sMax <= (long) sum.min() - b;
  }

  /**
   * Checks whether the greater-than or equal relation is satisfied, with an optional offset.
   *
   * @param b the offset (0 for greater-or-equal, 1 for strictly greater-than).
   * @return true if the relation is satisfied.
   */
  public boolean satisfiedGtEq(int b) {

    long sMin = computeSumBound(false);

    return sMin >= (long) sum.max() + b;
  }

  @Override
  public boolean satisfied() {

    return entailed(relationType);
  }

  @Override
  public boolean notSatisfied() {

    return entailed(NEG_REL[relationType]);
  }

  private boolean entailed(int rel) {

    return switch (rel) {
      case EQ -> satisfiedEq();
      case LE -> satisfiedLtEq(0);
      case LT -> satisfiedLtEq(1);
      case NE -> satisfiedNeq();
      case GT -> satisfiedGtEq(1);
      case GE -> satisfiedGtEq(0);
      default -> false;
    };
  }

  @Override
  public String toString() {
    return toStringHelper("SumInt");
  }

  @Override
  public SumInt copy(VarMap map) {
    return new SumInt(map.get(x), rel2String(), map.get(sum));
  }

  @Override
  public LinearForm linearForm() {
    return getClass() == SumInt.class ? sumForm() : null;
  }
}
