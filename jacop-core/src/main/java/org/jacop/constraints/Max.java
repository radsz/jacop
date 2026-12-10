/*
 * Max.java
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
import java.util.Optional;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.ToIntFunction;
import org.jacop.api.Copyable;
import org.jacop.api.Functional;
import org.jacop.api.Simplifiable;
import org.jacop.api.VarMap;
import org.jacop.api.Violation;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;
import org.jacop.lcg.MaxExplanation;
import org.jacop.lcg.PbEncodable;
import org.jacop.lcg.PbModel;

/**
 * Max constraint implements the Maximum/2 constraint. It provides the maximum variable from all
 * variables on the list.
 *
 * <p>max(list) = max.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class Max extends AbstractMinMax
    implements Functional, Violation, Simplifiable, Copyable<Max>, Explainable, PbEncodable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** It specifies variable max which stores the maximum value present in the list. */
  private final IntVar max;

  /**
   * It constructs max constraint.
   *
   * @param max variable denoting the maximum value
   * @param list the array of variables for which the maximum value is imposed.
   */
  public Max(IntVar[] list, IntVar max) {

    super(idNumber, list, max);
    this.max = max;
  }

  /**
   * It constructs max constraint.
   *
   * @param max variable denoting the maximum value
   * @param variables the array of variables for which the maximum value is imposed.
   */
  public Max(List<? extends IntVar> variables, IntVar max) {
    this(variables.toArray(IntVar[]::new), max);
  }

  @Override
  public void consistency(Store store) {

    int start = position.value();

    do {

      store.propagationHasOccurred = false;
      IntVar v;

      int minValue = Integer.MIN_VALUE;
      int maxValue = Integer.MIN_VALUE;

      int maxMax = max.max();
      int minMax = max.min();
      for (int i = start; i < l; i++) {

        v = list[i];

        int varMin = v.min();
        int varMax = v.max();

        if (varMax < minMax) {
          swap(start, i);
          start++;
        } else if (varMax > maxMax) {
          v.domain.inMax(store.level, v, maxMax);
        }

        minValue = Math.max(minValue, varMin);
        maxValue = Math.max(maxValue, varMax);
      }

      if (minValue > max.min() || maxValue < max.max()) {
        max.domain.in(store.level, max, minValue, maxValue);
      }

      if (start == l) { // all variables have their max value lower than min value of max variable
        throw Store.failException;
      }

      handleSingleRemainingVariable(store, start);
    } while (store.propagationHasOccurred);

    position.update(start);

    // entailed once max is fixed to a value a list variable is fixed to, since every variable
    // is already at most max: the constraint is not woken again by the other variables
    if (max.singleton()) {
      int value = max.value();
      for (int i = start; i < l; i++) {
        if (list[i].singleton() && list[i].value() == value) {
          removeConstraint();
          break;
        }
      }
    }
  }

  private void handleSingleRemainingVariable(Store store, int start) {
    if (start
        == list.length
            - 1) { // one variable on the list is maximal; its is min > max of all other variables
      // under lazy clause generation a large variable takes only the bounds of a sparse max:
      // every value removed between them would be an atom
      AtomicTrail.in(store, list[start], max.dom());

      if (max.singleton()) {
        removeConstraint();
      }
    }
  }

  @Override
  public boolean satisfied() {

    boolean sat = max.singleton();
    int maxVal = max.min();
    int i = 0;
    int eq = 0;
    while (sat && i < list.length) {
      if (list[i].singleton() && list[i].value() == maxVal) {
        eq++;
      }
      sat = list[i].max() <= maxVal;
      i++;
    }
    return sat && eq > 0;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());

    result.append(" : max(  [ ");
    appendArrayToString(result, list);
    result.append("], ").append(this.max);
    result.append(")");

    return result.toString();
  }

  @Override
  public Optional<List<Constraint>> simplify() {
    if (getClass() != Max.class) {
      return Optional.empty();
    }
    return GlobalSimplification.extremum(list, max, true, l -> new Max(l, max));
  }

  @Override
  public Max copy(VarMap map) {
    return new Max(map.get(list), map.get(max));
  }

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    return getClass() == Max.class && MaxExplanation.explain(trail, entry, list, max, true, out);
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    return getClass() == Max.class && MaxExplanation.explainFailure(trail, list, max, true, out);
  }

  @Override
  public long violation(ToIntFunction<IntVar> value) {
    long localMax = Long.MIN_VALUE;
    for (IntVar v : list) {
      localMax = Math.max(localMax, value.applyAsInt(v));
    }
    return Math.abs(localMax - value.applyAsInt(target));
  }

  @Override
  public IntVar functionalResult() {
    return max;
  }

  @Override
  public int functionalValue(ToIntFunction<IntVar> value) {
    int localMax = Integer.MIN_VALUE;
    for (IntVar v : list) {
      localMax = Math.max(localMax, value.applyAsInt(v));
    }
    return localMax;
  }

  // [x >= v] -> [max >= v] for each x, and [max >= v] -> one [x >= v], for every threshold v
  @Override
  public boolean encode(PbModel model) {
    if (getClass() != Max.class) {
      return false;
    }
    int lo = model.domain(target).min();
    int hi = model.domain(target).max();
    for (IntVar x : list) {
      lo = Math.min(lo, model.domain(x).min());
      hi = Math.max(hi, model.domain(x).max());
    }
    for (long vLong = (long) lo + 1; vLong <= hi; vLong++) {
      int v = (int) vLong;
      String t = model.atLeast(target, v);
      String[] some = new String[list.length + 1];
      some[0] = PbModel.not(t);
      for (int i = 0; i < list.length; i++) {
        String a = model.atLeast(list[i], v);
        model.clause(PbModel.not(a), t);
        some[i + 1] = a;
      }
      model.clause(some);
    }
    return true;
  }
}
