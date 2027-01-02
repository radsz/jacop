/*
 * CountVar.java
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
import java.util.List;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.ToIntFunction;
import java.util.stream.Stream;
import org.jacop.api.Copyable;
import org.jacop.api.VarMap;
import org.jacop.api.Violation;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;

/**
 * CountVar constraint implements the counting over number of occurrences of a given value in a list
 * of variables. The number of occurrences is specified by variable counter.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class CountVar extends AbstractCount implements Violation, Copyable<CountVar>, Explainable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /** It specifies variable to count the number of occurences of the specified value in a list. */
  private final IntVar counter;

  /** The value to which is any variable is equal to makes the constraint count it. */
  private final IntVar value;

  /** The positions of the list that hold the value variable itself, each always counted. */
  private final int repeats;

  /**
   * It constructs a CountVar constraint.
   *
   * @param value value which is counted
   * @param list variables which equality to val is counted.
   * @param counter number of variables equal to val.
   */
  public CountVar(IntVar[] list, IntVar counter, IntVar value) {

    super(idNumber, list);

    checkInputForNullness(
        new String[] {"list", "counter", "value"},
        list,
        new Object[] {counter},
        new Object[] {value});

    this.counter = counter;
    this.value = value;
    this.repeats = (int) Arrays.stream(list).filter(v -> v == value).count();

    setScope(
        Stream.concat(
            Stream.of(value), Stream.concat(Arrays.stream(this.list), Stream.of(counter))));
  }

  /**
   * It constructs a CountVar constraint.
   *
   * @param value value which is counted
   * @param list variables which equality to val is counted.
   * @param counter number of variables equal to val.
   */
  public CountVar(List<? extends IntVar> list, IntVar counter, IntVar value) {
    this(list.toArray(new IntVar[0]), counter, value);
  }

  @Override
  public void consistency(final Store store) {

    // Pruning the value, or a variable that is also the counter or the value, changes the counts,
    // so propagate until nothing changes.
    do {

      store.propagationHasOccurred = false;

      countEqualAndMaybe();
      int numberEq = countEq;
      int numberMayBe = countMayBe;
      int start = countStart;

      if (numberEq + numberMayBe == counter.min()) {
        // every undecided variable equals the value: first narrow the value to all of them, then
        // each of them to the value (under lazy clause generation a large one takes only the
        // bounds of a sparse other, since every value removed between them would be an atom; the
        // loop repeats until nothing changes)
        for (int i = start; i < list.length; i++) {
          IntVar v = list[i];
          AtomicTrail.in(store, value, v.domain);
        }
        for (int i = start; i < list.length; i++) {
          IntVar v = list[i];
          AtomicTrail.in(store, v, value.domain);
        }
        if (value.singleton()) {
          counter.domain.inValue(store.level, counter, numberEq + numberMayBe);
          removeConstraint();
          return;
        }
      } else if (numberEq == counter.max()) {
        // no undecided variable equals the value
        if (value.singleton()) {
          for (int i = start; i < list.length; i++) {
            IntVar v = list[i];
            v.domain.inComplement(store.level, v, value.value());
          }
          counter.domain.inValue(store.level, counter, numberEq);
          removeConstraint();
          return;
        }
        for (int i = start; i < list.length; i++) {
          IntVar v = list[i];
          if (v.singleton()) {
            value.domain.inComplement(store.level, value, v.value());
          }
        }
      }

      updateState(numberEq, start);

      counter.domain.in(store.level, counter, numberEq, numberEq + numberMayBe);

      if (!value.singleton() && value.getSize() <= SMALL_VALUE_DOMAIN) {
        pruneByValueCounts(store, start);
      }

    } while (store.propagationHasOccurred);
  }

  /** The value domains up to this size are checked value by value against the counter. */
  private static final int SMALL_VALUE_DOMAIN = 64;

  /** The values of the value variable, and for each the undecided variables fixed to it. */
  private final int[] values = new int[SMALL_VALUE_DOMAIN];

  private final int[] valueEq = new int[SMALL_VALUE_DOMAIN];

  /** For each value, the undecided variables that are not fixed but contain it. */
  private final int[] valueMayBe = new int[SMALL_VALUE_DOMAIN];

  /**
   * Prunes value by value, for a value variable that is not fixed: the value variable keeps the
   * values w whose possible numbers of occurrences meet the counter, the counter keeps those
   * numbers, and a variable of the list keeps a value if some w still meets the counter with it.
   * The decided variables do not intersect the value variable, so only the undecided ones count.
   *
   * @param store the constraint store.
   * @param start the first undecided variable.
   */
  private void pruneByValueCounts(Store store, int start) {
    int candidates = 0;
    for (ValueEnumeration e = value.domain.valueEnumeration(); e.hasMoreElements(); ) {
      values[candidates++] = e.nextElement();
    }
    int size = 0;
    IntervalDomain numbers = new IntervalDomain();
    for (int k = 0; k < candidates; k++) {
      int w = values[k];
      int numberEq = 0;
      int numberMayBe = 0;
      for (int i = start; i < list.length; i++) {
        IntVar v = list[i];
        if (v.domain.contains(w)) {
          if (v.singleton()) {
            numberEq++;
          } else {
            numberMayBe++;
          }
        }
      }
      if (counter.domain.isIntersecting(numberEq, numberEq + numberMayBe)) {
        values[size] = w;
        valueEq[size] = numberEq;
        valueMayBe[size] = numberMayBe;
        size++;
        numbers.unionAdapt(numberEq, numberEq + numberMayBe);
      } else {
        value.domain.inComplement(store.level, value, w);
      }
    }
    counter.domain.in(store.level, counter, numbers);

    for (int i = start; i < list.length; i++) {
      IntVar v = list[i];
      if (!v.singleton()) {
        pruneListVariable(store, v, size);
      }
    }
  }

  /**
   * Keeps a value of an unfixed list variable only if some remaining value w of the value variable
   * still meets the counter with it.
   *
   * @param store the constraint store.
   * @param v the list variable.
   * @param size the number of remaining values in {@link #values}.
   */
  private void pruneListVariable(Store store, IntVar v, int size) {
    // the values w that meet the counter when v differs from w; two of them support every value
    int supports = 0;
    int support = 0;
    for (int j = 0; j < size && supports < 2; j++) {
      int w = values[j];
      int max = valueEq[j] + valueMayBe[j] - (v.domain.contains(w) ? 1 : 0);
      if (counter.domain.isIntersecting(valueEq[j], max)) {
        supports++;
        support = w;
      }
    }
    if (supports == 2) {
      return;
    }
    // a value a not supported that way needs w = a, with v counted
    IntervalDomain kept = new IntervalDomain();
    for (int j = 0; j < size; j++) {
      int w = values[j];
      if (v.domain.contains(w)
          && counter.domain.isIntersecting(valueEq[j] + 1, valueEq[j] + valueMayBe[j])) {
        kept.unionAdapt(w, w);
      }
    }
    if (supports == 1) {
      if (!kept.contains(support)) {
        v.domain.inComplement(store.level, v, support);
      }
    } else {
      // under lazy clause generation a large v takes only the bounds of kept (AtomicTrail):
      // every value removed between them would be an atom
      AtomicTrail.in(store, v, kept);
    }
  }

  private void countEqualAndMaybe() {
    boundByRepeats();
    // moving the value's bounds to list values changes no count, so it needs no second pass
    boolean pruned = value.store.propagationHasOccurred;
    restrictValueToList();
    value.store.propagationHasOccurred = pruned;
    int numberEq = numberEqual();
    int numberMayBe = 0;
    int start = position();
    for (int i = start; i < list.length; i++) {
      IntVar v = list[i];
      if (v.domain.isIntersecting(value.domain)) {
        if (v.singleton() && value.singleton() && v.value() == value.value()) {
          numberEq++;
          swap(start, i);
          start++;
        } else {
          numberMayBe++;
        }
      } else {
        swap(start, i);
        start++;
      }
    }
    countEq = numberEq;
    countMayBe = numberMayBe;
    countStart = start;
  }

  /**
   * Bounds the counter by the positions that hold the value variable itself, which always equal it:
   * until the value is fixed they are undecided, so the count of the decided ones misses them. When
   * the counter allows no more than them, a fixed list variable cannot be the value. Not under a
   * proof, whose steps follow the rows of the constraints.
   */
  private void boundByRepeats() {
    Store store = value.store;
    if (repeats == 0 || value.singleton() || store.isProofLogging()) {
      return;
    }
    int least = numberEqual() + repeats;
    counter.domain.inMin(store.level, counter, least);
    if (counter.max() == least) {
      for (int i = position(); i < list.length; i++) {
        IntVar v = list[i];
        if (v != value && v.singleton()) {
          value.domain.inComplement(store.level, value, v.value());
        }
      }
    }
  }

  /**
   * Keeps the bounds of the value within the union of the domains of the undecided list variables
   * when the counter needs at least one occurrence: one of them equals the value. The decided
   * variables miss the value's domain, since no variable is counted while the value is not fixed. A
   * value of at most {@link #SMALL_VALUE_DOMAIN} values is pruned value by value instead. Not under
   * a proof, whose steps follow the rows of the constraints.
   */
  private void restrictValueToList() {
    // the span, not the size, which a large bit set counts word by word
    if (counter.min() >= 1 && (long) value.max() - value.min() >= SMALL_VALUE_DOMAIN) {
      keepValueWithinList();
    }
  }

  /** The positions of the list that held the value's minimum and maximum when last checked. */
  private int minSupport;

  private int maxSupport;

  /** The least list value at least the value's minimum, and the largest at most its maximum. */
  private long lowest;

  private long highest;

  /** The most moves of the value's bounds to values of the list, per call. */
  private static final int BOUND_MOVES = 8;

  // the bounds of the value within the union of the domains of the list variables not decided
  // before, with no union built: the bounds move to the nearest list values up to BOUND_MOVES
  // times (past holes of the value), the rest left to the next call
  private void keepValueWithinList() {
    Store store = value.store;
    int start = position();
    if (repeats > 0 || value.singleton() || store.isProofLogging() || start == list.length) {
      return;
    }
    for (int moves = 0; moves < BOUND_MOVES && !boundsHeld(start); moves++) {
      if (lowest > highest) {
        // no list variable can take the value; the counts fail it
        return;
      }
      value.domain.in(store.level, value, (int) lowest, (int) highest);
    }
  }

  // whether list variables from start on hold both bounds of the value; if not, sets lowest and
  // highest. The walk starts at the positions that held the bounds last time, hints that need no
  // restoring, so a search that fixes the list in order finds the next holders at once.
  private boolean boundsHeld(int start) {
    int min = value.min();
    int max = value.max();
    int width = list.length - start;
    int from = Math.floorMod(minSupport - start, width);
    boolean minHeld = false;
    boolean maxHeld = list[start + Math.floorMod(maxSupport - start, width)].domain.contains(max);
    lowest = Long.MAX_VALUE;
    highest = Long.MIN_VALUE;
    for (int k = 0; k < width && !(minHeld && maxHeld); k++) {
      int i = start + (from + k) % width;
      IntDomain d = list[i].domain;
      if (!minHeld && d.contains(min)) {
        minHeld = true;
        minSupport = i;
      }
      if (!maxHeld && d.contains(max)) {
        maxHeld = true;
        maxSupport = i;
      }
      lowest = Math.min(lowest, after(d, min));
      highest = Math.max(highest, before(d, max));
    }
    lowest = minHeld ? min : lowest;
    highest = maxHeld ? max : highest;
    return minHeld && maxHeld;
  }

  // the least value of d at least a, or Long.MAX_VALUE
  private static long after(IntDomain d, int a) {
    if (d.max() < a) {
      return Long.MAX_VALUE;
    }
    return d.min() >= a ? d.min() : d.nextValue(a);
  }

  // the largest value of d at most a, or Long.MIN_VALUE
  private static long before(IntDomain d, int a) {
    if (d.min() > a) {
      return Long.MIN_VALUE;
    }
    return d.max() <= a ? d.max() : d.previousValue(a);
  }

  @Override
  public void notConsistency(final Store store) {

    int numberEq = numberEqual();
    int numberMayBe = 0;
    int start = position();
    for (int i = start; i < list.length; i++) {
      IntVar v = list[i];
      if (v.domain.isIntersecting(value.domain)) {
        if (v.singleton() && value.singleton() && v.value() == value.value()) {
          numberEq++;
          swap(start, i);
          start++;
        } else {
          numberMayBe++;
        }
      } else { // does not have the value in its domain
        swap(start, i);
        start++;
      }
    }

    if (numberEq > counter.max() || numberEq + numberMayBe < counter.min()) {
      removeConstraint();
      return;
    }

    if (start == list.length) {
      counter.domain.inComplement(store.level, counter, numberEq);
    } else if (counter.singleton()) {
      pruneNegation(store, start, numberEq, numberMayBe);
    }

    updateState(numberEq, start);
  }

  /**
   * Prunes the negation with a fixed counter: a counter of 0 with none counted needs an occurrence,
   * so the value is within the list's domains, and a fixed value with one variable left that may
   * take it lets that variable decide the count.
   */
  private void pruneNegation(Store store, int start, int numberEq, int numberMayBe) {
    if (counter.value() == 0 && numberEq == 0) {
      keepValueWithinList();
    }
    if (numberMayBe == 1 && value.singleton()) {
      fixLastOpen(store, start, numberEq);
    }
  }

  /**
   * In the negation, with the value and the counter fixed and one variable left that may take the
   * value, that variable decides the count: it takes the value when the counter is the count of the
   * others, and loses it when the counter is one more. Not under a proof, whose steps follow the
   * rows of the constraints.
   */
  private void fixLastOpen(Store store, int start, int numberEq) {
    if (store.isProofLogging()) {
      return;
    }
    // the counting put the only variable that may take the value last
    IntVar v = list[start];
    if (counter.value() == numberEq) {
      v.domain.inValue(store.level, v, value.value());
    } else if (counter.value() == numberEq + 1) {
      v.domain.inComplement(store.level, v, value.value());
    }
  }

  @Override
  public boolean satisfied() {

    int eq = 0;
    int notEq = 0;

    for (IntVar v : list) {
      if (v.singleton() && value.singleton() && v.value() == value.value()) {
        eq++;
      } else if (!v.domain.isIntersecting(value.domain)) {
        notEq++;
      }
    }

    return eq + notEq == list.length && counter.singleton(eq);
  }

  @Override
  public boolean notSatisfied() {

    int eq = 0;
    int notEq = 0;

    for (IntVar v : list) {
      if (v.singleton() && value.singleton() && v.value() == value.value()) {
        eq++;
      } else if (!v.domain.isIntersecting(value.domain)) {
        notEq++;
      }
    }

    // the count lies between the fixed occurrences and those still possible
    return !counter.domain.isIntersecting(eq, list.length - notEq);
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());

    result.append(" : countVar(").append(value).append(",[");
    appendArrayToString(result, list);
    result.append("], ").append(counter).append(" )");

    return result.toString();
  }

  /*
   * Explanations for lazy clause generation. A list variable is ruled out when its domain misses
   * the value's, and counted when it and the value are fixed to the same w. The counter is at
   * least the number counted and at most the number not ruled out. When the counter needs every
   * variable not ruled out, each of them equals the value, so it is within the value's domain and
   * the value within its domain; when the counter allows no more than those counted and the value
   * is fixed to w, the others lose w. The pruning of the value by counts per value is left to the
   * generic reason.
   */

  /** A list variable and the value are compared value by value over at most this many values. */
  private static final int OVERLAP_WIDTH = 256;

  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    IntVar v = trail.variable(entry);
    if (v == counter) {
      return explainCounter(trail, entry, out);
    }
    if (v == value) {
      return explainValue(trail, entry, out);
    }
    for (int i = 0; i < list.length; i++) {
      if (list[i] == v) {
        return explainListVariable(trail, entry, i, out);
      }
    }
    return false;
  }

  private boolean explainCounter(AtomicTrail trail, int entry, EntryList out) {
    int kind = trail.kind(entry);
    int mark = out.size();
    if (kind == AtomicTrail.NE) {
      return false;
    }
    int bound = trail.skippedBound(entry);
    if (kind == AtomicTrail.GE) {
      int w = fixedValue(trail, entry);
      if (w != Integer.MIN_VALUE && addCounted(trail, entry, w, bound, -1, out)) {
        trail.addSkippedHoles(entry, bound, out);
        citeValue(trail, entry, w, out);
        return true;
      }
    } else if (addRuledOut(trail, entry, list.length - bound, -1, out)) {
      trail.addSkippedHoles(entry, bound, out);
      return true;
    }
    out.truncate(mark);
    return false;
  }

  private boolean explainValue(AtomicTrail trail, int entry, EntryList out) {
    int kind = trail.kind(entry);
    int mark = out.size();
    int least = trail.minBefore(counter, entry);
    if (kind == AtomicTrail.NE && explainValueOut(trail, entry, trail.value(entry), out)) {
      return true;
    }
    out.truncate(mark);
    // every list variable not ruled out equals the value, and one of them misses the atom's
    // values
    if (least < 1) {
      return false;
    }
    for (int i = 0; i < list.length; i++) {
      if (list[i] != value
          && list[i] != counter
          && within(trail, entry, list[i], out)
          && addRuledOut(trail, entry, list.length - least, i, out)) {
        trail.addBoundReaching(counter, entry, true, least, out);
        return true;
      }
      out.truncate(mark);
    }
    if (explainValueInList(trail, entry, out)) {
      trail.addBoundReaching(counter, entry, true, 1, out);
      return true;
    }
    return false;
  }

  // no list variable takes the atom's values: with an occurrence needed, the value is within the
  // union of the list's domains
  private boolean explainValueInList(AtomicTrail trail, int entry, EntryList out) {
    int mark = out.size();
    boolean found =
        trail.kind(entry) == AtomicTrail.NE
            ? allExclude(trail, entry, trail.value(entry), out)
            : allMissRemoved(trail, entry, out);
    if (!found) {
      out.truncate(mark);
    }
    return found;
  }

  // cites why no list variable takes a, when the value is not in the list
  private boolean allExclude(AtomicTrail trail, int entry, int a, EntryList out) {
    for (IntVar x : list) {
      if (x == value || !excludes(trail, x, entry, a, out)) {
        return false;
      }
    }
    return true;
  }

  // cites why no list variable takes a value a bound entry of the value removes
  private boolean allMissRemoved(AtomicTrail trail, int entry, EntryList out) {
    // the values the atom removes from the value's range before it, up to the computed bound
    int bound = trail.skippedBound(entry);
    boolean ge = trail.kind(entry) == AtomicTrail.GE;
    long lo = ge ? trail.minBefore(value, entry) : bound + 1L;
    long hi = ge ? bound - 1L : trail.maxBefore(value, entry);
    boolean ranged = false;
    for (IntVar x : list) {
      if (x == value) {
        return false;
      }
      if (!beyond(trail, entry, x, out)) {
        if (!missesRange(trail, x, entry, lo, hi, out)) {
          return false;
        }
        ranged = true;
      }
    }
    if (ranged) {
      trail.addBoundReaching(value, entry, ge, ge ? lo : hi, out);
    }
    trail.addSkippedHoles(entry, bound, out);
    return true;
  }

  // cites why x is at least (GE) or at most (LE) the entry's computed bound before it
  private static boolean beyond(AtomicTrail trail, int entry, IntVar x, EntryList out) {
    int bound = trail.skippedBound(entry);
    boolean ge = trail.kind(entry) == AtomicTrail.GE;
    if (ge ? trail.minBefore(x, entry) < bound : trail.maxBefore(x, entry) > bound) {
      return false;
    }
    trail.addBoundReaching(x, entry, ge, bound, out);
    return true;
  }

  // cites why x takes no value of lo..hi that the value may take before the entry
  private boolean missesRange(
      AtomicTrail trail, IntVar x, int entry, long lo, long hi, EntryList out) {
    if (lo > hi) {
      return true;
    }
    int xMin = trail.minBefore(x, entry);
    int xMax = trail.maxBefore(x, entry);
    long from = Math.max(lo, xMin);
    long to = Math.min(hi, xMax);
    if (from > to) {
      // x lies beyond one end of the range
      boolean above = xMin > hi;
      trail.addBoundReaching(x, entry, above, above ? hi + 1 : lo - 1, out);
      return true;
    }
    if (to - from >= OVERLAP_WIDTH) {
      return false;
    }
    if (from > lo) {
      trail.addBoundReaching(x, entry, true, from, out);
    }
    if (to < hi) {
      trail.addBoundReaching(x, entry, false, to, out);
    }
    for (long a = from; a <= to; a++) {
      if (!trail.excludedBefore(x, (int) a, entry, out)
          && !trail.excludedBefore(value, (int) a, entry, out)) {
        return false;
      }
    }
    return true;
  }

  private boolean explainListVariable(AtomicTrail trail, int entry, int i, EntryList out) {
    IntVar v = list[i];
    int kind = trail.kind(entry);
    int mark = out.size();
    int least = trail.minBefore(counter, entry);
    int w = fixedValue(trail, entry);
    if (w != Integer.MIN_VALUE && removesOnly(trail, entry, w)) {
      // the counter allows no more than the others counted
      int most = trail.maxBefore(counter, entry);
      if (addCounted(trail, entry, w, most, i, out)) {
        trail.addBoundReaching(counter, entry, false, most, out);
        if (kind != AtomicTrail.NE) {
          // a bound that steps over w and the holes behind it
          boolean ge = kind == AtomicTrail.GE;
          trail.addBoundReaching(v, entry, ge, w, out);
          trail.addSkippedHoles(entry, ge ? w + 1 : w - 1, out);
        }
        citeValue(trail, entry, w, out);
        return true;
      }
      out.truncate(mark);
    }
    // the counter needs every other variable not ruled out, and this one, which equals the value
    if (within(trail, entry, value, out)
        && addRuledOut(trail, entry, list.length - least, i, out)) {
      trail.addBoundReaching(counter, entry, true, least, out);
      return true;
    }
    out.truncate(mark);
    return false;
  }

  // the value cannot be a: more list variables are fixed to a than the counter allows, or fewer
  // can take a than it needs
  private boolean explainValueOut(AtomicTrail trail, int entry, int a, EntryList out) {
    int most = trail.maxBefore(counter, entry);
    if (most < list.length && addCounted(trail, entry, a, most + 1, -1, out)) {
      trail.addBoundReaching(counter, entry, false, most, out);
      return true;
    }
    int least = trail.minBefore(counter, entry);
    int found = 0;
    for (int i = 0; i < list.length && found <= list.length - least; i++) {
      if (list[i] != value && excludes(trail, list[i], entry, a, out)) {
        found++;
      }
    }
    if (found > list.length - least) {
      trail.addBoundReaching(counter, entry, true, least, out);
      return true;
    }
    return false;
  }

  // cites why the entry's atom (on another variable) holds for every value of x before it
  private static boolean within(AtomicTrail trail, int entry, IntVar x, EntryList out) {
    int kind = trail.kind(entry);
    if (kind == AtomicTrail.NE) {
      return excludes(trail, x, entry, trail.value(entry), out);
    }
    int bound = trail.skippedBound(entry);
    boolean ge = kind == AtomicTrail.GE;
    if (ge ? trail.minBefore(x, entry) < bound : trail.maxBefore(x, entry) > bound) {
      return false;
    }
    trail.addBoundReaching(x, entry, ge, bound, out);
    trail.addSkippedHoles(entry, bound, out);
    return true;
  }

  @Override
  public boolean explainEntailment(
      AtomicTrail trail, int position, boolean entailed, EntryList out) {
    int mark = out.size();
    int cmin = trail.minBefore(counter, position);
    int cmax = trail.maxBefore(counter, position);
    int w = fixedValue(trail, position);
    if (entailed) {
      if (w != Integer.MIN_VALUE
          && cmin == cmax
          && addCounted(trail, position, w, cmin, -1, out)
          && addRuledOut(trail, position, list.length - cmin, -1, out)) {
        trail.addBoundReaching(counter, position, true, cmin, out);
        trail.addBoundReaching(counter, position, false, cmin, out);
        citeValue(trail, position, w, out);
        return true;
      }
    } else {
      if (w != Integer.MIN_VALUE && addCounted(trail, position, w, cmax + 1, -1, out)) {
        trail.addBoundReaching(counter, position, false, cmax, out);
        citeValue(trail, position, w, out);
        return true;
      }
      out.truncate(mark);
      if (addRuledOut(trail, position, list.length - cmin + 1, -1, out)) {
        trail.addBoundReaching(counter, position, true, cmin, out);
        return true;
      }
    }
    out.truncate(mark);
    return false;
  }

  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    return explainEntailment(trail, trail.size(), false, out);
  }

  @Override
  public boolean explainNegated(AtomicTrail trail, int entry, EntryList out) {
    IntVar v = trail.variable(entry);
    if (v == value) {
      return explainNegatedValue(trail, entry, out);
    }
    if (v != counter) {
      return explainNegatedListVariable(trail, entry, out);
    }
    // the counter differs from the count once every variable is counted or ruled out
    if (trail.kind(entry) != AtomicTrail.NE) {
      return false;
    }
    int w = fixedValue(trail, entry);
    int c = trail.value(entry);
    int mark = out.size();
    if (w != Integer.MIN_VALUE
        && addCounted(trail, entry, w, c, -1, out)
        && addRuledOut(trail, entry, list.length - c, -1, out)) {
      citeValue(trail, entry, w, out);
      return true;
    }
    out.truncate(mark);
    return false;
  }

  // a counter of 0 needs an occurrence, and no list variable takes the atom's values
  private boolean explainNegatedValue(AtomicTrail trail, int entry, EntryList out) {
    if (trail.minBefore(counter, entry) == 0
        && trail.maxBefore(counter, entry) == 0
        && explainValueInList(trail, entry, out)) {
      trail.addBoundReaching(counter, entry, true, 0, out);
      trail.addBoundReaching(counter, entry, false, 0, out);
      return true;
    }
    return false;
  }

  // the last variable that may take the fixed value decides the count against the fixed counter:
  // it takes the value when as many others are counted as the counter, and loses it when one
  // fewer are, the others being ruled out
  private boolean explainNegatedListVariable(AtomicTrail trail, int entry, EntryList out) {
    int i = onlyPosition(trail.variable(entry));
    int w = fixedValue(trail, entry);
    int c = trail.minBefore(counter, entry);
    if (i < 0 || w == Integer.MIN_VALUE || c != trail.maxBefore(counter, entry)) {
      return false;
    }
    boolean removesW = removesOnly(trail, entry, w);
    if (!removesW && !keeps(trail, entry, w) || removesW && c < 1) {
      return false;
    }
    int others = removesW ? c - 1 : c;
    int mark = out.size();
    if (addCounted(trail, entry, w, others, i, out)
        && addRuledOut(trail, entry, list.length - 1 - others, i, out)) {
      if (removesW) {
        addStepOver(trail, entry, w, out);
      }
      trail.addBoundReaching(counter, entry, true, c, out);
      trail.addBoundReaching(counter, entry, false, c, out);
      citeValue(trail, entry, w, out);
      return true;
    }
    out.truncate(mark);
    return false;
  }

  // the position of x in the list when it occurs once and is neither the value nor the counter,
  // else -1
  private int onlyPosition(IntVar x) {
    int at = -1;
    for (int i = 0; i < list.length; i++) {
      if (list[i] == x) {
        if (at >= 0) {
          return -1;
        }
        at = i;
      }
    }
    return x == value || x == counter ? -1 : at;
  }

  // whether the entry's atom holds for its variable equal to w
  private static boolean keeps(AtomicTrail trail, int entry, int w) {
    int a = trail.value(entry);
    return switch (trail.kind(entry)) {
      case AtomicTrail.GE -> w >= a;
      case AtomicTrail.LE -> w <= a;
      default -> w != a;
    };
  }

  // a bound entry that removes only w steps over w and the holes behind it
  private static void addStepOver(AtomicTrail trail, int entry, int w, EntryList out) {
    int kind = trail.kind(entry);
    if (kind != AtomicTrail.NE) {
      boolean ge = kind == AtomicTrail.GE;
      trail.addBoundReaching(trail.variable(entry), entry, ge, w, out);
      trail.addSkippedHoles(entry, ge ? w + 1 : w - 1, out);
    }
  }

  @Override
  public boolean explainNegatedFailure(AtomicTrail trail, EntryList out) {
    return explainEntailment(trail, trail.size(), true, out);
  }

  // the value fixed before the position, or Integer.MIN_VALUE
  private int fixedValue(AtomicTrail trail, int position) {
    int w = trail.minBefore(value, position);
    return w == trail.maxBefore(value, position) ? w : Integer.MIN_VALUE;
  }

  private void citeValue(AtomicTrail trail, int position, int w, EntryList out) {
    trail.addBoundReaching(value, position, true, w, out);
    trail.addBoundReaching(value, position, false, w, out);
  }

  // cites k list variables other than skip fixed to w
  private boolean addCounted(
      AtomicTrail trail, int position, int w, int k, int skip, EntryList out) {
    int found = 0;
    for (int i = 0; i < list.length && found < k; i++) {
      IntVar x = list[i];
      if (i != skip
          && x != value
          && trail.minBefore(x, position) == w
          && trail.maxBefore(x, position) == w) {
        trail.addBoundReaching(x, position, true, w, out);
        trail.addBoundReaching(x, position, false, w, out);
        found++;
      }
    }
    return found >= k;
  }

  // cites k list variables other than skip whose domains miss the value's
  private boolean addRuledOut(AtomicTrail trail, int position, int k, int skip, EntryList out) {
    int found = 0;
    for (int i = 0; i < list.length && found < k; i++) {
      IntVar x = list[i];
      int mark = out.size();
      if (i != skip && x != value && x != counter) {
        if (disjoint(trail, x, position, out)) {
          found++;
        } else {
          out.truncate(mark);
        }
      }
    }
    return found >= k;
  }

  // cites why x and the value have no common value before the position
  private boolean disjoint(AtomicTrail trail, IntVar x, int position, EntryList out) {
    int xMin = trail.minBefore(x, position);
    int xMax = trail.maxBefore(x, position);
    int yMin = trail.minBefore(value, position);
    int yMax = trail.maxBefore(value, position);
    if (xMax < yMin) {
      trail.addBoundReaching(x, position, false, xMax, out);
      trail.addBoundReaching(value, position, true, xMax + 1L, out);
      return true;
    }
    if (yMax < xMin) {
      trail.addBoundReaching(value, position, false, yMax, out);
      trail.addBoundReaching(x, position, true, yMax + 1L, out);
      return true;
    }
    int lo = Math.max(xMin, yMin);
    int hi = Math.min(xMax, yMax);
    if ((long) hi - lo >= OVERLAP_WIDTH) {
      return false;
    }
    trail.addBoundReaching(xMin >= yMin ? x : value, position, true, lo, out);
    trail.addBoundReaching(xMax <= yMax ? x : value, position, false, hi, out);
    for (int a = lo; a <= hi; a++) {
      if (!trail.excludedBefore(x, a, position, out)
          && !trail.excludedBefore(value, a, position, out)) {
        return false;
      }
      if (a == hi) {
        break;
      }
    }
    return true;
  }

  // cites why x cannot take a before the position
  private static boolean excludes(AtomicTrail trail, IntVar x, int position, int a, EntryList out) {
    if (trail.minBefore(x, position) > a) {
      trail.addBoundReaching(x, position, true, a + 1L, out);
      return true;
    }
    if (trail.maxBefore(x, position) < a) {
      trail.addBoundReaching(x, position, false, a - 1L, out);
      return true;
    }
    return trail.excludedBefore(x, a, position, out);
  }

  // whether the entry removes w and nothing else that its variable had before it
  private static boolean removesOnly(AtomicTrail trail, int entry, int w) {
    if (trail.kind(entry) == AtomicTrail.NE) {
      return trail.value(entry) == w;
    }
    IntVar x = trail.variable(entry);
    int bound = trail.skippedBound(entry);
    return trail.kind(entry) == AtomicTrail.GE
        ? trail.minBefore(x, entry) == w && bound == w + 1
        : trail.maxBefore(x, entry) == w && bound == w - 1;
  }

  @Override
  public CountVar copy(VarMap map) {
    return new CountVar(map.get(list), map.get(counter), map.get(value));
  }

  @Override
  public long violation(ToIntFunction<IntVar> value) {
    return Math.abs(
        Violations.count(list, value.applyAsInt(this.value), value) - value.applyAsInt(counter));
  }
}
