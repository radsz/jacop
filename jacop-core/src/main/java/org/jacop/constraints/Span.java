/*
 * Span.java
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

import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.Copyable;
import org.jacop.api.VarMap;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;

/**
 * Span constraint over optional intervals (MiniZinc {@code span}, CP Optimizer {@code span}): the
 * master interval (p0, s0, d0) is present if and only if at least one of the optional intervals
 * (p[i], s[i], d[i]) is, and then it starts at the earliest start and ends (s0 + d0) at the latest
 * end (s[i] + d[i]) of the present intervals. An absent master has duration 0.
 *
 * <p>Pruning, on bounds: presence of the master from the presences; while the master is present, s0
 * lies between the least start of the candidates and the least latest start of the present
 * intervals, and its end between the greatest earliest end of the present intervals and the
 * greatest end of the candidates; a present interval starts no earlier than s0 and ends no later
 * than the end of the master; a candidate that could not do so is made absent; when only one
 * candidate can give the master its start (or end), it is made present and its bounds follow. The
 * conditional reasoning is that of Laborie and Rogerie (FLAIRS 2008).
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class Span extends AbstractOptionalIntervals implements Copyable<Span>, Explainable {

  static final AtomicInteger idNumber = new AtomicInteger(0);

  /**
   * It constructs a span constraint.
   *
   * @param p0 presence of the master interval (0/1).
   * @param s0 start of the master interval.
   * @param d0 duration of the master interval.
   * @param p presences of the optional intervals (0/1).
   * @param s starts of the optional intervals.
   * @param d durations of the optional intervals.
   */
  public Span(IntVar p0, IntVar s0, IntVar d0, IntVar[] p, IntVar[] s, IntVar[] d) {
    super(p0, s0, d0, p, s, d, "Span");
    this.numberId = idNumber.incrementAndGet();
    Set<IntVar> seen = Collections.newSetFromMap(new IdentityHashMap<>());
    boolean repeated = !seen.add(s0) | !seen.add(d0);
    for (int i = 0; i < n; i++) {
      repeated |= !seen.add(s[i]) | !seen.add(d[i]);
    }
    differences = repeated ? new DifferenceBounds() : null;
    repeats = new boolean[n];
    for (int i = 0; i < n; i++) {
      IntVar[] vars = {s0, d0, s[i], d[i]};
      for (int a = 0; a < vars.length; a++) {
        for (int b = a + 1; b < vars.length; b++) {
          repeats[i] |= vars[a] == vars[b];
        }
      }
    }
  }

  /**
   * The passes of consistency between two bounds of the relations of the present intervals as
   * difference constraints (see jump), over intervals and a master that share a variable.
   */
  private static final int REPEATED_PASSES = 64;

  /**
   * The relations of the intervals to the master as difference constraints, when a variable is
   * shared, or null. The relations of two intervals sharing one, as the start of one and the
   * duration of the other, can still move a bound by a few values per pass round a cycle that
   * contradicts itself (with negative durations): span(true, v1, 0, [true, true], [v0, 2], [v0,
   * v0]) has v1 &lt;= v0 and v0 + 2 &lt;= v1, and took 4 * 10^8 / 2 passes to fail.
   */
  private final DifferenceBounds differences;

  // the only interval that can start the master, and the only one that can end it, found in this
  // call of consistency, or -1: they stay the only ones as the domains shrink
  private int onlyStarter;

  private int onlyEnder;

  /**
   * Whether the start or the duration of interval i is a variable of the master's start and
   * duration, or its start is its duration. Its relations to the master are then bounded over the
   * distinct variables: each pruning of a bound by a relation whose sides share a variable gains a
   * few values only, so the fixpoint took one pass per few values over a wide domain.
   */
  private final boolean[] repeats;

  // the terms of the relation maxOf and minOf bound, a repeated variable once with its coefficients
  private final IntVar[] terms = new IntVar[4];

  private final int[] coefficients = new int[4];

  /** The largest value of the sum of the terms, as set by relation. */
  private long maxOf() {
    return boundOf(true);
  }

  /** The smallest value of the sum of the terms, as set by relation. */
  private long minOf() {
    return boundOf(false);
  }

  private long boundOf(boolean max) {
    long sum = 0;
    for (int k = 0; k < terms.length; k++) {
      long c = coefficient(k);
      if (c != 0) {
        sum += c * (c > 0 == max ? terms[k].max() : terms[k].min());
      }
    }
    return sum;
  }

  // the coefficient of the variable of term k summed over its terms, 0 if an earlier term has it
  private long coefficient(int k) {
    for (int j = 0; j < k; j++) {
      if (terms[j] == terms[k]) {
        return 0;
      }
    }
    long c = 0;
    for (int j = k; j < terms.length; j++) {
      if (terms[j] == terms[k]) {
        c += coefficients[j];
      }
    }
    return c;
  }

  // sets the terms to a + b - c - e, each coefficient 0 for a null variable
  private void relation(IntVar a, IntVar b, IntVar c, IntVar e) {
    terms[0] = a;
    terms[1] = b;
    terms[2] = c;
    terms[3] = e;
    coefficients[0] = 1;
    coefficients[1] = b == null ? 0 : 1;
    coefficients[2] = -1;
    coefficients[3] = e == null ? 0 : -1;
    if (b == null) {
      terms[1] = a;
    }
    if (e == null) {
      terms[3] = c;
    }
  }

  /**
   * The master is made present once its duration cannot be 0, a hole, so its duration wakes the
   * constraint on any change; the other variables only on their bounds.
   */
  @Override
  public int getConsistencyPruningEvent(Var v) {
    Integer event = getConsistencyPruningEventFromMap(v);
    if (event != null) {
      return event;
    }
    return v == d0 ? IntDomain.ANY : getDefaultConsistencyPruningEvent();
  }

  @Override
  public void consistency(Store store) {
    onlyStarter = -1;
    onlyEnder = -1;
    int passes = 0;
    do {
      store.propagationHasOccurred = false;
      if (differences != null && ++passes % REPEATED_PASSES == 0) {
        jump(store);
      }
      countPresences();
      if (presencesDecide(store) || dropOutsiders(store)) {
        continue;
      }
      masterWindow();
      if (p0.min() == 0) {
        optionalMaster(store);
      } else {
        presentMaster(store);
      }
    } while (store.propagationHasOccurred);
  }

  /**
   * Bounds the variables by the relations of the present intervals to the master that are
   * difference constraints once the fixed variables are constants (start no earlier, end no later,
   * last no longer), in one step: the shortest paths give the bounds that passes would reach, a
   * negative cycle fails, and a candidate whose relations close one is absent.
   */
  private void jump(Store store) {
    differences.clear();
    for (int i = 0; i < n; i++) {
      if (p[i].min() == 1) {
        addDifferences(i);
      }
    }
    if (p0.min() == 1) {
      addOnlyStarterAndEnder();
    }
    long[] highest = differences.bounds(false);
    long[] lowest = differences.bounds(true);
    if (highest == null || lowest == null) {
      throw Store.failException;
    }
    List<IntVar> vars = differences.vars();
    for (int k = 0; k < vars.size(); k++) {
      restrict(store, vars.get(k), -lowest[k], highest[k]);
    }
    int mark = differences.mark();
    for (int i = 0; i < n; i++) {
      if (p[i].min() == 0 && p[i].max() == 1 && firstWithPresence(i)) {
        addPresentWith(i);
        if (differences.bounds(false) == null) {
          fix(store, p[i], 0);
        }
        differences.drop(mark);
      }
    }
  }

  // the only interval that can start the present master starts it, and the only one that can end
  // it ends it
  private void addOnlyStarterAndEnder() {
    if (onlyStarter >= 0) {
      relation(s0, null, s[onlyStarter], null);
      addDifference();
    }
    if (onlyEnder >= 0) {
      relation(s[onlyEnder], d[onlyEnder], s0, d0);
      addDifference();
    }
  }

  // the relations of the candidates with the presence of candidate i, which are present together
  private void addPresentWith(int i) {
    for (int j = i; j < n; j++) {
      if (p[j] == p[i]) {
        addDifferences(j);
      }
    }
  }

  // whether no interval before i has the presence of i
  private boolean firstWithPresence(int i) {
    for (int j = 0; j < i; j++) {
      if (p[j] == p[i]) {
        return false;
      }
    }
    return true;
  }

  // the relations of interval i to the master that are difference constraints
  private void addDifferences(int i) {
    relation(s[i], null, s0, null);
    addDifference();
    relation(s0, d0, s[i], d[i]);
    addDifference();
    relation(d0, null, d[i], null);
    addDifference();
  }

  // the variable of the terms with coefficient c that is not fixed, null if none, or the terms
  // itself (an array, not a variable) if another variable that is not fixed has a coefficient
  // other than 1 and -1 or a second variable has c
  private Object loneTerm(long c) {
    Object found = null;
    for (int k = 0; k < terms.length; k++) {
      long ck = coefficient(k);
      if (ck == 0 || terms[k].singleton()) {
        continue;
      }
      if (ck == c && found == null) {
        found = terms[k];
      } else if (ck == c || ck != -c) {
        return terms;
      }
    }
    return found;
  }

  // the relation of the terms, sum &gt;= 0, if it is y - x &lt;= w or a bound once the fixed
  // variables are constants and a repeated variable is counted once
  private void addDifference() {
    Object plus = loneTerm(1);
    Object minus = loneTerm(-1);
    if (plus == terms || minus == terms || plus == null && minus == null) {
      return;
    }
    long constant = 0;
    for (int k = 0; k < terms.length; k++) {
      long c = coefficient(k);
      if (c != 0 && terms[k].singleton()) {
        constant += c * terms[k].value();
      }
    }
    // plus - minus + constant >= 0, so minus - plus <= constant
    int x = plus == null ? DifferenceBounds.ZERO : differences.node((IntVar) plus);
    int y = minus == null ? DifferenceBounds.ZERO : differences.node((IntVar) minus);
    differences.atMost(y, x, constant);
  }

  // the state of a pass of consistency: the intervals present and those not absent (candidates),
  // with the last candidate, then the bounds of the master's start and end as if it were present
  private int ones;
  private int candidates;
  private int candidate;
  private long startLo;
  private long startHi;
  private long endLo;
  private long endHi;

  private void countPresences() {
    ones = 0;
    candidates = 0;
    candidate = -1;
    for (int i = 0; i < n; i++) {
      if (p[i].min() == 1) {
        ones++;
      }
      if (p[i].max() == 1) {
        candidates++;
        candidate = i;
      }
    }
  }

  // the presences of the master and of its only candidate; true when the pass ends here
  private boolean presencesDecide(Store store) {
    if (ones > 0) {
      fix(store, p0, 1);
    }
    if (candidates == 0) {
      fix(store, p0, 0);
    }
    if (p0.max() == 0) {
      for (int i = 0; i < n; i++) {
        fix(store, p[i], 0);
      }
      restrict(store, d0, 0, 0);
      return true;
    }
    if (p0.min() == 1 && candidates == 1 && ones == 0) {
      fix(store, p[candidate], 1);
      return true;
    }
    return false;
  }

  // a candidate is made absent if, present, it would start before the master, end after it or
  // last longer than it; true when one was
  private boolean dropOutsiders(Store store) {
    long masterEndHi = (long) s0.max() + d0.max();
    for (int i = 0; i < n; i++) {
      if (p[i].max() == 0) {
        continue;
      }
      boolean outside;
      if (repeats[i]) {
        outside = !fitsRepeated(i);
      } else {
        outside =
            p[i].min() == 0
                && (s[i].max() < s0.min()
                    || (long) s[i].min() + d[i].min() > masterEndHi
                    || d[i].min() > d0.max());
      }
      if (outside) {
        fix(store, p[i], 0);
      }
    }
    return store.propagationHasOccurred;
  }

  // whether interval i, whose variables repeat, can start no earlier than the master, end no later
  // and last no longer; a present one that cannot makes the pass fail
  private boolean fitsRepeated(int i) {
    relation(s[i], null, s0, null);
    if (maxOf() < 0) {
      return false;
    }
    relation(s0, d0, s[i], d[i]);
    if (maxOf() < 0) {
      return false;
    }
    relation(d0, null, d[i], null);
    return maxOf() >= 0;
  }

  /**
   * Whether candidate i can end the master, s[i] + d[i] = s0 + d0, as far as its start and duration
   * tell with its repeated variables counted once: one that starts with the master (its start is
   * s0) ends it only if it can last as long. Its latest end, s0.max() + d[i].max(), could bound the
   * master's end otherwise, and s0 &lt;= that end - d0.min() lowered s0 by d0.min() - d[i].max()
   * per pass, one value at a time.
   */
  private boolean canEnd(int i) {
    if (!repeats[i]) {
      return true;
    }
    relation(s[i], d[i], s0, d0);
    return maxOf() >= 0;
  }

  /** Whether candidate i can start the master, s[i] = s0, with its repeats counted once. */
  private boolean canStart(int i) {
    if (!repeats[i]) {
      return true;
    }
    relation(s[i], null, s0, null);
    return minOf() <= 0;
  }

  // the bounds of the master's start and end as if it were present
  private void masterWindow() {
    startLo = Long.MAX_VALUE;
    startHi = ones > 0 ? Long.MAX_VALUE : Long.MIN_VALUE;
    endLo = ones > 0 ? Long.MIN_VALUE : Long.MAX_VALUE;
    endHi = Long.MIN_VALUE;
    for (int i = 0; i < n; i++) {
      if (p[i].max() == 1) {
        widenWindow(i, canStart(i), canEnd(i));
      }
    }
    startLo = Math.max(startLo, s0.min());
    startHi = Math.min(startHi, s0.max());
    endLo = Math.max(endLo, (long) s0.min() + d0.min());
    endHi = Math.min(endHi, (long) s0.max() + d0.max());
  }

  // the window of the master with candidate i, which can start it or end it, or neither
  private void widenWindow(int i, boolean starts, boolean ends) {
    long earliestEnd = (long) s[i].min() + d[i].min();
    if (starts) {
      startLo = Math.min(startLo, s[i].min());
    }
    if (ends) {
      endHi = Math.max(endHi, (long) s[i].max() + d[i].max());
    }
    if (p[i].min() == 1 && ones > 0) {
      startHi = Math.min(startHi, s[i].max());
      endLo = Math.max(endLo, earliestEnd);
    } else if (ones == 0) {
      if (starts) {
        startHi = Math.max(startHi, s[i].max());
      }
      if (ends) {
        endLo = Math.min(endLo, earliestEnd);
      }
    }
  }

  // the master may still be absent: only its presence and its duration (0 when absent)
  private void optionalMaster(Store store) {
    if (startLo > startHi || endLo > endHi) {
      fix(store, p0, 0);
      return;
    }
    restrict(store, d0, Math.min(0, endLo - startHi), Math.max(0, endHi - startLo));
    if (!d0.domain.contains(0)) {
      fix(store, p0, 1);
    }
  }

  private void presentMaster(Store store) {
    restrict(store, s0, startLo, startHi);
    // s0 + d0 within [endLo, endHi]
    // a present interval starts no earlier than the master and ends no later, so it is no longer
    long longest = endLo - s0.max();
    for (int i = 0; i < n; i++) {
      if (p[i].min() == 1) {
        longest = Math.max(longest, d[i].min());
      }
    }
    restrict(store, d0, longest, endHi - s0.min());
    restrict(store, s0, endLo - d0.max(), endHi - d0.min());
    long startMin = s0.min();
    long startMax = s0.max();
    long endMin = Math.max(endLo, startMin + d0.min());
    long endMax = Math.min(endHi, startMax + d0.max());
    withinMaster(store, startMin, startMax, endMin, endMax);
  }

  // present intervals lie within the master; count who can give it its start and its end
  private void withinMaster(Store store, long startMin, long startMax, long endMin, long endMax) {
    int starters = 0;
    int starter = -1;
    int enders = 0;
    int ender = -1;
    for (int i = 0; i < n; i++) {
      if (p[i].max() == 0) {
        continue;
      }
      if (p[i].min() == 1) {
        restrict(store, s[i], startMin, endMax - d[i].min());
        restrict(store, d[i], d[i].min(), endMax - s[i].min());
      }
      if (s[i].min() <= startMax && canStart(i)) {
        starters++;
        starter = i;
      }
      if (canEnd(i) && (long) s[i].max() + d[i].max() >= endMin) {
        enders++;
        ender = i;
      }
    }
    if (starters == 0 || enders == 0) {
      throw Store.failException;
    }
    onlyStarterOrEnder(
        store,
        starters == 1 ? starter : -1,
        enders == 1 ? ender : -1,
        new long[] {startMin, startMax, endMin, endMax});
  }

  // the only possible first interval (starter, or -1) and the only possible last one (ender, or
  // -1) are present and give the master its start and its end, within the bounds of the master's
  // start and end: start min and max, end min and max
  private void onlyStarterOrEnder(Store store, int starter, int ender, long[] window) {
    if (starter >= 0) {
      onlyStarter = starter;
    }
    if (ender >= 0) {
      onlyEnder = ender;
    }
    if (starter >= 0) {
      fix(store, p[starter], 1);
      restrict(store, s[starter], window[0], window[1]);
    }
    if (ender >= 0) {
      fix(store, p[ender], 1);
      restrict(store, s[ender], window[2] - d[ender].max(), window[3] - d[ender].min());
      restrict(store, d[ender], window[2] - s[ender].max(), window[3] - s[ender].min());
    }
    if (starter >= 0) {
      // the master starts with its only possible first interval
      restrict(store, s0, s[starter].min(), s[starter].max());
    }
    if (starter >= 0 && starter == ender) {
      // one interval gives both the start and the end: it is the master
      restrict(store, d0, d[starter].min(), d[starter].max());
      restrict(store, d[starter], d0.min(), d0.max());
    }
  }

  /**
   * Explains an atom by the rule of span that gives it, from the bounds just before it: the
   * presences that fix the master's presence and the others', a candidate that would lie outside
   * the master, the master's start and duration from the starts and ends of the intervals, and the
   * bounds of a present interval from the master. Each reason is checked to imply the atom; other
   * atoms (the master's start through its end, a single possible first or last interval) are left
   * to the generic reason.
   */
  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    IntVar y = trail.variable(entry);
    if (explainPresences(trail, entry, y, out)) {
      return true;
    }
    int mark = out.size();
    if (y == s0 && explainMasterStart(trail, entry, out)) {
      return true;
    }
    out.truncate(mark);
    if (y == d0 && explainMasterDuration(trail, entry, out)) {
      return true;
    }
    out.truncate(mark);
    for (int i = 0; i < n; i++) {
      if ((y == s[i] || y == d[i]) && explainWithinMaster(trail, entry, i, y == s[i], out)) {
        return true;
      }
      out.truncate(mark);
    }
    return false;
  }

  /** Explains a failure of a present master whose intervals are all absent. */
  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    return explainNoCandidate(trail, trail.size(), out);
  }

  // the master may be present: interval i would start before it or end after it
  @Override
  boolean explainAbsence(AtomicTrail trail, int entry, int i, EntryList out) {
    int startMax = trail.maxBefore(s[i], entry);
    if (startMax < trail.minBefore(s0, entry)) {
      trail.addUpperBound(s[i], entry, out);
      trail.addBoundReaching(s0, entry, true, (long) startMax + 1, out);
      return true;
    }
    long earliestEnd = (long) trail.minBefore(s[i], entry) + trail.minBefore(d[i], entry);
    if (earliestEnd > (long) trail.maxBefore(s0, entry) + trail.maxBefore(d0, entry)) {
      trail.addLowerBound(s[i], entry, out);
      trail.addLowerBound(d[i], entry, out);
      trail.addUpperBound(s0, entry, out);
      trail.addUpperBound(d0, entry, out);
      return true;
    }
    int durationMin = trail.minBefore(d[i], entry);
    if (durationMin > trail.maxBefore(d0, entry)) {
      // it would last longer than the master
      trail.addLowerBound(d[i], entry, out);
      trail.addBoundReaching(d0, entry, false, (long) durationMin - 1, out);
      return true;
    }
    return false;
  }

  private boolean explainMasterStart(AtomicTrail trail, int entry, EntryList out) {
    int kind = trail.kind(entry);
    int v = trail.value(entry);
    if (kind == AtomicTrail.NE) {
      return false;
    }
    boolean lower = kind == AtomicTrail.GE;
    if (!lower) {
      // the master starts no later than a present interval
      for (int i = 0; i < n; i++) {
        if (presentBefore(trail, p[i], entry) && trail.maxBefore(s[i], entry) <= v) {
          trail.addLowerBound(p[i], entry, out);
          trail.addBoundReaching(s[i], entry, false, v, out);
          return true;
        }
      }
    }
    // a present master starts at the start of one of the possible intervals
    if (!presentBefore(trail, p0, entry)) {
      return false;
    }
    trail.addLowerBound(p0, entry, out);
    return candidatesReach(trail, entry, s, lower, v, out);
  }

  // every interval not absent has its bound reaching v; adds those bounds and the absences
  private boolean candidatesReach(
      AtomicTrail trail, int entry, IntVar[] x, boolean lower, int v, EntryList out) {
    for (int i = 0; i < n; i++) {
      if (absentBefore(trail, p[i], entry)) {
        trail.addUpperBound(p[i], entry, out);
      } else if (lower ? trail.minBefore(x[i], entry) >= v : trail.maxBefore(x[i], entry) <= v) {
        trail.addBoundReaching(x[i], entry, lower, v, out);
      } else {
        return false;
      }
    }
    return true;
  }

  private boolean explainMasterDuration(AtomicTrail trail, int entry, EntryList out) {
    int kind = trail.kind(entry);
    int v = trail.value(entry);
    if (absentBefore(trail, p0, entry)) {
      // the duration of an absent master is 0
      boolean zeroHolds =
          kind == AtomicTrail.GE ? v <= 0 : kind == AtomicTrail.LE ? v >= 0 : v != 0;
      if (zeroHolds) {
        trail.addUpperBound(p0, entry, out);
      }
      return zeroHolds;
    }
    if (kind == AtomicTrail.NE || !presentBefore(trail, p0, entry)) {
      return false;
    }
    long startMin = trail.minBefore(s0, entry);
    long startMax = trail.maxBefore(s0, entry);
    if (kind == AtomicTrail.LE) {
      // the master ends by the latest end of its possible intervals
      long endHi = Long.MIN_VALUE;
      for (int i = 0; i < n; i++) {
        if (!absentBefore(trail, p[i], entry)) {
          endHi =
              Math.max(endHi, (long) trail.maxBefore(s[i], entry) + trail.maxBefore(d[i], entry));
        }
      }
      if (endHi - startMin > v) {
        return false;
      }
      trail.addLowerBound(p0, entry, out);
      trail.addLowerBound(s0, entry, out);
      for (int i = 0; i < n; i++) {
        if (absentBefore(trail, p[i], entry)) {
          trail.addUpperBound(p[i], entry, out);
        } else {
          trail.addUpperBound(s[i], entry, out);
          trail.addUpperBound(d[i], entry, out);
        }
      }
      return true;
    }
    // the master ends no earlier than a present interval
    for (int i = 0; i < n; i++) {
      if (presentBefore(trail, p[i], entry)
          && (long) trail.minBefore(s[i], entry) + trail.minBefore(d[i], entry) - startMax >= v) {
        trail.addLowerBound(p[i], entry, out);
        trail.addLowerBound(s[i], entry, out);
        trail.addLowerBound(d[i], entry, out);
        trail.addUpperBound(s0, entry, out);
        return true;
      }
    }
    // the master lasts at least as long as a present interval
    for (int i = 0; i < n; i++) {
      if (presentBefore(trail, p[i], entry) && trail.minBefore(d[i], entry) >= v) {
        trail.addLowerBound(p[i], entry, out);
        trail.addBoundReaching(d[i], entry, true, v, out);
        return true;
      }
    }
    return false;
  }

  private boolean explainWithinMaster(
      AtomicTrail trail, int entry, int i, boolean start, EntryList out) {
    int kind = trail.kind(entry);
    int v = trail.value(entry);
    if (kind == AtomicTrail.NE || !presentBefore(trail, p[i], entry)) {
      return false;
    }
    long masterEnd = (long) trail.maxBefore(s0, entry) + trail.maxBefore(d0, entry);
    if (kind == AtomicTrail.GE) {
      // a present interval starts no earlier than the master
      if (!start || trail.minBefore(s0, entry) < v) {
        return false;
      }
      trail.addLowerBound(p[i], entry, out);
      trail.addBoundReaching(s0, entry, true, v, out);
      return true;
    }
    // and ends no later than it
    IntVar other = start ? d[i] : s[i];
    if (masterEnd - trail.minBefore(other, entry) > v) {
      return false;
    }
    trail.addLowerBound(p[i], entry, out);
    trail.addUpperBound(s0, entry, out);
    trail.addUpperBound(d0, entry, out);
    trail.addLowerBound(other, entry, out);
    return true;
  }

  @Override
  boolean holds() {
    long start = Long.MAX_VALUE;
    long end = Long.MIN_VALUE;
    boolean any = false;
    for (int i = 0; i < n; i++) {
      if (p[i].value() == 1) {
        any = true;
        start = Math.min(start, s[i].value());
        end = Math.max(end, (long) s[i].value() + d[i].value());
      }
    }
    if (!any) {
      return p0.value() == 0 && d0.value() == 0;
    }
    return p0.value() == 1 && s0.value() == start && (long) s0.value() + d0.value() == end;
  }

  @Override
  public String toString() {
    return describe("Span");
  }

  @Override
  public Span copy(VarMap map) {
    return new Span(map.get(p0), map.get(s0), map.get(d0), map.get(p), map.get(s), map.get(d));
  }
}
