/*
 * LazyBitSetDomainTest.java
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

package org.jacop.core;

import static org.assertj.core.api.Assertions.assertThat;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import java.util.function.Supplier;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.XneqC;
import org.jacop.constraints.XplusYeqC;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.ValueSource;

/**
 * Compares variables with a lazy domain (a lazy bit set or a lazy interval domain) against the same
 * variables with interval domains under random pruning, new levels and backtracking: values,
 * events, stamps, previous domains and constraint lists must be the same after every step. Several
 * variables share a store, so their entries are interleaved on the store's domain trail.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class LazyBitSetDomainTest {

  /** The ways a lazy domain keeps its holes. */
  enum Kind {
    BITS,
    INTERVALS;

    final int id = IntDomain.LAZY_BIT_SET_DOMAIN_ID;

    IntDomain create(int lo, int hi) {
      return new LazyBitSetDomain(lo, hi, this == INTERVALS);
    }

    /** A lazy domain of this kind with the values of d, with holes when d has them. */
    IntDomain of(IntervalDomain d) {
      IntDomain result = create(d.min(), d.max());
      result.setDomain(d);
      return result;
    }
  }

  /** The values of a lazy domain as an interval domain. */
  static IntervalDomain values(IntDomain d) {
    return ((LazyBitSetDomain) d).toIntervalDomain();
  }

  static boolean isLazy(IntDomain d) {
    return d instanceof LazyBitSetDomain;
  }

  /** A variable that records the events it reports. */
  static final class RecordingVar extends IntVar {
    final List<Integer> events = new ArrayList<>();

    RecordingVar(Store store, String name, IntDomain dom) {
      super(store, name, dom);
    }

    @Override
    public void domainHasChanged(int event) {
      events.add(event);
      super.domainHasChanged(event);
    }
  }

  /**
   * One side of the comparison: a store and its variables, each with its own constraints. A step
   * works on the variable x, which is one of xs.
   */
  static final class Side {
    final Store store = new Store();
    final RecordingVar[] xs;
    final Constraint[][] constraints;
    final Constraint[][] searchConstraints;
    RecordingVar x;

    Side(IntDomain... doms) {
      xs = new RecordingVar[doms.length];
      constraints = new Constraint[doms.length][6];
      searchConstraints = new Constraint[doms.length][6];
      for (int k = 0; k < doms.length; k++) {
        xs[k] = new RecordingVar(store, "x" + k, doms[k]);
        for (int i = 0; i < 6; i++) {
          constraints[k][i] = new XneqC(xs[k], 1000 + i);
          searchConstraints[k][i] = new XneqC(xs[k], 2000 + i);
        }
      }
      x = xs[0];
    }

    int current() {
      for (int k = 0; k < xs.length; k++) {
        if (xs[k] == x) {
          return k;
        }
      }
      throw new IllegalStateException();
    }
  }

  private interface Step {
    void apply(Side side);
  }

  @ParameterizedTest
  @EnumSource(Kind.class)
  void randomPruningMatchesIntervalDomain(Kind kind) {
    Random random = new Random(7);
    for (int run = 0; run < 1000; run++) {
      int vars = 1 + run % 3;
      IntDomain[] referenceDomains = new IntDomain[vars];
      IntDomain[] lazyDomains = new IntDomain[vars];
      for (int k = 0; k < vars; k++) {
        int lo = random.nextInt(200) - 100;
        int hi = lo + 64 + random.nextInt(run % 3 == 0 ? 300 : 80);
        referenceDomains[k] = new IntervalDomain(lo, hi);
        lazyDomains[k] = kind.create(lo, hi);
      }
      Side reference = new Side(referenceDomains);
      Side lazy = new Side(lazyDomains);
      int level = 0;
      for (int step = 0; step < 60 * vars; step++) {
        int k = random.nextInt(vars);
        reference.x = reference.xs[k];
        lazy.x = lazy.xs[k];
        int action = random.nextInt(20);
        String context = "run " + run + " step " + step + " level " + level;
        if (action < 4) {
          level++;
          reference.store.setLevel(level);
          lazy.store.setLevel(level);
          continue;
        }
        if (action < 7 && level > 0) {
          backtrack(reference, level);
          backtrack(lazy, level);
          level--;
          compareAll(reference, lazy, level, kind, context + " after backtracking");
          continue;
        }
        Step pruning = randomStep(random, reference.x.domain, kind);
        context += " x" + k + " " + pruning;
        boolean referenceFailed = apply(reference, pruning);
        boolean lazyFailed = apply(lazy, pruning);
        assertThat(lazyFailed).as(context + " failure").isEqualTo(referenceFailed);
        assertThat(lazy.x.events).as(context + " events").isEqualTo(reference.x.events);
        reference.x.events.clear();
        lazy.x.events.clear();
        if (referenceFailed) {
          if (level == 0) {
            break;
          }
          backtrack(reference, level);
          backtrack(lazy, level);
          level--;
          compareAll(reference, lazy, level, kind, context + " after failure");
        } else {
          compareAll(reference, lazy, level, kind, context);
        }
      }
    }
  }

  /**
   * Probes a domain whose holes are kept as intervals the way a time table does, in increasing
   * order over and over, and also backwards, at random and after removals that shrink the intervals
   * below the index found last: contains, next and previous values and the removals must agree with
   * an interval domain however the last found interval is out of date.
   */
  @Test
  void probesOverIntervalHolesAgreeInAnyOrder() {
    Random random = new Random(11);
    for (int run = 0; run < 60; run++) {
      int lo = random.nextInt(1000);
      int hi = lo + LazyBitSetDomain.MAX_SPAN + random.nextInt(5000);
      Store store = new Store();
      IntVar lazy = new IntVar(store, "l", new LazyBitSetDomain(lo, hi, true));
      IntVar plain = new IntVar(store, "p", new IntervalDomain(lo, hi));
      for (int step = 0; step < 200; step++) {
        store.setLevel(store.level + 1);
        int a = lo + random.nextInt(hi - lo + 1);
        int b = Math.min(hi, a + random.nextInt(random.nextBoolean() ? 3 : 400));
        boolean failed = false;
        try {
          lazy.domain.inComplement(store.level, lazy, a, b);
        } catch (FailException e) {
          failed = true;
        }
        if (failed) {
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
          continue;
        }
        plain.domain.inComplement(store.level, plain, a, b);
        assertThat(lazy.domain.toString())
            .as("run %d step %d", run, step)
            .isEqualTo(plain.domain.toString());
        int order = random.nextInt(3);
        int probes = 300;
        for (int k = 0; k < probes; k++) {
          int v =
              switch (order) {
                case 0 -> lo - 2 + (int) ((long) k * (hi - lo + 4) / probes);
                case 1 -> hi + 2 - (int) ((long) k * (hi - lo + 4) / probes);
                default -> lo - 2 + random.nextInt(hi - lo + 5);
              };
          String at = "run " + run + " step " + step + " value " + v;
          assertThat(lazy.domain.contains(v)).as(at).isEqualTo(plain.domain.contains(v));
          assertThat(lazy.domain.nextValue(v)).as(at).isEqualTo(plain.domain.nextValue(v));
          assertThat(lazy.domain.previousValue(v)).as(at).isEqualTo(plain.domain.previousValue(v));
        }
        if (random.nextInt(4) == 0) {
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
          assertThat(lazy.domain.toString())
              .as("run %d step %d undone", run, step)
              .isEqualTo(plain.domain.toString());
        }
      }
    }
  }

  @Test
  void manyHolesAreRemovedInOnePass() {
    // a domain kept as intervals with many holes removes a domain of many intervals in one merge
    // instead of one interval at a time; the values, events and backtracking stay those of an
    // interval domain
    Random random = new Random(13);
    for (int run = 0; run < 300; run++) {
      int lo = random.nextInt(2000) - 1000;
      int hi = lo + 200 + random.nextInt(2000);
      Side reference = new Side(new IntervalDomain(lo, hi));
      Side lazy = new Side(Kind.INTERVALS.create(lo, hi));
      int level = 0;
      for (int step = 0; step < 40; step++) {
        String context = "run " + run + " step " + step + " level " + level;
        int action = random.nextInt(10);
        if (action < 2) {
          level++;
          reference.store.setLevel(level);
          lazy.store.setLevel(level);
          continue;
        }
        if (action < 4 && level > 0) {
          backtrack(reference, level);
          backtrack(lazy, level);
          level--;
          compareAll(reference, lazy, level, Kind.INTERVALS, context + " after backtracking");
          continue;
        }
        IntDomain current = reference.x.domain;
        IntervalDomain d = fineDomain(random, current.min() - 3, current.max() + 3);
        int shift = random.nextInt(7) - 3;
        Step pruning =
            switch (action % 3) {
              case 0 ->
                  named(
                      "inComplement " + d,
                      x -> x.x.domain.inComplement(x.store.level, x.x, (IntDomain) d));
              case 1 -> named("in " + d, x -> x.x.domain.in(x.store.level, x.x, d));
              default ->
                  named(
                      "inShift " + shift + " " + d,
                      x -> x.x.domain.inShift(x.store.level, x.x, d, shift));
            };
        context += " " + pruning;
        boolean referenceFailed = apply(reference, pruning);
        boolean lazyFailed = apply(lazy, pruning);
        assertThat(lazyFailed).as(context + " failure").isEqualTo(referenceFailed);
        assertThat(lazy.x.events).as(context + " events").isEqualTo(reference.x.events);
        reference.x.events.clear();
        lazy.x.events.clear();
        if (referenceFailed) {
          if (level == 0) {
            break;
          }
          backtrack(reference, level);
          backtrack(lazy, level);
          level--;
          compareAll(reference, lazy, level, Kind.INTERVALS, context + " after failure");
        } else {
          compareAll(reference, lazy, level, Kind.INTERVALS, context);
        }
      }
    }
  }

  /** A domain of many short intervals with short gaps between lo and hi. */
  private static IntervalDomain fineDomain(Random random, int lo, int hi) {
    IntervalDomain d = new IntervalDomain();
    int dense = 1 + random.nextInt(8);
    int v = lo + random.nextInt(3);
    while (v <= hi) {
      int end = Math.min(hi, v + random.nextInt(dense * 4));
      d.unionAdapt(v, end);
      v = end + 2 + random.nextInt(dense);
    }
    if (d.isEmpty()) {
      d.unionAdapt(lo, lo);
    }
    return d;
  }

  @ParameterizedTest
  @EnumSource(Kind.class)
  void solutionsRecordedDuringSearchKeepTheirValues(Kind kind) {
    // a solution listener records the domain objects of the variables; a lazy domain object
    // changes afterwards, so the recorded solution must not be that object
    Store store = new Store();
    IntVar x = new IntVar(store, "x", kind.create(0, 100));
    IntVar y = new IntVar(store, "y", kind.create(0, 100));
    store.impose(new XplusYeqC(x, y, 90));
    store.impose(new XneqC(x, 50));
    org.jacop.search.DepthFirstSearch<IntVar> search = new org.jacop.search.DepthFirstSearch<>();
    org.jacop.search.SelectChoicePoint<IntVar> select =
        new org.jacop.search.SimpleSelect<>(
            new IntVar[] {x, y}, null, new org.jacop.search.IndomainMax<>());
    search.setPrintInfo(false);
    search.getSolutionListener().recordSolutions(true);
    // minimizing y explores all solutions and then assigns the recorded best one
    assertThat(search.labeling(store, select, y)).isTrue();
    assertThat(x.dom().toString()).isEqualTo("90");
    assertThat(y.dom().toString()).isEqualTo("0");
  }

  /** The result of a domain operation, or the exception it throws, as a string. */
  private static String outcome(Supplier<IntDomain> operation) {
    try {
      return operation.get().toString();
    } catch (IllegalArgumentException | IndexOutOfBoundsException e) {
      // SmallDenseDomain.union of values spanning more than 64 fails, either way
      return e.getClass().getName();
    }
  }

  @ParameterizedTest
  @EnumSource(Kind.class)
  void otherDomainsTreatItAsTheSameValues(Kind kind) {
    Random random = new Random(11);
    for (int run = 0; run < 3000; run++) {
      int lo = random.nextInt(100) - 50;
      int hi = lo + 64 + random.nextInt(100);
      Side lazy = new Side(kind.create(lo, hi));
      for (int step = 0; step < 8; step++) {
        IntervalDomain values = randomDomain(random, lo, hi);
        apply(lazy, s -> s.x.domain.in(s.store.level, s.x, values));
      }
      IntDomain argument =
          run % 3 == 0
              ? kind.of(new IntervalDomain(lo + random.nextInt(30), hi - random.nextInt(30)))
              : lazy.x.domain;
      IntervalDomain same = values(argument);
      IntervalDomain other = randomDomain(random, lo - 10, hi + 10);
      IntDomain[] receivers = {
        other,
        toSmallDense(randomDomain(random, lo + 10, lo + 70)),
        new BoundDomain(lo + 5, hi - 5),
        kind.of(randomDomain(random, lo - 10, hi + 10)),
        kind.of(new IntervalDomain(lo - random.nextInt(20), hi + random.nextInt(20))),
        lazyOf(randomDomain(random, lo - 10, hi + 10)),
        new LazyBitSetDomain(lo - 3, hi + 3, true)
      };
      for (IntDomain receiver : receivers) {
        IntDomain reference = isLazy(receiver) ? values(receiver) : receiver;
        String context = "run " + run + " " + receiver + " with " + argument;
        assertThat(receiver.intersect(argument).toString())
            .as(context + " intersect")
            .isEqualTo(reference.intersect(same).toString());
        assertThat(outcome(() -> receiver.union(argument)))
            .as(context + " union")
            .isEqualTo(outcome(() -> reference.union(same)));
        assertThat(receiver.subtract(argument).toString())
            .as(context + " subtract")
            .isEqualTo(reference.subtract(same).toString());
        assertThat(receiver.contains(argument))
            .as(context + " contains")
            .isEqualTo(reference.contains(same));
        assertThat(receiver.isIntersecting(argument))
            .as(context + " isIntersecting")
            .isEqualTo(reference.isIntersecting(same));
        assertThat(receiver.eq(argument)).as(context + " eq").isEqualTo(reference.eq(same));
        assertThat(receiver.sizeOfIntersection(argument))
            .as(context + " sizeOfIntersection")
            .isEqualTo(reference.sizeOfIntersection(same));
        if (isLazy(receiver)) {
          IntDomain small = toSmallDense(randomDomain(random, lo + 10, lo + 70));
          for (IntDomain plainArgument : new IntDomain[] {same, small}) {
            String with = context + " plain argument " + plainArgument;
            assertThat(receiver.contains(plainArgument))
                .as(with + " contains")
                .isEqualTo(reference.contains(plainArgument));
            assertThat(receiver.isIntersecting(plainArgument))
                .as(with + " isIntersecting")
                .isEqualTo(reference.isIntersecting(plainArgument));
            assertThat(receiver.eq(plainArgument))
                .as(with + " eq")
                .isEqualTo(reference.eq(plainArgument));
            assertThat(receiver.sizeOfIntersection(plainArgument))
                .as(with + " sizeOfIntersection")
                .isEqualTo(reference.sizeOfIntersection(plainArgument));
          }
        }
        int shift = random.nextInt(5) - 2;
        for (int operation = 0; operation < 2; operation++) {
          boolean in = operation == 0;
          Side withArgument =
              new Side(
                  receiver instanceof LazyBitSetDomain l
                      ? (l.rangeHoles ? Kind.INTERVALS : Kind.BITS).of(l.toIntervalDomain())
                      : receiver.cloneLight());
          Side withSame = new Side(reference.cloneLight());
          withArgument.store.setLevel(1);
          withSame.store.setLevel(1);
          Step a =
              in
                  ? s -> s.x.domain.in(1, s.x, argument)
                  : s -> s.x.domain.inShift(1, s.x, argument, shift);
          Step b =
              in ? s -> s.x.domain.in(1, s.x, same) : s -> s.x.domain.inShift(1, s.x, same, shift);
          assertThat(apply(withArgument, a))
              .as(context + " in " + operation)
              .isEqualTo(apply(withSame, b));
          assertThat(withArgument.x.domain.toString())
              .as(context + " in " + operation)
              .isEqualTo(withSame.x.domain.toString());
          assertThat(withArgument.x.events)
              .as(context + " in events " + operation)
              .isEqualTo(withSame.x.events);
        }
      }
    }
  }

  private static SmallDenseDomain toSmallDense(IntervalDomain d) {
    SmallDenseDomain result = new SmallDenseDomain();
    for (int i = 0; i < d.noIntervals(); i++) {
      result.unionAdapt(d.getInterval(i).min(), d.getInterval(i).max());
    }
    return result;
  }

  private static void backtrack(Side side, int level) {
    side.store.removeLevel(level);
    side.store.setLevel(level - 1);
  }

  private static boolean apply(Side side, Step step) {
    try {
      step.apply(side);
      return false;
    } catch (FailException _) {
      return true;
    }
  }

  private static Step randomStep(Random random, IntDomain current, Kind lazyKind) {
    int min = current.min();
    int max = current.max();
    int width = max - min + 1;
    int a = min - 3 + random.nextInt(width + 6);
    int b = min - 3 + random.nextInt(width + 6);
    int lo = Math.min(a, b);
    int hi = Math.max(a, b);
    int kind = random.nextInt(18);
    return switch (kind) {
      case 17 -> {
        IntervalDomain d = randomDomain(random, min - 2, max + 2);
        yield named(
            "inComplement " + d, s -> s.x.domain.inComplement(s.store.level, s.x, (IntDomain) d));
      }
      case 0 -> named("inMin " + a, s -> s.x.domain.inMin(s.store.level, s.x, a));
      case 1 -> named("inMax " + a, s -> s.x.domain.inMax(s.store.level, s.x, a));
      case 2 -> named("in " + lo + ".." + hi, s -> s.x.domain.in(s.store.level, s.x, lo, hi));
      case 3 -> named("inValue " + a, s -> s.x.domain.inValue(s.store.level, s.x, a));
      case 4, 5, 6 ->
          named("inComplement " + a, s -> s.x.domain.inComplement(s.store.level, s.x, a));
      case 7, 8 -> {
        int h = Math.min(hi, lo + random.nextInt(6));
        yield named(
            "inComplement " + lo + ".." + h,
            s -> s.x.domain.inComplement(s.store.level, s.x, lo, h));
      }
      case 9, 10 -> {
        IntervalDomain d = randomDomain(random, min - 2, max + 2);
        yield named("in " + d, s -> s.x.domain.in(s.store.level, s.x, d));
      }
      case 11 -> {
        IntervalDomain d = randomDomain(random, min - 7, max - 3);
        yield named("inShift 5 " + d, s -> s.x.domain.inShift(s.store.level, s.x, d, 5));
      }
      case 13 -> {
        IntDomain d = lazyKind.of(randomDomain(random, min - 9, max + 2));
        int shift = random.nextInt(9) - 4;
        yield named(
            "inShift " + shift + " lazy " + d,
            s -> s.x.domain.inShift(s.store.level, s.x, d, shift));
      }
      case 12 -> {
        int c = random.nextInt(6);
        int event = random.nextInt(3);
        yield named(
            "put " + c + " " + event,
            s -> s.x.putModelConstraint(s.constraints[s.current()][c], event));
      }
      case 14 -> {
        int c = random.nextInt(6);
        yield named(
            "put search " + c, s -> s.x.putSearchConstraint(s.searchConstraints[s.current()][c]));
      }
      case 15 -> {
        // through the domain: Var.removeConstraint drops a search constraint removal made at a
        // new level, for every domain type, because it removes the constraint again from the
        // domain object it read before the first removal installed a new one
        int c = random.nextInt(6);
        yield named(
            "remove search " + c,
            s -> {
              s.x.domain.removeSearchConstraint(
                  s.store.level, s.x, s.searchConstraints[s.current()][c]);
              s.store.recordChange(s.x);
            });
      }
      default -> {
        int c = random.nextInt(6);
        yield named("remove " + c, s -> s.x.removeConstraint(s.constraints[s.current()][c]));
      }
    };
  }

  /** A lazy bit set domain with the values of d, with holes when d has them. */
  private static LazyBitSetDomain lazyOf(IntervalDomain d) {
    LazyBitSetDomain result = new LazyBitSetDomain(d.min(), d.max());
    result.setDomain(d);
    return result;
  }

  private static IntervalDomain randomDomain(Random random, int lo, int hi) {
    IntervalDomain d = new IntervalDomain();
    int v = lo + random.nextInt(4);
    while (v <= hi) {
      int end = Math.min(hi, v + random.nextInt(Math.max(1, (hi - lo) / 3)));
      d.unionAdapt(v, end);
      v = end + 2 + random.nextInt(Math.max(1, (hi - lo) / 4));
    }
    if (d.isEmpty()) {
      d.unionAdapt(lo, lo);
    }
    return d;
  }

  private static Step named(String name, Step step) {
    return new Step() {
      @Override
      public void apply(Side side) {
        step.apply(side);
      }

      @Override
      public String toString() {
        return name;
      }
    };
  }

  private static void compareAll(Side reference, Side lazy, int level, Kind kind, String context) {
    RecordingVar referenceX = reference.x;
    RecordingVar lazyX = lazy.x;
    for (int k = 0; k < reference.xs.length; k++) {
      reference.x = reference.xs[k];
      lazy.x = lazy.xs[k];
      compare(reference, lazy, level, kind, context + " x" + k);
    }
    reference.x = referenceX;
    lazy.x = lazyX;
  }

  private static void compare(Side reference, Side lazy, int level, Kind kind, String context) {
    IntDomain r = reference.x.domain;
    IntDomain l = lazy.x.domain;
    assertThat(l.domainId()).as(context).isEqualTo(kind.id);
    assertThat(l.toString()).as(context + " values").isEqualTo(r.toString());
    assertThat(l.checkInvariants()).as(context + " invariants").isNull();
    assertThat(l.getSize()).as(context + " size").isEqualTo(r.getSize());
    assertThat(l.min()).as(context + " min").isEqualTo(r.min());
    assertThat(l.max()).as(context + " max").isEqualTo(r.max());
    assertThat(l.singleton()).as(context + " singleton").isEqualTo(r.singleton());
    assertThat(l.noIntervals()).as(context + " intervals").isEqualTo(r.noIntervals());
    for (int i = 0; i < r.noIntervals(); i++) {
      assertThat(l.getInterval(i)).as(context + " interval " + i).isEqualTo(r.getInterval(i));
    }
    List<Integer> values = new ArrayList<>();
    for (ValueEnumeration e = l.valueEnumeration(); e.hasMoreElements(); ) {
      values.add(e.nextElement());
    }
    List<Integer> expected = new ArrayList<>();
    for (ValueEnumeration e = r.valueEnumeration(); e.hasMoreElements(); ) {
      expected.add(e.nextElement());
    }
    assertThat(values).as(context + " enumeration").isEqualTo(expected);
    for (int k = 0; k < r.getSize(); k += 1 + r.getSize() / 7) {
      assertThat(l.getElementAt(k)).as(context + " element " + k).isEqualTo(r.getElementAt(k));
    }
    for (int v = r.min() - 2; v <= r.max() + 2; v++) {
      assertThat(l.contains(v)).as(context + " contains " + v).isEqualTo(r.contains(v));
      assertThat(l.nextValue(v)).as(context + " next " + v).isEqualTo(r.nextValue(v));
      assertThat(l.previousValue(v)).as(context + " previous " + v).isEqualTo(r.previousValue(v));
    }
    assertThat(l.stamp).as(context + " stamp").isEqualTo(r.stamp);
    IntDomain rp = r.getPreviousDomain();
    IntDomain lp = l.getPreviousDomain();
    assertThat(lp == null).as(context + " previous domain null").isEqualTo(rp == null);
    if (rp != null) {
      assertThat(lp.toString()).as(context + " previous domain").isEqualTo(rp.toString());
    }
    assertThat(l.recentDomainPruning(level).toString())
        .as(context + " recent pruning")
        .isEqualTo(r.recentDomainPruning(level).toString());
    assertThat(l.modelConstraintsToEvaluate)
        .as(context + " constraint counts")
        .isEqualTo(r.modelConstraintsToEvaluate);
    for (int event = 0; event < 3; event++) {
      for (int i = 0; i < r.modelConstraintsToEvaluate[event]; i++) {
        assertThat(indexOf(lazy, l.modelConstraints[event][i]))
            .as(context + " constraint " + event + " " + i)
            .isEqualTo(indexOf(reference, r.modelConstraints[event][i]));
      }
    }
    compareSearchConstraints(reference, lazy, context);
  }

  private static void compareSearchConstraints(Side reference, Side lazy, String context) {
    IntDomain r = reference.x.domain;
    IntDomain l = lazy.x.domain;
    assertThat(l.searchConstraintsToEvaluate)
        .as(context + " search constraint count")
        .isEqualTo(r.searchConstraintsToEvaluate);
    for (int i = 0; i < r.searchConstraintsToEvaluate; i++) {
      assertThat(indexOf(lazy, l.searchConstraints.get(i)))
          .as(context + " search constraint " + i)
          .isEqualTo(indexOf(reference, r.searchConstraints.get(i)));
    }
  }

  private static int indexOf(Side side, Constraint c) {
    int k = side.current();
    for (int i = 0; i < 6; i++) {
      if (side.constraints[k][i] == c) {
        return i;
      }
      if (side.searchConstraints[k][i] == c) {
        return 100 + i;
      }
    }
    return -1;
  }

  @Test
  void firstIntervalHoleIsSeenByTheIntervals() {
    // the intervals asked for before the first hole inside the bounds must not be reused after it
    Store store = new Store();
    IntVar x = new IntVar(store, "x", new LazyBitSetDomain(0, 99999, true));
    assertThat(x.domain.noIntervals()).isEqualTo(1);
    for (IntervalEnumeration e = x.domain.intervalEnumeration(); e.hasMoreElements(); ) {
      e.nextElement();
    }
    store.setLevel(1);
    x.domain.inComplement(1, x, 500);
    assertThat(x.domain.noIntervals()).isEqualTo(2);
    assertThat(x.domain.rightElement(0)).isEqualTo(499);
    assertThat(x.domain.leftElement(1)).isEqualTo(501);
    assertThat(x.domain.getInterval(1).toString()).isEqualTo("501..99999");
    StringBuilder intervals = new StringBuilder();
    for (IntervalEnumeration e = x.domain.intervalEnumeration(); e.hasMoreElements(); ) {
      intervals.append(e.nextElement()).append(' ');
    }
    assertThat(intervals.toString()).isEqualTo("0..499 501..99999 ");
  }

  @Test
  void intersectAdaptOfADomainReportsChangedBounds() {
    // both bounds move: the event must be BOUND (ANY would not wake bound-subscribed constraints)
    LazyBitSetDomain d = new LazyBitSetDomain(-62, 68, false);
    d.setDomain(new IntervalDomain(-62, -46).union(42, 68));
    assertThat(d.intersectAdapt(new BoundDomain(25, 46))).isEqualTo(IntDomain.BOUND);
    assertThat(d.toString()).isEqualTo("{42..46}");
    // only values inside the bounds go: ANY
    d = new LazyBitSetDomain(0, 9, false);
    d.setDomain(new IntervalDomain(0, 9));
    assertThat(d.intersectAdapt(new IntervalDomain(0, 3).union(6, 9))).isEqualTo(IntDomain.ANY);
  }

  @Test
  void intervalHolesMoveToBitsWhenEveryLevelRemovesAValue() {
    // an alldifferent over 65,536 values (debruijn_binary 04_08) removes one value of every
    // variable at each level: kept as intervals, each level saved a new copy of all intervals and
    // the trail grew quadratically in the depth, to 10 GB at depth 290
    Random random = new Random(5);
    Store store = new Store();
    LazyBitSetDomain domain = new LazyBitSetDomain(0, LazyBitSetDomain.MAX_SPAN - 1);
    IntVar x = new IntVar(store, "x", domain);
    IntVar plain = new IntVar(store, "p", new IntervalDomain(0, LazyBitSetDomain.MAX_SPAN - 1));
    assertThat(domain.rangeHoles).isTrue();
    List<String> before = new ArrayList<>();
    int depth = 300;
    for (int level = 1; level <= depth; level++) {
      before.add(x.domain.toString());
      store.setLevel(level);
      int value = 1 + random.nextInt(LazyBitSetDomain.MAX_SPAN - 2);
      while (!x.domain.contains(value)) {
        value = 1 + random.nextInt(LazyBitSetDomain.MAX_SPAN - 2);
      }
      IntDomain old = plain.dom().cloneLight();
      x.domain.inComplement(level, x, value);
      plain.domain.inComplement(level, plain, value);
      String at = "level " + level;
      assertThat(x.domain.toString()).as(at).isEqualTo(plain.domain.toString());
      assertThat(x.domain.getSize()).as(at).isEqualTo(plain.domain.getSize());
      assertThat(x.domain.getPreviousDomain().toString()).as(at).isEqualTo(old.toString());
      assertThat(x.domain.recentDomainPruning(level).toString())
          .as(at)
          .isEqualTo(old.subtract(plain.dom()).toString());
      if (level == 1) {
        assertThat(domain.holesAsIntervals()).isTrue();
      }
    }
    assertThat(domain.holesAsIntervals()).as("bit set after %d holes", depth).isFalse();
    for (int level = depth; level >= 1; level--) {
      store.removeLevel(level);
      store.setLevel(level - 1);
      assertThat(x.domain.toString()).as("undo level %d", level).isEqualTo(before.get(level - 1));
      assertThat(x.domain.toString()).as("undo level %d", level).isEqualTo(plain.domain.toString());
    }
    // back at the root the domain has no holes and keeps the next ones as intervals again
    assertThat(domain.holesAsIntervals()).isTrue();
    assertThat(x.domain.getSize()).isEqualTo(LazyBitSetDomain.MAX_SPAN);
  }

  @ParameterizedTest
  @ValueSource(ints = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9})
  void changesOutsideSearchAtALevelAreUndoneWithTheHolesOfTheLevel(int run) {
    // the entries that saved the intervals each removal split no longer apply once a change outside
    // search replaced the intervals: undoing them split the new array, or a null one
    Store store = new Store();
    LazyBitSetDomain d = new LazyBitSetDomain(0, 1_000_000);
    IntVar x = new IntVar(store, "x", d);
    store.setLevel(1);
    d.inComplement(1, x, 500);
    d.inComplement(1, x, 700);
    d.inComplement(1, x, 900);
    switch (run % 5) {
      case 0 -> d.setDomain(0, 1_000_000);
      case 1 -> d.unionAdapt(700, 700);
      case 2 -> x.addDom(600, 800);
      case 3 -> d.subtractAdapt(20);
      default -> d.intersectAdapt(0, 800);
    }
    // the variable keeps bounds, which a change of its domain alone leaves as they were
    x.setBounds(d.min(), d.max());
    if (run >= 5) {
      d.inComplement(1, x, 300);
      assertThat(d.getPreviousDomain().toString()).isEqualTo("{0..1000000}");
    }
    store.removeLevel(1);
    store.setLevel(0);
    assertThat(d.toString()).isEqualTo("{0..1000000}");
    assertThat(d.checkInvariants()).isNull();
  }

  @Test
  void intervalHolesKeepTheTrailLinearWhenEveryLevelRemovesAValue()
      throws ReflectiveOperationException {
    // a domain of 10^8 values keeps its holes as intervals up to 48,828 of them; each level that
    // removed a value saved the whole interval array on the trail, so an alldifferent over 1200
    // such variables (4/3 n^3 bytes) ran out of a 1 GB heap; the trail now keeps the split interval
    Random random = new Random(7);
    Store store = new Store();
    int span = 100_000_000;
    LazyBitSetDomain domain = new LazyBitSetDomain(0, span - 1);
    IntVar x = new IntVar(store, "x", domain);
    IntVar plain = new IntVar(store, "p", new IntervalDomain(0, span - 1));
    int depth = 3000;
    List<String> before = new ArrayList<>();
    for (int level = 1; level <= depth; level++) {
      boolean check = level % 250 == 0;
      if (check) {
        before.add(x.domain.toString());
      }
      store.setLevel(level);
      int value = 1 + random.nextInt(span - 2);
      IntDomain old = check ? plain.dom().cloneLight() : null;
      x.domain.inComplement(level, x, value);
      plain.domain.inComplement(level, plain, value);
      if (level % 3 == 0) {
        // a second hole at the same level, next to the first one
        x.domain.inComplement(level, x, value + 1);
        plain.domain.inComplement(level, plain, value + 1);
      }
      if (check) {
        String at = "level " + level;
        assertThat(x.domain.toString()).as(at).isEqualTo(plain.domain.toString());
        assertThat(x.domain.getPreviousDomain().toString()).as(at).isEqualTo(old.toString());
        assertThat(x.domain.recentDomainPruning(level).toString())
            .as(at)
            .isEqualTo(old.subtract(plain.dom()).toString());
      }
    }
    assertThat(domain.holesAsIntervals()).isTrue();
    assertThat(savedInts(store.domainTrail)).as("ints of saved intervals").isLessThan(8L * depth);
    for (int level = depth; level >= 1; level--) {
      store.removeLevel(level);
      store.setLevel(level - 1);
      if (level % 250 == 0) {
        assertThat(x.domain.toString())
            .as("undo level %d", level)
            .isEqualTo(before.get(level / 250 - 1));
      }
      if (level % 100 == 0) {
        assertThat(x.domain.toString())
            .as("undo level %d", level)
            .isEqualTo(plain.domain.toString());
      }
    }
    assertThat(x.domain.getSize()).isEqualTo(span);
    assertThat(x.domain.toString()).isEqualTo(plain.domain.toString());
  }

  /**
   * The holes of a domain of 65,536 values or more stay intervals up to many of them: random
   * removals of values and of runs, bounds, removals of many intervals at once, new levels and
   * backtracking give the same values, previous domains, recent pruning and domains at earlier
   * levels as an interval domain. The other random tests use domains under 2048 values, whose holes
   * move to bits at the second removal.
   */
  @Test
  void wideIntervalHolesMatchIntervalDomain() {
    Random random = new Random(13);
    for (int run = 0; run < 450; run++) {
      Store lazyStore = new Store();
      Store plainStore = new Store();
      int vars = 1 + run % 3;
      IntVar[] xs = new IntVar[vars];
      IntVar[] ps = new IntVar[vars];
      for (int k = 0; k < vars; k++) {
        int lo = random.nextInt(1000) - 500;
        // a third of the runs narrow, with the holes in a bit set from the start
        int hi =
            run % 3 == 2
                ? lo + 100 + random.nextInt(3000)
                : lo + LazyBitSetDomain.MAX_SPAN + random.nextInt(200_000);
        xs[k] = new IntVar(lazyStore, "x" + k, new LazyBitSetDomain(lo, hi));
        ps[k] = new IntVar(plainStore, "p" + k, new IntervalDomain(lo, hi));
      }
      // the values of each variable at the end of each level
      List<List<IntDomain>> atLevel = new ArrayList<>();
      atLevel.add(new ArrayList<>());
      for (IntVar p : ps) {
        atLevel.get(0).add(p.dom().cloneLight());
      }
      int level = 0;
      for (int step = 0; step < 150; step++) {
        int k = random.nextInt(vars);
        String context = "run " + run + " step " + step + " level " + level + " x" + k;
        int action = random.nextInt(14);
        if (action < 2) {
          level++;
          lazyStore.setLevel(level);
          plainStore.setLevel(level);
          atLevel.add(new ArrayList<>(atLevel.get(level - 1)));
          continue;
        }
        if (action < 3 && level > 0) {
          lazyStore.removeLevel(level);
          plainStore.removeLevel(level);
          atLevel.remove(level);
          level--;
          lazyStore.setLevel(level);
          plainStore.setLevel(level);
          for (int j = 0; j < vars; j++) {
            assertThat(xs[j].domain.toString())
                .as(context + " backtrack x" + j)
                .isEqualTo(ps[j].domain.toString());
          }
          continue;
        }
        if (action >= 12) {
          // a change outside search, at the level of the stamp of the domain
          OutsideChange change = outsideChange(random, ps[k].dom());
          context += " " + change;
          change.apply(xs[k].domain);
          change.apply(ps[k].domain);
          // the variables keep bounds, which a change of their domain alone leaves as they were
          xs[k].setBounds(xs[k].domain.min(), xs[k].domain.max());
          ps[k].setBounds(ps[k].domain.min(), ps[k].domain.max());
          assertThat(xs[k].domain.toString()).as(context).isEqualTo(ps[k].domain.toString());
          assertThat(xs[k].domain.checkInvariants()).as(context).isNull();
          for (int l = Math.min(ps[k].domain.stamp(), level); l <= level; l++) {
            atLevel.get(l).set(k, ps[k].dom().cloneLight());
          }
          continue;
        }
        IntDomain old = ps[k].dom().cloneLight();
        WidePruning pruning = widePruning(random, ps[k].dom(), action);
        context += " " + pruning;
        boolean lazyFailed = applies(pruning, level, xs[k]);
        boolean plainFailed = applies(pruning, level, ps[k]);
        assertThat(lazyFailed).as(context + " failure").isEqualTo(plainFailed);
        if (plainFailed) {
          break;
        }
        assertThat(xs[k].domain.toString()).as(context).isEqualTo(ps[k].domain.toString());
        assertThat(xs[k].domain.checkInvariants()).as(context).isNull();
        atLevel.get(level).set(k, ps[k].dom().cloneLight());
        if (level > 0 && !old.eq(ps[k].dom())) {
          IntDomain lp = xs[k].domain.getPreviousDomain();
          assertThat(lp.toString())
              .as(context + " previous")
              .isEqualTo(ps[k].domain.getPreviousDomain().toString());
          assertThat(xs[k].domain.recentDomainPruning(level).toString())
              .as(context + " recent")
              .isEqualTo(ps[k].domain.recentDomainPruning(level).toString());
        }
        int earlier = random.nextInt(level + 1);
        assertThat(runs(xs[k].domain.domainAtLevel(earlier)))
            .as(context + " at level " + earlier)
            .isEqualTo(runs(atLevel.get(earlier).get(k)));
      }
    }
  }

  /** A change of a domain outside search: no level, no events. */
  private interface OutsideChange {
    void apply(IntDomain domain);
  }

  // a change outside search that leaves the domain not empty
  private static OutsideChange outsideChange(Random random, IntDomain current) {
    int min = current.min();
    int max = current.max();
    int width = max - min + 1;
    int a = min + random.nextInt(width);
    int b = (int) Math.min((long) a + random.nextInt(width / 10 + 2), max);
    IntervalDomain some = new IntervalDomain();
    for (int g = 0; g < 1 + random.nextInt(6); g++) {
      int from = min - 5 + random.nextInt(width + 10);
      some.unionAdapt(from, from + random.nextInt(width / 8 + 2));
    }
    IntDomain kept = current.intersect(some);
    int choice = random.nextInt(8);
    if (choice == 0) {
      return outsideChange(
          "setDomain " + a + ".." + (b + width / 2), d -> d.setDomain(a, b + width / 2));
    } else if (choice == 1) {
      return outsideChange("setDomain " + some, d -> d.setDomain(some));
    } else if (choice == 2) {
      return outsideChange("unionAdapt " + a + ".." + b, d -> d.unionAdapt(a, b));
    } else if (choice == 3) {
      return outsideChange("addDom " + some, d -> d.addDom(some));
    } else if (choice == 4 && current.getSize() > 1) {
      return outsideChange("subtractAdapt " + a, d -> d.subtractAdapt(a));
    } else if (choice == 5 && current.getSize() > b - a + 1) {
      return outsideChange("subtractAdapt " + a + ".." + b, d -> d.subtractAdapt(a, b));
    } else if (choice == 6 && !kept.isEmpty()) {
      return outsideChange("intersectAdapt " + some, d -> d.intersectAdapt(some));
    } else if (!current.intersect(a, b).isEmpty()) {
      return outsideChange("intersectAdapt " + a + ".." + b, d -> d.intersectAdapt(a, b));
    }
    return outsideChange("unionAdapt " + a, d -> d.unionAdapt(a, a));
  }

  private static OutsideChange outsideChange(String name, OutsideChange change) {
    return new OutsideChange() {
      @Override
      public void apply(IntDomain domain) {
        change.apply(domain);
      }

      @Override
      public String toString() {
        return name;
      }
    };
  }

  /** A pruning of a variable at a level. */
  private interface WidePruning {
    void apply(int level, IntVar v);
  }

  private static boolean applies(WidePruning pruning, int level, IntVar v) {
    try {
      pruning.apply(level, v);
      return false;
    } catch (FailException _) {
      return true;
    }
  }

  // a removal of a value or a run inside the domain, a new bound, or a removal of many intervals
  private static WidePruning widePruning(Random random, IntDomain current, int action) {
    int min = current.min();
    int width = current.max() - min + 1;
    int a = min + random.nextInt(width);
    int length = random.nextInt(4) == 0 ? random.nextInt(width / 50 + 1) : random.nextInt(3);
    int b = (int) Math.min((long) a + length, current.max() + 2L);
    return switch (action) {
      case 3 ->
          widePruning("inMin " + (a - width / 20), (l, v) -> v.domain.inMin(l, v, a - width / 20));
      case 4 ->
          widePruning("inMax " + (a + width / 20), (l, v) -> v.domain.inMax(l, v, a + width / 20));
      case 5 -> {
        IntervalDomain gaps = new IntervalDomain();
        for (int g = 0; g < 5 + random.nextInt(8); g++) {
          int from = min + random.nextInt(width);
          gaps.unionAdapt(from, from + random.nextInt(4));
        }
        yield widePruning("inComplement " + gaps, (l, v) -> v.domain.inComplement(l, v, gaps));
      }
      case 6 -> {
        IntervalDomain kept = new IntervalDomain();
        for (int g = 0; g < 6 + random.nextInt(8); g++) {
          int from = min + random.nextInt(width);
          kept.unionAdapt(
              from, (int) Math.min((long) from + random.nextInt(width / 3 + 1), Integer.MAX_VALUE));
        }
        yield widePruning("in " + kept, (l, v) -> v.domain.in(l, v, kept));
      }
      case 7, 8 ->
          widePruning("inComplement " + a + ".." + b, (l, v) -> v.domain.inComplement(l, v, a, b));
      default -> widePruning("inComplement " + a, (l, v) -> v.domain.inComplement(l, v, a));
    };
  }

  private static WidePruning widePruning(String name, WidePruning pruning) {
    return new WidePruning() {
      @Override
      public void apply(int level, IntVar v) {
        pruning.apply(level, v);
      }

      @Override
      public String toString() {
        return name;
      }
    };
  }

  // the ints of the int arrays the objects of a domain trail hold
  private static long savedInts(DomainTrail trail) throws ReflectiveOperationException {
    java.lang.reflect.Field field = DomainTrail.class.getDeclaredField("objects");
    field.setAccessible(true);
    long ints = 0;
    for (Object[] segment : (Object[][]) field.get(trail)) {
      for (Object o : segment == null ? new Object[0] : segment) {
        if (o instanceof int[] a) {
          ints += a.length;
        }
      }
    }
    return ints;
  }

  @Test
  void backtrackingSkipsAnEntryAStackOverflowLeftUnfilled() {
    // a StackOverflowError thrown by a call while a domain saved its state left the entry pushed
    // without its objects, and backtracking over it failed with a NullPointerException instead of
    // letting the error end the search: Components' search over a deep model crashed one run in
    // four
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1_000_000);
    store.setLevel(1);
    x.domain.in(1, x, 10, 1_000_000);
    store.setLevel(2);
    // the level entry (kind -1) and the constraints entry (kind -2) of level 2, pushed and not
    // filled in
    store.domainTrail.push((LazyBitSetDomain) x.domain, -1, 2, 6, 2);
    store.domainTrail.push((LazyBitSetDomain) x.domain, -2, 2, 3, 3);
    store.removeLevel(2);
    store.setLevel(1);
    assertThat(x.min()).isEqualTo(10);
    assertThat(x.max()).isEqualTo(1_000_000);
    store.removeLevel(1);
    store.setLevel(0);
    assertThat(x.min()).isZero();
    assertThat(x.domain.getSize()).isEqualTo(1_000_001);
  }

  /**
   * domainAtLevel walks back over every level entry above the level asked for: the domain at each
   * level, with holes kept as intervals or as bits, after changes at several levels above it (one
   * level skipped), equals the domain the variable had at the end of that level.
   */
  @ParameterizedTest
  @ValueSource(booleans = {false, true})
  void domainAtLevelIsTheDomainAtTheEndOfThatLevel(boolean rangeHoles) {
    Random random = new Random(rangeHoles ? 11 : 12);
    for (int run = 0; run < 50; run++) {
      Store store = new Store();
      LazyBitSetDomain d = new LazyBitSetDomain(0, 299, rangeHoles);
      IntVar x = new IntVar(store, "x", d);
      List<String> atLevel = new ArrayList<>();
      for (int level = 0; level <= 6; level++) {
        store.setLevel(level);
        // level 3 changes nothing, so the entry of level 4 saves stamp 2
        if (level != 3) {
          for (int k = 0; k < 1 + random.nextInt(12); k++) {
            int v = x.min() + random.nextInt(x.max() - x.min() + 1);
            if (v != x.min() && v != x.max()) {
              x.domain.inComplement(level, x, v);
            }
          }
          x.domain.in(level, x, x.min() + random.nextInt(3), x.max() - random.nextInt(3));
        }
        atLevel.add(runs(d.domainAtLevel(level)));
      }
      for (int level = 0; level <= 6; level++) {
        assertThat(runs(d.domainAtLevel(level)))
            .as("run %d, level %d", run, level)
            .isEqualTo(atLevel.get(level));
      }
      assertThat(d.domainAtLevel(6)).isSameAs(d);
      // backtracking to a level restores the domain domainAtLevel gave for it
      for (int level = 5; level >= 0; level--) {
        store.removeLevel(level + 1);
        store.setLevel(level);
        assertThat(runs(x.dom())).as("run %d, level %d", run, level).isEqualTo(atLevel.get(level));
      }
    }
  }

  // the intervals of a domain, whatever its class
  private static String runs(IntDomain d) {
    StringBuilder b = new StringBuilder();
    for (int i = 0; i < d.noIntervals(); i++) {
      b.append(d.leftElement(i)).append("..").append(d.rightElement(i)).append(' ');
    }
    return b.toString();
  }
}
