/*
 * FloatReimposeTest.java
 * <p>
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

package org.jacop.floats;

import static org.junit.jupiter.api.Assertions.fail;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.function.Function;
import java.util.function.Supplier;
import java.util.stream.Stream;
import org.jacop.constraints.Constraint;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.FloatFirstRunAboveRootTest.Box;
import org.jacop.floats.FloatFirstRunAboveRootTest.Instance;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

/**
 * Float constraints removed at the root and imposed again, as the same objects, after the root was
 * narrowed: the float counterpart of {@code ReimposeTest} in jacop-core, over the cases of {@link
 * FloatFirstRunAboveRootTest}.
 *
 * <p>Each trial imposes the constraints of a case at the root, propagates, removes a random subset
 * of them with {@link Constraint#removeConstraint()}, narrows the root by random propagated
 * decisions on the bounds, and imposes the removed objects again, at the root or three times on a
 * level above the root that is then removed. Constraints that never prune stay on every variable
 * for every pruning event, so that a removed constraint has others imposed beside it. There is no
 * exact reference for floats; after every imposition the store must keep every witness (a box that
 * holds a real solution) inside the decisions, and at random points of the current box (some of
 * them in witnesses) it must reject every point that a fresh copy of the case, built from the same
 * seed with all its constraints, rejects.
 *
 * <pre>
 * mvn -Pmin -Pnocs -pl jacop-floats -am test -Dtest=FloatReimposeTest \
 *     -Dsurefire.failIfNoSpecifiedTests=false -Dsurefire.rerunFailingTestsCount=0 \
 *     -Dfloat.reimpose.cases=PmulQeqR -Dfloat.reimpose.trials=500
 * </pre>
 */
class FloatReimposeTest {

  /** Random instances per case and mode. */
  private static final int TRIALS = Integer.getInteger("float.reimpose.trials", 30);

  /** Comma-separated parts of case names to run, e.g. {@code -Dfloat.reimpose.cases=Max}. */
  private static final String FILTER = System.getProperty("float.reimpose.cases", "");

  /** Points compared with the fresh copy after each imposition. */
  private static final int POINTS = 8;

  static Stream<Arguments> cases() {
    return FloatFirstRunAboveRootTest.cases()
        .filter(
            a ->
                FILTER.isEmpty()
                    || Arrays.stream(FILTER.split(","))
                        .anyMatch(part -> a.get()[0].toString().contains(part)));
  }

  /** The removed constraints imposed again at the root. */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void imposedAgainAtTheRoot(String name, Function<Long, Instance> make) {
    run(name, make, false);
  }

  /** The removed constraints imposed again on a level above the root, three times. */
  @ParameterizedTest(name = "{0}")
  @MethodSource("cases")
  void imposedAgainAboveTheRoot(String name, Function<Long, Instance> make) {
    run(name, make, true);
  }

  private static void run(String name, Function<Long, Instance> make, boolean above) {
    Random random = new Random(name.hashCode() + (above ? 1 : 0));
    for (int trial = 0; trial < TRIALS; trial++) {
      long seed = random.nextLong();
      Instance in;
      try {
        in = make.apply(seed);
      } catch (IllegalArgumentException e) {
        continue;
      }
      if (in == null) {
        continue;
      }
      Trial t = new Trial(in, () -> make.apply(seed), new Random(seed));
      String failure = t.run(above);
      if (failure != null) {
        fail(
            name
                + " instance "
                + seed
                + ": "
                + failure
                + "\n  trace: "
                + t.trace
                + "\n  case: "
                + in.description());
      }
    }
  }

  /** A constraint that never prunes, subscribed to one pruning event. */
  private static final class Bystander extends Constraint {
    private final int event;

    Bystander(Var[] x, int event) {
      this.event = event;
      numberId = event;
      setScope(x);
    }

    @Override
    public void consistency(Store store) {
      // never prunes
    }

    @Override
    public int getConsistencyPruningEvent(Var var) {
      return event;
    }

    @Override
    public int getDefaultConsistencyPruningEvent() {
      return IntDomain.ANY;
    }

    @Override
    public String toString() {
      return "Bystander" + event;
    }
  }

  /** One trial over one instance. */
  private static final class Trial {
    private final Instance in;
    private final Supplier<Instance> fresh;
    private final Store s;
    private final Var[] x;
    private final int n;
    private final Random r;
    private final StringBuilder trace = new StringBuilder();
    // the bounds the decisions allow, per variable
    private final double[] lo;
    private final double[] hi;

    Trial(Instance in, Supplier<Instance> fresh, Random r) {
      this.in = in;
      this.fresh = fresh;
      this.s = in.store();
      this.x = in.x();
      this.n = x.length;
      this.r = r;
      lo = new double[n];
      hi = new double[n];
      Arrays.fill(lo, Double.NEGATIVE_INFINITY);
      Arrays.fill(hi, Double.POSITIVE_INFINITY);
    }

    String run(boolean above) {
      List<Constraint> posted = new ArrayList<>();
      try {
        for (int event = 0; event <= FloatDomain.ANY; event++) {
          new Bystander(x, event).impose(s);
        }
        s.recordModel(true);
        try {
          in.post().run();
        } finally {
          posted.addAll(s.model());
          s.recordModel(false);
        }
        if (!s.consistency()) {
          return null;
        }
        List<Constraint> removed = new ArrayList<>();
        for (Constraint c : posted) {
          if (r.nextInt(3) != 0) {
            c.removeConstraint();
            removed.add(c);
          }
        }
        trace.append("removed ").append(removed).append(';');
        if (!narrow()) {
          return null;
        }
        if (!above) {
          for (Constraint c : removed) {
            s.clearEntailed(c);
            c.impose(s);
          }
          trace.append("imposed again;");
          return check();
        }
        for (int round = 0; round < 3; round++) {
          int root = s.level;
          int[] entailedAt = new int[removed.size()];
          for (int q = 0; q < entailedAt.length; q++) {
            entailedAt[q] = removed.get(q).entailedAt();
          }
          s.setLevel(root + 1);
          for (Constraint c : removed) {
            s.clearEntailed(c);
            c.impose(s);
          }
          trace.append("imposed again at ").append(root + 1).append(';');
          String failure = check();
          if (failure != null) {
            return failure;
          }
          s.removeLevel(root + 1);
          s.setLevel(root);
          for (int q = 0; q < entailedAt.length; q++) {
            removed.get(q).setEntailedAt(entailedAt[q]);
          }
          if (!narrow()) {
            return null;
          }
        }
        return null;
      } catch (FailException e) {
        // an imposition that fails at once
        return null;
      } catch (IllegalStateException e) {
        // constraints that must be imposed at the root say so
        if (String.valueOf(e.getMessage()).contains("level 0")) {
          return null;
        }
        throw e;
      }
    }

    private static double min(Var v) {
      return v instanceof IntVar iv ? iv.min() : ((FloatVar) v).min();
    }

    private static double max(Var v) {
      return v instanceof IntVar iv ? iv.max() : ((FloatVar) v).max();
    }

    /** One or two random propagated decisions on the bounds; false on a failure. */
    private boolean narrow() {
      for (int j = 1 + r.nextInt(2); j > 0; j--) {
        int i = r.nextInt(n);
        if (x[i].singleton()) {
          continue;
        }
        List<Box> alive = alive();
        double cut;
        if (!alive.isEmpty() && r.nextBoolean()) {
          Box w = alive.get(r.nextInt(alive.size()));
          cut = r.nextBoolean() ? w.lo()[i] : w.hi()[i];
        } else if (x[i] instanceof IntVar iv) {
          cut = iv.dom().getElementAt(r.nextInt(iv.getSize()));
        } else {
          cut = min(x[i]) + (max(x[i]) - min(x[i])) * r.nextDouble();
        }
        boolean upper = r.nextBoolean();
        double dlo = upper ? min(x[i]) : cut;
        double dhi = upper ? cut : max(x[i]);
        if (dlo > dhi) {
          continue;
        }
        trace.append(x[i].id()).append(" in ").append(dlo).append("..").append(dhi).append(';');
        lo[i] = Math.max(lo[i], dlo);
        hi[i] = Math.min(hi[i], dhi);
        try {
          if (x[i] instanceof IntVar iv) {
            iv.domain.in(s.level, iv, (int) Math.ceil(dlo), (int) Math.floor(dhi));
          } else {
            FloatVar f = (FloatVar) x[i];
            f.domain.in(s.level, f, dlo, dhi);
          }
        } catch (FailException e) {
          return false;
        }
        if (!s.consistency()) {
          return false;
        }
      }
      return true;
    }

    /** The witnesses inside the decisions. */
    private List<Box> alive() {
      List<Box> out = new ArrayList<>();
      for (Box w : in.witnesses()) {
        boolean inside = true;
        for (int i = 0; i < n && inside; i++) {
          inside = w.lo()[i] >= lo[i] && w.hi()[i] <= hi[i];
        }
        if (inside) {
          out.add(w);
        }
      }
      return out;
    }

    private static boolean meets(Var v, double lo, double hi, double slack) {
      if (v instanceof IntVar iv) {
        for (int k = (int) Math.ceil(lo); k <= hi; k++) {
          if (iv.domain.contains(k)) {
            return true;
          }
        }
        return false;
      }
      FloatDomain d = ((FloatVar) v).dom();
      for (int k = 0; k < d.noIntervals(); k++) {
        if (lo <= d.rightElement(k) + slack && d.leftElement(k) - slack <= hi) {
          return true;
        }
      }
      return false;
    }

    /** The checks after an imposition; null when they pass. */
    private String check() {
      List<Box> alive = alive();
      boolean ok;
      try {
        ok = s.consistency();
      } catch (FailException e) {
        ok = false;
      }
      if (!ok) {
        return alive.isEmpty() ? null : "failed with the solution in " + alive.get(0);
      }
      double slack = FloatDomain.precision();
      for (Box w : alive) {
        for (int i = 0; i < n; i++) {
          if (!meets(x[i], w.lo()[i], w.hi()[i], slack)) {
            return "lost the solution in " + w + ": " + x[i];
          }
        }
      }
      Instance copy = fresh.get();
      if (copy == null) {
        return null;
      }
      Store f = copy.store();
      try {
        copy.post().run();
        if (!f.consistency()) {
          return alive.isEmpty() ? null : "fresh copy fails at the root";
        }
      } catch (FailException e) {
        return null;
      }
      for (int k = 0; k < POINTS; k++) {
        double[] p = point(alive);
        boolean here = acceptsPoint(s, x, p);
        if (here && !acceptsPoint(f, copy.x(), p)) {
          return "accepted the point " + Arrays.toString(p) + " that a fresh copy rejects";
        }
      }
      return null;
    }

    /** A point of the current box: in an alive witness now and then, uniform otherwise. */
    private double[] point(List<Box> alive) {
      double[] p = new double[n];
      Box w = !alive.isEmpty() && r.nextBoolean() ? alive.get(r.nextInt(alive.size())) : null;
      for (int i = 0; i < n; i++) {
        if (x[i] instanceof IntVar iv) {
          p[i] =
              w != null && iv.domain.contains((int) Math.ceil(w.lo()[i]))
                  ? Math.ceil(w.lo()[i])
                  : iv.dom().getElementAt(r.nextInt(iv.getSize()));
        } else {
          FloatVar fv = (FloatVar) x[i];
          double a = fv.min();
          double b = fv.max();
          p[i] =
              w != null && w.lo()[i] >= a && w.lo()[i] <= b
                  ? w.lo()[i]
                  : a + (b - a) * r.nextDouble();
        }
      }
      return p;
    }

    /** Whether the store, with every variable of the case fixed at the point, propagates. */
    private static boolean acceptsPoint(Store store, Var[] vars, double[] p) {
      int base = store.level;
      int level = base + 1;
      store.setLevel(level);
      boolean ok;
      try {
        for (int i = 0; i < vars.length; i++) {
          if (vars[i] instanceof IntVar iv) {
            iv.domain.in(level, iv, (int) p[i], (int) p[i]);
          } else {
            FloatVar fv = (FloatVar) vars[i];
            fv.domain.in(level, fv, p[i], p[i]);
          }
        }
        ok = store.consistency();
      } catch (FailException e) {
        ok = false;
      }
      store.removeLevel(level);
      store.setLevel(base);
      return ok;
    }
  }
}
