/*
 * Increasing.java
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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.concurrent.atomic.AtomicInteger;
import org.jacop.api.Copyable;
import org.jacop.api.VarMap;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.Explainable;
import org.jacop.lcg.PbEncodable;
import org.jacop.lcg.PbModel;

/**
 * Increasing constraint assures that all variables are in increasing order.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class Increasing extends Constraint
    implements Copyable<Increasing>, Explainable, PbEncodable {

  static final AtomicInteger idNumber = new AtomicInteger(0);
  final IntVar[] x;
  final int n;
  // List of decomposed constraints
  protected List<Constraint> constraints;
  byte strict = 0;
  // true when a variable occurs more than once in x
  private final boolean hasDuplicates;

  /**
   * It constructs an increasing constraint.
   *
   * @param x variables which must be in increasing order.
   */
  public Increasing(IntVar[] x) {

    checkInputForNullness("x", x);

    this.numberId = idNumber.incrementAndGet();
    this.x = Arrays.copyOf(x, x.length);
    this.n = x.length;
    this.hasDuplicates = Arrays.stream(x).distinct().count() < n;

    this.queueIndex = 1;

    setScope(x);
  }

  /**
   * It constructs an increasing constraint.
   *
   * @param x variables which must be in increasing order.
   * @param strict true if strict increasing order is required, false otherwise.
   */
  public Increasing(IntVar[] x, boolean strict) {
    this(x);

    if (strict) {
      this.strict = 1;
    }
  }

  /**
   * It constructs an increasing constraint.
   *
   * @param x variables which must be in increasing order.
   */
  public Increasing(List<? extends IntVar> x) {
    this(x.toArray(new IntVar[0]));
  }

  /**
   * It constructs an increasing constraint.
   *
   * @param x variables which must be in increasing order.
   * @param strict true if strict increasing order is required, false otherwise.
   */
  public Increasing(List<? extends IntVar> x, boolean strict) {
    this(x.toArray(new IntVar[0]), strict);
  }

  @Override
  public void consistency(Store store) {

    // lower bounds forward, then upper bounds backward; inMax never changes a minimum, so for
    // distinct variables the two passes reach the fixpoint. A repeated variable can be changed
    // behind a pass, so then the passes are repeated. The bounds are in long: a strict step from
    // Integer.MAX_VALUE or to Integer.MIN_VALUE (a constant) has no value in int.
    if (strict == 1 && hasDuplicates) {
      // a variable at positions i < j would be below itself; the passes found that out by moving
      // its bounds one value per pass (16 s over -536870000..536870000)
      throw Store.failException;
    }
    do {
      store.propagationHasOccurred = false;
      for (int i = 1; i < n; i++) {
        long lb = (long) x[i - 1].min() + strict;
        if (x[i].min() < lb) {
          if (lb > Integer.MAX_VALUE) {
            throw Store.failException;
          }
          x[i].domain.inMin(store.level, x[i], (int) lb);
        }
      }
      for (int i = n - 1; i > 0; i--) {
        long ub = (long) x[i].max() - strict;
        if (x[i - 1].max() > ub) {
          if (ub < Integer.MIN_VALUE) {
            throw Store.failException;
          }
          x[i - 1].domain.inMax(store.level, x[i - 1], (int) ub);
        }
      }
    } while (hasDuplicates && store.propagationHasOccurred);
  }

  /**
   * Writes x[i - 1] + strict <= x[i] for each i as clauses over the order literals, [x[i - 1] >= v]
   * implies [x[i] >= v + strict], so that unit propagation follows a chain of bounds.
   */
  @Override
  public boolean encode(PbModel model) {
    if (getClass() != Increasing.class) {
      return false;
    }
    for (int i = 1; i < n; i++) {
      IntDomain d = model.domain(x[i - 1]);
      for (long v = d.min(); v <= d.max(); v++) {
        // [x[i] >= Integer.MAX_VALUE + 1] is false
        String next =
            v + strict > Integer.MAX_VALUE ? "0" : model.atLeast(x[i], (int) (v + strict));
        model.clause(PbModel.not(model.atLeast(x[i - 1], (int) v)), next);
      }
    }
    return true;
  }

  /**
   * Explains a bound by the neighbour that pushed it: x[i] &gt;= v by x[i - 1] &gt;= v - strict,
   * x[i] &lt;= v by x[i + 1] &lt;= v + strict, each lifted to the weakest bound on the trail that
   * serves.
   */
  @Override
  public boolean explain(AtomicTrail trail, int entry, EntryList out) {
    if (getClass() != Increasing.class || trail.kind(entry) == AtomicTrail.NE) {
      return false;
    }
    IntVar y = trail.variable(entry);
    boolean ge = trail.kind(entry) == AtomicTrail.GE;
    int bound = trail.skippedBound(entry);
    for (int i = 0; i < n; i++) {
      if (x[i] != y) {
        continue;
      }
      if (ge && i > 0 && (long) trail.minBefore(x[i - 1], entry) + strict >= bound) {
        trail.addSkippedHoles(entry, bound, out);
        trail.addBoundReaching(x[i - 1], entry, true, (long) bound - strict, out);
        return true;
      }
      if (!ge && i < n - 1 && (long) trail.maxBefore(x[i + 1], entry) - strict <= bound) {
        trail.addSkippedHoles(entry, bound, out);
        trail.addBoundReaching(x[i + 1], entry, false, (long) bound + strict, out);
        return true;
      }
    }
    return false;
  }

  /** A failure is a pair of neighbours whose bounds leave no room: x[i - 1] + strict &gt; x[i]. */
  @Override
  public boolean explainFailure(AtomicTrail trail, EntryList out) {
    if (getClass() != Increasing.class) {
      return false;
    }
    int now = trail.size();
    for (int i = 1; i < n; i++) {
      long lb = (long) trail.minBefore(x[i - 1], now) + strict;
      int ub = trail.maxBefore(x[i], now);
      if (lb > ub) {
        // x[i - 1] >= ub - strict + 1 and x[i] <= ub cannot both hold
        trail.addBoundReaching(x[i - 1], now, true, (long) ub - strict + 1, out);
        trail.addUpperBound(x[i], now, out);
        return true;
      }
    }
    return false;
  }

  @Override
  public List<Constraint> decompose(Store store) {
    List<Constraint> cs = new ArrayList<>();

    for (int i = 1; i < n; i++) {
      if (strict == 1) {
        cs.add(new XltY(x[i - 1], x[i]));
      } else {
        cs.add(new XlteqY(x[i - 1], x[i]));
      }
    }

    return cs;
  }

  @Override
  public void imposeDecomposition(Store store) {

    if (constraints == null) {
      constraints = decompose(store);
    }

    for (Constraint c : constraints) {
      store.impose(c);
    }
  }

  @Override
  public int getDefaultConsistencyPruningEvent() {
    return IntDomain.BOUND;
  }

  @Override
  public String toString() {

    StringBuilder result = new StringBuilder(id());
    result.append(" : Increasing([");

    for (int i = 0; i < n; i++) {
      result.append(x[i]);
      if (i < n - 1) {
        result.append(", ");
      }
    }
    result.append("], ").append(strict == 1 ? "strict" : "non-strict").append(")");

    return result.toString();
  }

  @Override
  public Increasing copy(VarMap map) {
    return new Increasing(map.get(x), strict == 1);
  }
}
