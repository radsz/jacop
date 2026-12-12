/*
 * MultivariateIntervalNewton.java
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
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.floats.constraints;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.Stack;
import lombok.extern.slf4j.Slf4j;
import org.jacop.constraints.Constraint;
import org.jacop.core.FailException;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatInterval;
import org.jacop.floats.core.FloatIntervalDomain;
import org.jacop.floats.core.FloatVar;

/**
 * MultivariateIntervalNewton implements multivariate interval Newton method for solving a system of
 * non linear equations.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
@Slf4j
public class MultivariateIntervalNewton {

  static final boolean DEBUG = false;

  final FloatVar[] f;
  final FloatVar[] x;
  final FloatVar[][] fprime;
  final Stack<Constraint> eval;

  // the store of the derivatives, apart from the model's (see Derivative.Scratch)
  final Derivative.Scratch derivatives;

  // the number of the init of the store for this system: the constraints posted for its
  // derivatives, and later ones, are not model constraints
  final long init;
  double[] xInit;
  FloatInterval[][] A;
  FloatInterval[] b;
  Map<FloatVar, FloatIntervalDomain> map;

  // while the functions are evaluated over the whole box: the depth of the evaluation and whether
  // a variable the functions are made of took values beyond its domain
  private int depth;
  private boolean checkingBox;
  private boolean beyondDomain;

  /**
   * Constructs a multivariate interval Newton solver for a system of non-linear equations.
   *
   * @param store the constraint store
   * @param f the array of function variables
   * @param x the array of variable to solve for
   */
  public MultivariateIntervalNewton(Store store, FloatVar[] f, FloatVar[] x) {

    this.f = new FloatVar[f.length];
    System.arraycopy(f, 0, this.f, 0, f.length);
    this.x = new FloatVar[x.length];
    System.arraycopy(x, 0, this.x, 0, x.length);

    eval = new Stack<>();

    Set<FloatVar> vars = new HashSet<>(Arrays.asList(x));

    fprime = new FloatVar[f.length][x.length];
    Derivative.init(store);
    init = Derivative.lastInit(store);
    derivatives = new Derivative.Scratch(store);
    for (int i = 0; i < f.length; i++) {
      for (int j = 0; j < x.length; j++) {

        if (DEBUG) {
          log.info("Derivative of " + f[i] + " on " + x[j] + " primitive variables = " + vars);
        }

        fprime[i][j] = Derivative.getDerivative(derivatives, f[i], vars, x[j]);

        if (DEBUG) {
          log.info("\t derivate = " + fprime[i][j]);
        }
      }
    }
  }

  /**
   * Solves the system of non-linear equations using the interval Newton method.
   *
   * @return the solution as an array of FloatIntervals, or null if the system cannot be solved
   * @throws org.jacop.core.FailException when the box of the variables holds no root
   */
  public FloatInterval[] solve() {

    if (!derivativesOverDomains()) {
      // a derivative has no value over the domains (a quotient by a root at 0): no Newton step
      return null;
    }

    xInit = new double[x.length];
    for (int i = 0; i < x.length; i++) {
      xInit[i] = (x[i].max() + x[i].min()) / 2.0;
    }

    if (!withinDomains()) {
      // a variable the functions are made of takes values beyond its domain within the box (a
      // root of a square root, narrowed to its non-negative values): the derivatives, computed
      // over the domains, do not enclose those of the functions over the box, and a Newton step
      // could cut a root
      return null;
    }

    try {
      b = values();
    } catch (FailException e) {
      // a function has no value at the middle of the box (a quotient by 0), which says nothing
      // about the roots in the box: no Newton step
      eval.clear();
      return null;
    }

    if (DEBUG) {
      log.info("Middle values for x");
      for (double value : xInit) {
        IO.print(value + " ");
      }
      log.info("");

      log.info("Middle values for f");
      for (FloatInterval v : b) {
        IO.print(v + ", ");
      }
      log.info("");
    }

    IntervalGaussSeidel igs = new IntervalGaussSeidel(A, b);

    if (DEBUG) {
      log.info(igs.toString());
    }

    // the solutions lie in the box: v = x - xInit
    FloatInterval[] box = new FloatInterval[x.length];
    for (int i = 0; i < x.length; i++) {
      FloatIntervalDomain d = FloatDomain.subBounds(x[i].min(), x[i].max(), xInit[i], xInit[i]);
      box[i] = new FloatInterval(d.min(), d.max());
    }
    FloatInterval[] v = igs.solve(box);

    if (v == null) {
      return null;
    }

    FloatInterval[] result = new FloatInterval[v.length];
    for (int i = 0; i < v.length; i++) {
      FloatIntervalDomain r = FloatDomain.addBounds(v[i].min(), v[i].max(), xInit[i], xInit[i]);
      result[i] = new FloatInterval(r.min(), r.max());
    }

    return result;
  }

  // propagates the derivatives over the domains of the model, one level above that of their store,
  // and sets A to them; false when they fail
  private boolean derivativesOverDomains() {
    int level = derivatives.level;
    derivatives.setLevel(level + 1);
    try {
      derivatives.takeDomains();
      if (!derivatives.consistency()) {
        return false;
      }
      A = new FloatInterval[fprime.length][];
      for (int i = 0; i < fprime.length; i++) {
        A[i] = new FloatInterval[fprime[i].length];
        for (int j = 0; j < fprime[i].length; j++) {
          A[i][j] = new FloatInterval(fprime[i][j].min(), fprime[i][j].max());
        }
      }
      return true;
    } catch (FailException e) {
      return false;
    } finally {
      derivatives.removeLevel(level + 1);
      derivatives.setLevel(level);
    }
  }

  /**
   * Evaluates the functions once at the middle of the box, so that a function defined by a
   * constraint whose value the method does not compute is reported when the system is built.
   *
   * @throws IllegalArgumentException when a function uses a constraint the method does not support
   */
  void checkFunctions() {
    xInit = new double[x.length];
    for (int i = 0; i < x.length; i++) {
      xInit[i] = (x[i].max() + x[i].min()) / 2.0;
    }
    try {
      values();
    } catch (FailException e) {
      // an empty value is no error of the functions
    } finally {
      eval.clear();
    }
  }

  // whether the functions evaluated over the whole box keep each variable they are made of within
  // its domain, over which the derivatives are computed
  private boolean withinDomains() {
    map = Var.createEmptyPositioning();
    for (FloatVar v : x) {
      map.put(v, new FloatIntervalDomain(v.min(), v.max()));
    }
    checkingBox = true;
    beyondDomain = false;
    try {
      for (FloatVar v : f) {
        depth = 0;
        value(v);
        if (beyondDomain) {
          return false;
        }
      }
      return true;
    } catch (FailException | IllegalArgumentException e) {
      return false;
    } finally {
      checkingBox = false;
      eval.clear();
    }
  }

  // computes -f(xInit), RHS of equation for Gauss-Seidler method, as intervals that hold the
  // exact values: a value rounded to nearest may move the roots off the box
  FloatInterval[] values() {

    map = Var.createEmptyPositioning();

    FloatInterval[] b = new FloatInterval[xInit.length];

    // need also -f(xInit)
    for (int i = 0; i < xInit.length; i++) {
      map.put(x[i], new FloatIntervalDomain(xInit[i], xInit[i]));
    }

    for (int i = 0; i < f.length; i++) {
      FloatIntervalDomain v = value(f[i]);
      b[i] = new FloatInterval(-v.max(), -v.min());
    }

    return b;
  }

  FloatIntervalDomain value(FloatVar f) {

    FloatIntervalDomain known = map.get(f);
    if (known != null) {
      return known;
    }

    Constraint c = constraint(f);
    if (c != null) {
      eval.push(c);
    } else if (f.singleton()) {
      return new FloatIntervalDomain(f.min(), f.max());
    }

    depth++;
    FloatIntervalDomain result = computeValueForConstraint(f, c);
    depth--;
    eval.pop();
    // a few ulps beyond the domain are the rounding of the evaluation, wider than propagation's
    if (checkingBox
        && depth > 0
        && (result.min() < f.min() - 16 * Math.ulp(f.min())
            || result.max() > f.max() + 16 * Math.ulp(f.max()))) {
      beyondDomain = true;
      System.out.println(
          "BEYOND "
              + f
              + " "
              + result
              + " by "
              + (f.min() - result.min())
              + " "
              + (result.max() - f.max())
              + " c "
              + c);
    }
    return result;
  }

  private FloatIntervalDomain computeValueForConstraint(FloatVar f, Constraint c) {
    switch (c) {
      case PdivQeqR qeqR2 -> {
        // PdivQeqR(p, q, r) is r * q = p: its field p is the quotient and its field r the
        // numerator
        if (f.equals(qeqR2.r)) {
          FloatIntervalDomain p = value(qeqR2.p);
          FloatIntervalDomain q = value(qeqR2.q);
          return FloatDomain.mulBounds(p.min(), p.max(), q.min(), q.max());
        }
        if (f.equals(qeqR2.p)) {
          FloatIntervalDomain r = value(qeqR2.r);
          FloatIntervalDomain q = value(qeqR2.q);
          return FloatDomain.divBounds(r.min(), r.max(), q.min(), q.max());
        }
        throw valueError(f, c);
      }
      case PmulQeqR qeqR3 -> {
        if (f.equals(qeqR3.r)) {
          FloatIntervalDomain p = value(qeqR3.p);
          FloatIntervalDomain q = value(qeqR3.q);
          return FloatDomain.mulBounds(p.min(), p.max(), q.min(), q.max());
        }
        throw valueError(f, c);
      }
      case PmulCeqR ceqR1 -> {
        if (f.equals(ceqR1.r)) {
          FloatIntervalDomain p = value(ceqR1.p);
          return FloatDomain.mulBounds(p.min(), p.max(), ceqR1.c, ceqR1.c);
        }
        throw valueError(f, c);
      }
      case PplusQeqR qeqR1 -> {
        // p + q = r, also PminusQeqR(a, b, d) as d + b = a: the sum r, or an addend p or q
        if (f.equals(qeqR1.r)) {
          FloatIntervalDomain p = value(qeqR1.p);
          FloatIntervalDomain q = value(qeqR1.q);
          return FloatDomain.addBounds(p.min(), p.max(), q.min(), q.max());
        }
        if (f.equals(qeqR1.p) || f.equals(qeqR1.q)) {
          FloatIntervalDomain r = value(qeqR1.r);
          FloatIntervalDomain o = value(f.equals(qeqR1.p) ? qeqR1.q : qeqR1.p);
          return FloatDomain.subBounds(r.min(), r.max(), o.min(), o.max());
        }
        throw valueError(f, c);
      }
      case PplusCeqR ceqR -> {
        // p + c = r, also PminusCeqR(a, c, d) as d + c = a: the sum r or the addend p
        if (f.equals(ceqR.r)) {
          FloatIntervalDomain p = value(ceqR.p);
          return FloatDomain.addBounds(p.min(), p.max(), ceqR.c, ceqR.c);
        }
        if (f.equals(ceqR.p)) {
          FloatIntervalDomain r = value(ceqR.r);
          return FloatDomain.subBounds(r.min(), r.max(), ceqR.c, ceqR.c);
        }
        throw valueError(f, c);
      }
      case LinearFloat float1 -> {
        return computeLinearFloatValue(f, float1);
      }
      case SinPeqR sin when f.equals(sin.q) -> {
        FloatIntervalDomain p = value(sin.p);
        return sinBounds(p.min(), p.max());
      }
      case CosPeqR cos when f.equals(cos.q) -> {
        FloatIntervalDomain p = value(cos.p);
        return cosBounds(p.min(), p.max());
      }
      case ExpPeqR exp when f.equals(exp.q) -> {
        FloatIntervalDomain p = value(exp.p);
        return new FloatIntervalDomain(
            Math.max(0, Math.nextDown(Math.nextDown(Math.exp(p.min())))),
            Math.nextUp(Math.nextUp(Math.exp(p.max()))));
      }
      case null, default ->
          throw new IllegalArgumentException(
              "!!! Constraint " + c + " is not yet supported in Newtoen method\n");
    }
  }

  // an enclosure of sin over [lo, hi]: the values at the ends rounded outwards, and 1 or -1 when
  // a maximum pi/2 + 2k pi or a minimum -pi/2 + 2k pi may lie within
  static FloatIntervalDomain sinBounds(double lo, double hi) {
    if (!(hi - lo < 2 * Math.PI) || Double.isInfinite(lo) || Double.isInfinite(hi)) {
      return new FloatIntervalDomain(-1, 1);
    }
    double a = Math.sin(lo);
    double b = Math.sin(hi);
    double min = Math.max(-1, Math.nextDown(Math.nextDown(Math.min(a, b))));
    double max = Math.min(1, Math.nextUp(Math.nextUp(Math.max(a, b))));
    // the slack covers the rounding of k and of the multiples of pi
    double slack = 1e-9 * (1 + Math.abs(lo) + Math.abs(hi));
    if (holdsPoint(lo - slack, hi + slack, Math.PI / 2)) {
      max = 1;
    }
    if (holdsPoint(lo - slack, hi + slack, -Math.PI / 2)) {
      min = -1;
    }
    return new FloatIntervalDomain(min, max);
  }

  // an enclosure of cos over [lo, hi] as sin(p + pi/2): Math.PI / 2 lies 6.1e-17 below pi/2, so
  // the upper shift adds the double above it; near -pi/2 the sum is small and one ulp of it did not
  // cover that gap
  static FloatIntervalDomain cosBounds(double lo, double hi) {
    return sinBounds(Math.nextDown(lo + Math.PI / 2), Math.nextUp(hi + Math.nextUp(Math.PI / 2)));
  }

  // whether [lo, hi] holds a point offset + 2k pi
  private static boolean holdsPoint(double lo, double hi, double offset) {
    double k = Math.ceil((lo - offset) / (2 * Math.PI));
    return offset + 2 * Math.PI * k <= hi;
  }

  private static IllegalArgumentException valueError(FloatVar f, Constraint c) {
    return new IllegalArgumentException(
        "!!! Anable to compute middle value for "
            + f
            + "; + Constraint "
            + c
            + " does not define a function for variable\n");
  }

  private FloatIntervalDomain computeLinearFloatValue(FloatVar f, LinearFloat float1) {
    FloatVar[] v = float1.list;
    double[] w = float1.weights;
    FloatIntervalDomain sum = new FloatIntervalDomain(float1.sum, float1.sum);
    Double wOut = null;

    for (int i = 0; i < v.length; i++) {
      if (!v[i].equals(f)) {
        FloatIntervalDomain value = value(v[i]);
        FloatIntervalDomain term = FloatDomain.mulBounds(value.min(), value.max(), w[i], w[i]);
        sum = FloatDomain.subBounds(sum.min(), sum.max(), term.min(), term.max());
      } else {
        wOut = w[i];
      }
    }

    if (wOut != null) {
      return FloatDomain.divBounds(sum.min(), sum.max(), wOut, wOut);
    }
    throw valueError(f, float1);
  }

  Constraint constraint(FloatVar v) {

    List<Constraint> list = collectConstraintsForVariable(v);

    if (list.size() == 1) {
      return list.getFirst();
    }
    return Derivative.resolveConstraint(v, list, new HashSet<>(Arrays.asList(x)), init);
  }

  private boolean shouldIncludeConstraint(Constraint c, FloatVar v) {
    return eval.search(c) == -1 && Derivative.isModelConstraintOf(c, v, init);
  }

  private List<Constraint> collectConstraintsForVariable(FloatVar v) {
    List<Constraint> list = new ArrayList<>();
    for (int i = 0; i < v.dom().modelConstraints.length; i++) {
      if (v.dom().modelConstraints[i] == null) {
        continue;
      }
      for (int j = 0; j < v.dom().modelConstraints[i].length; j++) {
        Constraint c = v.dom().modelConstraints[i][j];
        if (c == null || !shouldIncludeConstraint(c, v) || list.contains(c)) {
          continue;
        }
        list.add(c);
      }
    }
    return list;
  }

  /**
   * Returns a string representation of the Newton solver including functions and derivatives.
   *
   * @return string representation
   */
  @Override
  public String toString() {
    StringBuilder s = new StringBuilder("MultivariateIntervalNewton:\n");

    s.append(Arrays.asList(f)).append("\n");
    s.append(Arrays.asList(x)).append("\n");
    for (int i = 0; i < fprime.length; i++) {
      for (int j = 0; j < fprime[i].length; j++) {
        s.append("f")
            .append(i)
            .append("/d")
            .append(x[j])
            .append(" = ")
            .append(fprime[i][j])
            .append("\n");
      }
    }
    s.append("\n");

    return s.toString();
  }
}
