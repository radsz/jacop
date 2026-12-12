/*
 * Derivative.java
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

import java.lang.ref.WeakReference;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.WeakHashMap;
import java.util.concurrent.atomic.AtomicLong;
import org.jacop.api.Copyable;
import org.jacop.api.Stateful;
import org.jacop.api.VarMap;
import org.jacop.constraints.Constraint;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.constraints.linear.Linear;
import org.jacop.floats.core.FloatDomain;
import org.jacop.floats.core.FloatVar;

/**
 * Derivative for float constraints.
 *
 * <p>The derivative of f with respect to x
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class Derivative {

  /**
   * The lower bound of the variables of a derivative: all finite doubles, since a derivative can
   * exceed the 1e150 of the model's variables (d(1/x)/dx = -1e160 at x = 1e-80), and a bound there
   * failed or pruned the roots of the function.
   */
  public static final double MIN_FLOAT = FloatDomain.MIN_FLOAT;

  /** The upper bound of the variables of a derivative, see {@link #MIN_FLOAT}. */
  public static final double MAX_FLOAT = FloatDomain.MAX_FLOAT;

  // The state is shared by all stores and threads, so it must not depend on the store of the last
  // init: a constraint and a variable belong to one store, so the posted constraints and the
  // definitions are kept for all of them, weakly, so that the models of finished stores can be
  // collected. The constraints being differentiated are those of the current thread.

  /** The number of the last init of any store. */
  private static final AtomicLong inits = new AtomicLong();

  /** The number of the last init of each store; a store without init has 0. */
  private static final Map<Store, Long> lastInit = Collections.synchronizedMap(new WeakHashMap<>());

  /**
   * The constraints posted for derivatives, of every store, each with the number of the last init
   * of its store when it was posted. An init of the store makes them define their derivative
   * variables again, so a derivative variable can be differentiated.
   */
  private static final Map<Constraint, Long> derivateConstraints =
      Collections.synchronizedMap(new WeakHashMap<>());

  /**
   * The variables made for derivatives: those that had no constraint but derivative constraints
   * when a derivative constraint was posted on them. A derivative constraint never defines a
   * variable of the model, which it only reads, also after an init.
   */
  private static final Set<FloatVar> derivativeVariables =
      Collections.synchronizedSet(Collections.newSetFromMap(new WeakHashMap<>()));

  /** The constraints posted for derivatives since the last init, for derivativeConstraints(). */
  private static volatile Set<Constraint> sinceInit = Collections.synchronizedSet(new HashSet<>());

  /**
   * The constraints that define a variable, given by defineConstraint, per store. The store itself
   * holds its definitions (see {@link Definitions}), so they last until its next init also when
   * nothing else holds a defining constraint; this map holds them weakly, since they hold the
   * store.
   */
  private static final Map<Store, WeakReference<Definitions>> definitions =
      Collections.synchronizedMap(new WeakHashMap<>());

  /**
   * The definitions of one store. It is registered as a remove level listener of the store, which
   * does nothing, only so that the store holds it.
   */
  private static final class Definitions implements Stateful {

    final Map<FloatVar, Constraint> constraints = Collections.synchronizedMap(new HashMap<>());

    @Override
    public void removeLevel(int level) {
      // the definitions do not change with the levels
    }
  }

  /**
   * A store of its own for the derivatives of an equation system: a derivative constraint posted
   * there reads each variable of the model through a shadow variable of this store, so that it
   * never prunes the model (1 / (2 * sqrt(r)) removed 0 from the root of r) nor stays in it when
   * the system is rejected. The shadows take the domains of their variables with {@link
   * #takeDomains()} before the derivatives are propagated.
   */
  static final class Scratch extends Store {

    /** The store of the model. */
    final Store model;

    /** The shadow of each variable of the model read by a derivative constraint. */
    final Map<FloatVar, FloatVar> shadows = new LinkedHashMap<>();

    Scratch(Store model) {
      this.model = model;
    }

    /**
     * Narrows each shadow to the bounds of its variable; the caller has raised the level.
     *
     * @throws org.jacop.core.FailException when a shadow excludes its variable's bounds
     */
    void takeDomains() {
      for (Map.Entry<FloatVar, FloatVar> e : shadows.entrySet()) {
        FloatVar shadow = e.getValue();
        shadow.domain.in(level, shadow, e.getKey().min(), e.getKey().max());
      }
    }

    // the constraint over the shadows of the variables of other stores
    Constraint own(Constraint c) {
      boolean foreign = false;
      for (Var v : c.arguments()) {
        foreign |= v.getStore() != this;
      }
      if (!foreign) {
        return c;
      }
      if (!(c instanceof Copyable<?> copyable)) {
        throw new UnsupportedOperationException("Constraint " + c + " cannot be copied");
      }
      // a subtraction is copied as the sum it is made of, the same relation
      Scratch scratch = this;
      return (Constraint)
          copyable.copy(
              new VarMap() {
                @Override
                public Store target() {
                  return scratch;
                }

                @Override
                @SuppressWarnings("unchecked")
                public <V extends Var> V get(V v) {
                  if (v.getStore() == scratch) {
                    return v;
                  }
                  if (!(v instanceof FloatVar fv)) {
                    throw new IllegalArgumentException(
                        "a derivative reads a non-float variable " + v);
                  }
                  return (V)
                      shadows.computeIfAbsent(
                          fv, m -> new FloatVar(scratch, m.id() + "'", MIN_FLOAT, MAX_FLOAT));
                }
              });
    }
  }

  /** The constraints whose derivative this thread is computing. */
  private static final ThreadLocal<Deque<Constraint>> eval =
      ThreadLocal.withInitial(ArrayDeque::new);

  private Derivative() {}

  /**
   * Starts a new count of the derivative constraints (see {@link #derivativeConstraints()}) and
   * makes the derivative constraints posted to the store before model constraints, so that a
   * derivative variable can be differentiated. The derivatives computed with {@link
   * #getDerivative(Store, FloatVar, Set, FloatVar)} are posted to the store given there, so
   * derivatives of several stores can be computed in any order.
   *
   * @param s the constraint store to use
   */
  public static void init(Store s) {
    lastInit.put(s, inits.incrementAndGet());
    Definitions defined = definitionsOf(s, false);
    if (defined != null) {
      defined.constraints.clear();
    }
    sinceInit = Collections.synchronizedSet(new HashSet<>());
    eval.get().clear();
  }

  /**
   * Computes the derivative of a function variable with respect to another variable.
   *
   * @param store the constraint store
   * @param f the function variable to differentiate
   * @param vars the set of primitive variables
   * @param x the variable with respect to which to differentiate
   * @return the derivative as a FloatVar
   */
  public static FloatVar getDerivative(Store store, FloatVar f, Set<FloatVar> vars, FloatVar x) {

    if (f == x) {
      return new FloatVar(store, 1.0, 1.0);
    }
    if (vars.contains(f)) {
      return new FloatVar(store, 0.0, 0.0);
    }

    List<Constraint> constraints = collectConstraintsForDerivative(f, lastInit(store));

    if (constraints.size() == 1) {
      return getDerivativeFromSingleConstraint(store, f, vars, x, constraints.getFirst());
    }
    if (constraints.isEmpty() && f.singleton()) {
      return new FloatVar(store, 0.0, 0.0);
    }
    return getDerivativeFromMultipleConstraints(store, f, vars, x, constraints);
  }

  private static List<Constraint> collectConstraintsForDerivative(FloatVar f, long init) {
    List<Constraint> constraints = new ArrayList<>();
    for (int i = 0; i < f.dom().modelConstraints.length; i++) {
      if (f.dom().modelConstraints[i] == null) {
        continue;
      }
      for (int j = 0; j < f.dom().modelConstraints[i].length; j++) {
        if (f.dom().modelConstraints[i][j] == null) {
          continue;
        }
        Constraint currentConstraint = f.dom().modelConstraints[i][j];
        if (eval.get().contains(currentConstraint)) {
          continue;
        }
        if (isModelConstraintOf(currentConstraint, f, init)) {
          constraints.add(currentConstraint);
        }
      }
    }
    return constraints;
  }

  private static FloatVar getDerivativeFromSingleConstraint(
      Store store, FloatVar f, Set<FloatVar> vars, FloatVar x, Constraint currentConstraint) {
    if (currentConstraint instanceof FloatDerivableConstraint derivableConstraint) {
      eval.get().push(currentConstraint);
      try {
        return derivableConstraint.derivative(store, f, vars, x);
      } finally {
        eval.get().pop();
      }
    }
    throw new UnsupportedOperationException(
        "Constraint " + currentConstraint + " does not support derivatives");
  }

  private static FloatVar getDerivativeFromMultipleConstraints(
      Store store, FloatVar f, Set<FloatVar> vars, FloatVar x, List<Constraint> constraints) {
    Constraint c = resolveConstraint(f, constraints, vars, lastInit(store));
    if (c != null) {
      if (c instanceof FloatDerivableConstraint derivableConstraint) {
        eval.get().push(c);
        try {
          return derivableConstraint.derivative(store, f, vars, x);
        } finally {
          eval.get().pop();
        }
      }
      throw new UnsupportedOperationException("Constraint " + c + " does not support derivatives");
    }
    // this used to end the whole JVM with exit code 0
    throw new IllegalArgumentException(
        constraints.size()
            + " constraints define a function for variable "
            + f
            + ", so its derivative is ambiguous: "
            + constraints);
  }

  static void poseDerivativeConstraint(Store store, Constraint posted) {

    Constraint c = store instanceof Scratch scratch ? scratch.own(posted) : posted;
    store.impose(c);

    derivateConstraints.put(c, lastInit(store));
    sinceInit.add(c);
    for (Var v : c.arguments()) {
      if (v instanceof FloatVar fv && onlyDerivativeConstraints(fv)) {
        derivativeVariables.add(fv);
      }
    }
  }

  private static boolean onlyDerivativeConstraints(FloatVar v) {
    Constraint[][] constraints = v.dom().modelConstraints;
    if (constraints != null) {
      for (Constraint[] row : constraints) {
        if (row != null) {
          for (Constraint c : row) {
            if (c != null && !derivateConstraints.containsKey(c)) {
              return false;
            }
          }
        }
      }
    }
    return true;
  }

  /**
   * Returns the number of the last init of a store, 0 when it had none.
   *
   * @param store the store
   * @return the number of its last init
   */
  static long lastInit(Store store) {
    Long init = lastInit.get(store instanceof Scratch scratch ? scratch.model : store);
    return init == null ? 0 : init;
  }

  /**
   * Tells whether a constraint of a variable counts as a constraint of the model for it after the
   * init numbered init of its store: it is no derivative constraint, or a derivative constraint
   * posted before that init on a variable made for a derivative.
   *
   * @param c the constraint
   * @param v a variable of c
   * @param init the number of an init of the store of c
   * @return whether c is a model constraint of v
   */
  static boolean isModelConstraintOf(Constraint c, FloatVar v, long init) {
    Long posted = derivateConstraints.get(c);
    return posted == null || posted < init && derivativeVariables.contains(v);
  }

  static Constraint resolveConstraint(
      FloatVar f, List<Constraint> cs, Set<FloatVar> vars, long init) {

    Definitions defined = f.store == null ? null : definitionsOf(f.store, false);
    Constraint c = defined == null ? null : defined.constraints.get(f);

    List<Constraint> resolved = new ArrayList<>();
    if (c == null) {
      Map<Constraint, Boolean> directions = new HashMap<>();
      List<Constraint> unary = new ArrayList<>();
      for (Constraint cc : cs) {
        if (constraintDefinesF(f, cc, vars, init, directions)) {
          resolved.add(cc);
        } else if (unaryResult(f, cc)) {
          unary.add(cc);
        }
      }
      // f = sin(p), cos(p) or exp(p) is defined by that constraint also when f has weight -1 in a
      // linear row, which then defines another function (x - f - f2 = c); a product or a sum
      // with such a row still defines f twice
      if (!unary.isEmpty()
          && resolved.stream()
              .noneMatch(cc -> constraintDefinesBinaryResult(f, cc, vars, init, directions))) {
        resolved = unary;
      }
      // then a fallback whose other variables are variables of the system, constants or defined
      // otherwise (f an addend, a subtrahend or a linear term), when it is the only one and no
      // other linear equation has a weight of f
      if (resolved.isEmpty()) {
        for (Constraint cc : cs) {
          if (isFreeFallback(f, cc, vars, init, directions)) {
            resolved.add(cc);
          }
        }
        for (Constraint cc : cs) {
          if (resolved.size() == 1 && cc != resolved.getFirst() && linearWithWeightOf(f, cc)) {
            resolved.clear();
          }
        }
        if (resolved.size() > 1) {
          resolved.clear();
        }
      }
      // then f as the minuend or the difference of a subtraction that defines the other one, when
      // no constraint before defines f
      if (resolved.isEmpty()) {
        for (Constraint cc : cs) {
          if (cc instanceof PminusQeqR minus && (f.equals(minus.r) || f.equals(minus.p))
              || cc instanceof PminusCeqR minus2 && (f.equals(minus2.r) || f.equals(minus2.p))) {
            resolved.add(cc);
          }
        }
      }
      // then f = (sum - other terms) / w in a linear equation with a weight w != -1 of f, when no
      // constraint before defines f
      if (resolved.isEmpty()) {
        for (Constraint cc : cs) {
          if (linearWithWeightOf(f, cc)) {
            resolved.add(cc);
          }
        }
      }
      // then f = s - a as an addend of a + f = s or the subtrahend of a - f = d, when no
      // constraint before defines f
      if (resolved.isEmpty()) {
        for (Constraint cc : cs) {
          if (cc instanceof PplusQeqR plus && (f.equals(plus.p) || f.equals(plus.q))
              || cc instanceof PplusCeqR plus2 && f.equals(plus2.p)) {
            resolved.add(cc);
          }
        }
      }
    }

    if (resolved.size() == 1) {
      return resolved.getFirst();
    }

    return c;
  }

  private static boolean unaryResult(FloatVar f, Constraint cc) {
    return cc instanceof SinPeqR sin && f.equals(sin.q)
        || cc instanceof CosPeqR cos && f.equals(cos.q)
        || cc instanceof ExpPeqR exp && f.equals(exp.q);
  }

  private static boolean constraintDefinesF(
      FloatVar f,
      Constraint cc,
      Set<FloatVar> vars,
      long init,
      Map<Constraint, Boolean> directions) {
    return constraintDefinesBinaryResult(f, cc, vars, init, directions)
        || constraintDefinesLinearResult(f, cc);
  }

  private static boolean linearWithWeightOf(FloatVar f, Constraint cc) {
    if (cc instanceof LinearFloat float1 && float1.relationType == Linear.EQ) {
      for (int i = 0; i < float1.list.length; i++) {
        if (f.equals(float1.list[i]) && float1.weights[i] != 0) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean constraintDefinesBinaryResult(
      FloatVar f,
      Constraint cc,
      Set<FloatVar> vars,
      long init,
      Map<Constraint, Boolean> directions) {
    // PminusQeqR(a, b, d) and PminusCeqR(a, c, d) are d + b = a and d + c = a: they define their
    // difference d (the field p) or their minuend a (the field r, the sum of PplusQeqR)
    if (cc instanceof PminusQeqR minus) {
      return f.equals(definesDifference(cc, vars, init, directions) ? minus.p : minus.r);
    }
    if (cc instanceof PminusCeqR minus) {
      return f.equals(definesDifference(cc, vars, init, directions) ? minus.p : minus.r);
    }
    if (cc instanceof PmulQeqR qeqR && f.equals(qeqR.r)) {
      return true;
    }
    if (cc instanceof PmulCeqR ceqR1 && f.equals(ceqR1.r)) {
      return true;
    }
    if (cc instanceof PplusQeqR qeqR2 && f.equals(qeqR2.r)) {
      return true;
    }
    if (cc instanceof PplusCeqR ceqR && f.equals(ceqR.r)) {
      return true;
    }
    return cc instanceof PdivQeqR qeqR && f.equals(qeqR.p);
  }

  // whether the subtraction d + b = a (a PminusQeqR or a PminusCeqR) defines its difference d
  // rather than its minuend a: when a is a variable of the system, or d is none and no other
  // constraint of the model defines d (a product, a sum, a unary function, a -1 in a linear
  // equation or another subtraction); a cycle of subtractions takes the difference
  private static boolean definesDifference(
      Constraint minus, Set<FloatVar> vars, long init, Map<Constraint, Boolean> directions) {
    PplusQeqR asSum = minus instanceof PplusQeqR m ? m : null;
    FloatVar d = asSum != null ? asSum.p : ((PplusCeqR) minus).p;
    FloatVar a = asSum != null ? asSum.r : ((PplusCeqR) minus).r;
    if (vars.contains(a)) {
      return true;
    }
    if (vars.contains(d)) {
      return false;
    }
    Boolean known = directions.get(minus);
    if (known != null) {
      return known;
    }
    directions.put(minus, true);
    boolean other = false;
    for (Constraint o : modelConstraintsOf(d, init)) {
      if (o != minus && (constraintDefinesF(d, o, vars, init, directions) || unaryResult(d, o))) {
        other = true;
        break;
      }
    }
    // d with a free fallback definition (an addend, a subtrahend or a linear term, see
    // isFreeFallback) and a without one: the subtraction defines its minuend, unless another
    // constraint does
    if (!other
        && freeFallback(d, minus, vars, init, directions)
        && !freeFallback(a, minus, vars, init, directions)) {
      other = true;
      for (Constraint o : modelConstraintsOf(a, init)) {
        if (o != minus && (constraintDefinesF(a, o, vars, init, directions) || unaryResult(a, o))) {
          other = false;
          break;
        }
      }
    }
    directions.put(minus, !other);
    return !other;
  }

  // whether a constraint other than minus is a free fallback definition of d
  private static boolean freeFallback(
      FloatVar d,
      Constraint minus,
      Set<FloatVar> vars,
      long init,
      Map<Constraint, Boolean> directions) {
    for (Constraint o : modelConstraintsOf(d, init)) {
      if (o != minus && isFreeFallback(d, o, vars, init, directions)) {
        return true;
      }
    }
    return false;
  }

  // whether o can define d as a fallback (d an addend, a subtrahend or a linear term) with all its
  // other variables of the system, constants or defined by other constraints, so that it is
  // needed for no other definition
  private static boolean isFreeFallback(
      FloatVar d,
      Constraint o,
      Set<FloatVar> vars,
      long init,
      Map<Constraint, Boolean> directions) {
    boolean fallback =
        o instanceof PplusQeqR plus && (d.equals(plus.p) || d.equals(plus.q))
            || o instanceof PplusCeqR plus2 && d.equals(plus2.p)
            || linearWithWeightOf(d, o);
    if (!fallback) {
      return false;
    }
    for (Var v : o.arguments()) {
      if (v != d
          && !(v instanceof FloatVar fv && definedOtherwise(fv, o, vars, init, directions))) {
        return false;
      }
    }
    return true;
  }

  // whether a variable takes two places of a sum or a linear equation (t + u = u defines t as 0
  // and u by nothing)
  private static boolean repeatsAVariable(Constraint o) {
    if (o instanceof PplusQeqR plus) {
      return plus.p == plus.q || plus.p == plus.r || plus.q == plus.r;
    }
    if (o instanceof PplusCeqR plus) {
      return plus.p == plus.r;
    }
    if (o instanceof LinearFloat linear) {
      return new HashSet<>(Arrays.asList(linear.list)).size() < linear.list.length;
    }
    return false;
  }

  // whether v is a variable of the system, a constant or defined by a constraint other than o
  // that is no subtraction
  private static boolean definedOtherwise(
      FloatVar v,
      Constraint o,
      Set<FloatVar> vars,
      long init,
      Map<Constraint, Boolean> directions) {
    if (vars.contains(v)) {
      return true;
    }
    // a product, a sum, a unary function or a -1 linear weight: the direction of a subtraction
    // may still change
    for (Constraint c : modelConstraintsOf(v, init)) {
      if (c != o
          && !(c instanceof PminusQeqR || c instanceof PminusCeqR)
          && !repeatsAVariable(c)
          && (constraintDefinesF(v, c, vars, init, directions) || unaryResult(v, c))) {
        return true;
      }
    }
    if (!v.singleton()) {
      return false;
    }
    // a constant: fixed and defined by no constraint (a function of the system is fixed to 0)
    for (Constraint c : modelConstraintsOf(v, init)) {
      if (constraintDefinesF(v, c, vars, init, directions) || unaryResult(v, c)) {
        return false;
      }
    }
    return true;
  }

  // the model constraints of v after the init numbered init of its store
  private static List<Constraint> modelConstraintsOf(FloatVar v, long init) {
    List<Constraint> list = new ArrayList<>();
    Constraint[][] all = v.dom().modelConstraints;
    for (int i = 0; all != null && i < all.length; i++) {
      for (int j = 0; all[i] != null && j < all[i].length; j++) {
        Constraint c = all[i][j];
        if (c != null && !list.contains(c) && isModelConstraintOf(c, v, init)) {
          list.add(c);
        }
      }
    }
    return list;
  }

  private static boolean constraintDefinesLinearResult(FloatVar f, Constraint cc) {
    if (cc instanceof LinearFloat float1 && float1.relationType == Linear.EQ) {
      double[] ws = float1.weights;
      FloatVar[] ls = float1.list;
      for (int i = 0; i < ls.length; i++) {
        if (f.equals(ls[i]) && ws[i] == -1.0) {
          return true;
        }
      }
    }
    return false;
  }

  /**
   * Defines a constraint that should be used for computing the derivative of a variable, until the
   * next {@link #init(Store)} of the store of the variable.
   *
   * @param f the variable to define the constraint for
   * @param c the constraint that defines the variable
   */
  public static void defineConstraint(FloatVar f, Constraint c) {
    definitionsOf(f.store, true).constraints.put(f, c);
  }

  // the definitions of a store, made and registered with it when create is set
  private static Definitions definitionsOf(Store store, boolean create) {
    synchronized (definitions) {
      WeakReference<Definitions> held = definitions.get(store);
      Definitions defined = held == null ? null : held.get();
      if (defined == null && create) {
        defined = new Definitions();
        store.registerRemoveLevelListener(defined);
        definitions.put(store, new WeakReference<>(defined));
      }
      return defined;
    }
  }

  /**
   * Returns the number of derivative constraints that have been created since the last init.
   *
   * @return the number of derivative constraints
   */
  public static int numberDerivativeConstraints() {
    return sinceInit.size();
  }

  /**
   * Returns the set of all derivative constraints that have been created since the last init.
   *
   * @return the set of derivative constraints
   */
  public static Set<Constraint> derivativeConstraints() {
    return sinceInit;
  }
}
