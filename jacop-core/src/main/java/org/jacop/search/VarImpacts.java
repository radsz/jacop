/*
 * VarImpacts.java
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

package org.jacop.search;

import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import java.util.function.ToDoubleFunction;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.core.Store;
import org.jacop.core.Var;

/**
 * The impacts of Impact-Based Search (P. Refalo, "Impact-Based Search Strategies for Constraint
 * Programming", CP 2004) over variables whose domains are no sets of integer values, such as float
 * and set variables: the size of the search space P is the product of the sizes the given function
 * measures, the impact of a decision is 1 - P<sub>after</sub> / P<sub>before</sub> (1 for a
 * failure), and the impact of a variable is the average of the impacts of the decisions on it (the
 * average impact of Section 4.2). The variable with the greatest impact is chosen first ({@link
 * ImpactAverage}), ties broken at random ({@link ImpactRandomTie}). Before search each variable is
 * probed with the decisions the given function returns for it (Section 4.3), and the average of
 * their impacts is its initial impact, replaced by the first impact observed in search. Without
 * values to sum over, the estimate of Section 4.2 and node impacts (Section 4.4) do not apply.
 *
 * @param <T> the type of the variables.
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public final class VarImpacts<T extends Var> extends ImpactsBase {

  final T[] vars;
  private final Map<Var, Integer> positions = new IdentityHashMap<>();
  private final ToDoubleFunction<T> logSize;
  private final Function<T, List<PrimitiveConstraint>> probeDecisions;

  private final double[] average;
  private final int[] observed;

  /**
   * Creates the impacts of the given search variables; a variable repeated keeps its first
   * position.
   *
   * @param vars the search variables.
   * @param logSize the logarithm of the size of the domain of a variable.
   * @param probes the decisions to probe a variable with before search, constraints on it alone.
   */
  public VarImpacts(
      T[] vars, ToDoubleFunction<T> logSize, Function<T, List<PrimitiveConstraint>> probes) {
    this.vars = vars.clone();
    this.logSize = logSize;
    this.probeDecisions = probes;
    average = new double[vars.length];
    observed = new int[vars.length];
    for (int i = 0; i < vars.length; i++) {
      positions.putIfAbsent(vars[i], i);
    }
  }

  @Override
  public VarImpacts<T> setProbeBudget(long millis) {
    super.setProbeBudget(millis);
    return this;
  }

  @Override
  public int position(Var x) {
    Integer i = positions.get(x);
    return i == null ? -1 : i;
  }

  @Override
  public double logSize() {
    double s = 0.0d;
    for (T x : vars) {
      s += logSize.applyAsDouble(x);
    }
    return s;
  }

  /**
   * Returns the impact of a search variable, the average impact of the decisions on it.
   *
   * @param x the variable.
   * @return its impact, between 0 and 1; 0 for a variable that is not a search variable.
   */
  public double impact(Var x) {
    int i = position(x);
    return i < 0 ? 0.0d : average[i];
  }

  /**
   * Records the impact observed for a decision on the search variable at position i.
   *
   * @param i the position of the variable.
   * @param impact the impact of the decision.
   */
  void observe(int i, double impact) {
    observations++;
    int n = observed[i];
    // the initial impact of probing is replaced by the first one observed
    average[i] = n == 0 ? impact : (average[i] * n + impact) / (n + 1);
    observed[i] = n + 1;
  }

  @Override
  void probeAll(Store store, long deadline) {
    double before = logSize();
    for (int i = 0; i < vars.length && System.nanoTime() < deadline; i++) {
      T x = vars[i];
      if (x.singleton() || positions.get(x) != i) {
        continue;
      }
      probedVariables++;
      double sum = 0.0d;
      int n = 0;
      for (PrimitiveConstraint c : probeDecisions.apply(x)) {
        if (System.nanoTime() >= deadline) {
          break;
        }
        sum += impactOf(before, probe(store, () -> store.impose(c)));
        n++;
      }
      if (n > 0 && observed[i] == 0) {
        average[i] = sum / n;
      }
    }
  }

  @Override
  public String toString() {
    return "VarImpacts("
        + vars.length
        + " variables, "
        + probes
        + " probes, "
        + observations
        + " observations)";
  }
}
