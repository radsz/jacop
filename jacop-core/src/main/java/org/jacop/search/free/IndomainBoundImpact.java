/*
 * IndomainBoundImpact.java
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

package org.jacop.search.free;

import org.jacop.core.FailException;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.search.Indomain;

/**
 * Bound-impact value selection for optimisation (Fages and Prud'homme 2017): each value of the
 * variable is tried in turn, propagated, and the value that leaves the best bound on the objective
 * is chosen, the smallest one on ties. Values whose propagation fails are not chosen. Variables
 * with a domain larger than a limit, and the objective itself, use the wrapped heuristic, as do
 * variables none of whose values propagates.
 *
 * <p>Each probe raises the store level and removes it again, so the store is left as it was. It is
 * meant to find a good first solution; wrapped in {@link IndomainLastSolution} it is used only for
 * variables without a value from the last solution, and {@link #untilFirstSolution()} stops it
 * after the first solution.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public class IndomainBoundImpact implements Indomain<IntVar>, SearchMonitor {

  /** The default largest domain whose values are all tried. */
  public static final int DEFAULT_MAX_DOMAIN = 64;

  private final Store store;
  private final IntVar objective;
  private final boolean maximize;
  private final int maxDomain;
  private final Indomain<IntVar> fallback;
  private long probes;
  private boolean untilFirstSolution;
  private boolean solved;
  private int every;
  private long runs;
  private boolean tiesToFallback;
  private double timeShare = 1;
  private long start = -1;
  // the time of the probes, on the clock of clock()
  private long probeTime;
  // the propagations at the first choice and those of the probes, for the share at the start
  private long startCalls;
  private long probeCalls;

  /**
   * For how long after the first choice the share is one of the propagations, also without the
   * virtual clock: on a model solved in a few milliseconds a delay of some microseconds decided
   * whether a value was probed, so the same run printed other solutions (issue #1045).
   */
  private static final long COUNTED_START_NANOS = 100_000_000L;

  /**
   * Creates the heuristic.
   *
   * @param store the store.
   * @param objective the objective variable.
   * @param maximize true if the objective is maximised, false if it is minimised.
   * @param maxDomain the largest domain whose values are all tried.
   * @param fallback the value heuristic for the other variables.
   */
  public IndomainBoundImpact(
      Store store, IntVar objective, boolean maximize, int maxDomain, Indomain<IntVar> fallback) {
    this.store = store;
    this.objective = objective;
    this.maximize = maximize;
    this.maxDomain = maxDomain;
    this.fallback = fallback;
  }

  // nanoseconds, or under the virtual clock of free search the propagations, so that the share of
  // the probes does not depend on the load of the machine
  private long clock() {
    return FreeSearch.VIRTUAL_CLOCK ? store.numberConsistencyCalls : System.nanoTime();
  }

  @Override
  public int indomain(IntVar v) {
    if ((untilFirstSolution && solved)
        || (every > 0 && runs % every != 0)
        || v == objective
        || v.getSize() > maxDomain
        || v.singleton()) {
      return fallback.indomain(v);
    }
    long now = clock();
    long calls = store.numberConsistencyCalls;
    if (start < 0) {
      start = now;
      startCalls = calls;
    }
    if (timeShare < 1) {
      // under the virtual clock, clock() already counts the propagations
      boolean counted = !FreeSearch.VIRTUAL_CLOCK && now - start < COUNTED_START_NANOS;
      if (counted
          ? probeCalls > timeShare * (calls - startCalls)
          : probeTime > timeShare * (now - start)) {
        return fallback.indomain(v);
      }
    }
    // among equally good values, a search guided by the last solution keeps its value
    int preferred = tiesToFallback ? fallback.indomain(v) : Integer.MIN_VALUE;
    int level = store.level;
    boolean found = false;
    int bestValue = 0;
    int bestBound = 0;
    for (ValueEnumeration e = v.domain.valueEnumeration(); e.hasMoreElements(); ) {
      int value = e.nextElement();
      probes++;
      store.setLevel(level + 1);
      boolean consistent;
      try {
        v.domain.in(store.level, v, value, value);
        consistent = store.consistency();
      } catch (FailException _) {
        consistent = false;
      }
      int bound = maximize ? objective.max() : objective.min();
      store.removeLevel(level + 1);
      store.setLevel(level);
      if (consistent
          && (!found
              || (maximize ? bound > bestBound : bound < bestBound)
              || (bound == bestBound && value == preferred))) {
        found = true;
        bestValue = value;
        bestBound = bound;
      }
    }
    // the probes are not failures of the search
    store.recentlyFailedConstraint = null;
    probeTime += clock() - now;
    // a probe that propagates nothing still costs: at least one per probing choice
    probeCalls += Math.max(1, store.numberConsistencyCalls - calls);
    return found ? bestValue : fallback.indomain(v);
  }

  /**
   * Uses the wrapped heuristic once a solution is found; the probes then only slow down the search
   * for a better one. Add the heuristic as a monitor of the search to see the solutions.
   *
   * @return this heuristic.
   */
  public IndomainBoundImpact untilFirstSolution() {
    this.untilFirstSolution = true;
    return this;
  }

  /**
   * Probes only in the first run and then every given number of runs, as Choco's bound-impact value
   * selection does (every 16 restarts there); the other runs use the wrapped heuristic.
   *
   * @param restarts the number of runs between two runs that probe.
   * @return this heuristic.
   */
  public IndomainBoundImpact everyRestarts(int restarts) {
    this.every = restarts;
    return this;
  }

  /**
   * Breaks ties between values that leave the same bound in favour of the value of the wrapped
   * heuristic, for example the value in the last solution, instead of the smallest value.
   *
   * @return this heuristic.
   */
  public IndomainBoundImpact tiesToFallback() {
    this.tiesToFallback = true;
    return this;
  }

  /**
   * Bounds the time spent probing: once the probes took more than the given share of the time since
   * the first value this heuristic chose, the wrapped heuristic chooses until they are below it
   * again. A search that proves optimality, where the probes rarely help, is then slowed down by at
   * most that share.
   *
   * <p>Under {@link FreeSearch#VIRTUAL_CLOCK}, and during the first 100 ms after the first choice
   * also without it, the share is one of the propagations instead of the time, so that a short run
   * does not depend on the load of the machine.
   *
   * @param share the share of the time, from 0 to 1; 1 does not bound it.
   * @return this heuristic.
   */
  public IndomainBoundImpact timeShare(double share) {
    this.timeShare = share;
    return this;
  }

  @Override
  public void onSolution(FreeSearch search) {
    solved = true;
  }

  @Override
  public void onRestart(FreeSearch search) {
    runs++;
  }

  /**
   * Returns the number of values propagated so far.
   *
   * @return the number of probes.
   */
  public long getProbes() {
    return probes;
  }

  @Override
  public String toString() {
    return "IndomainBoundImpact(" + maxDomain + ", " + fallback + ")";
  }
}
