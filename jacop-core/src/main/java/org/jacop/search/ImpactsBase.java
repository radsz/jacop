/*
 * ImpactsBase.java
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

import org.jacop.core.DomainChangeRecorder;
import org.jacop.core.FailException;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.search.free.FreeSearch;

/**
 * What the impacts of Impact-Based Search (P. Refalo, "Impact-Based Search Strategies for
 * Constraint Programming", CP 2004, LNCS 3258, pp. 557-571) over integer variables ({@link
 * Impacts}) and over other variables ({@link VarImpacts}) share: the statistics, the probes that
 * change nothing, and the random order among the variables of equivalent impact ("remaining ties
 * are broken with a random variable and value choice", Section 5.3).
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
public abstract class ImpactsBase {

  /**
   * Two impacts within this share of the larger are equivalent: the system property {@code
   * org.jacop.search.impact.tie}, 1e-9 by default, which only absorbs rounding.
   */
  static final double TIE =
      Double.parseDouble(System.getProperty("org.jacop.search.impact.tie", "1e-9"));

  static final long PROBE_MILLIS = Long.getLong("org.jacop.search.impact.probeMillis", 1000L);

  /** The time probing may take before search, in nanoseconds. */
  long probeNanos = PROBE_MILLIS * 1_000_000L;

  private boolean initialised;

  /** The most probes before search, whatever the time; see {@link #setProbeLimit}. */
  long probeLimit = Long.MAX_VALUE;

  private long tieSeed;

  /** Statistics: probes made to initialise the impacts and to compute node impacts. */
  public long probes;

  /** Statistics: probes that failed. */
  public long failedProbes;

  /** Statistics: variables whose domain probing reached before search. */
  public long probedVariables;

  /** Statistics: the time probing took, in nanoseconds. */
  public long probeTime;

  /** Statistics: decisions whose impact was observed in search. */
  public long observations;

  /** Statistics: nodes where node impacts broke a tie between variables. */
  public long nodeImpactNodes;

  /**
   * Sets the time probing may take before search; 0 for no probing.
   *
   * @param millis the time in milliseconds.
   * @return this.
   */
  public ImpactsBase setProbeBudget(long millis) {
    probeNanos = Math.max(0, millis) * 1_000_000L;
    return this;
  }

  /**
   * Sets the most probes that probing before search may make, whatever the time. A count of probes,
   * unlike the time budget, makes the impacts the same from run to run.
   *
   * @param probes the number of probes.
   * @return this.
   */
  public ImpactsBase setProbeLimit(long probes) {
    probeLimit = Math.max(0, probes);
    return this;
  }

  /**
   * Initialises the impacts by probing at the current level of the store, once, within the probe
   * budget and the probe limit, as a search does before its first decision. The store is left as it
   * was.
   *
   * @param store the store of the variables.
   */
  public final void probeRoot(Store store) {
    initialise(store);
  }

  /**
   * Returns the position of a search variable, -1 for another variable.
   *
   * @param x the variable.
   * @return its position.
   */
  public abstract int position(Var x);

  /**
   * Returns log P, the logarithm of the size of the search space of the search variables.
   *
   * @return log P.
   */
  public abstract double logSize();

  /** Returns whether the impacts were initialised. */
  final boolean initialised() {
    return initialised;
  }

  /**
   * Initialises the impacts by probing at the current level of the store, once, within the probe
   * budget. The store is left as it was.
   *
   * @param store the store of the variables.
   */
  final void initialise(Store store) {
    if (initialised) {
      return;
    }
    initialised = true;
    if (probeNanos <= 0) {
      return;
    }
    long wall = System.nanoTime();
    long deadline = probeClock(store) + probeNanos;
    quietly(store, () -> probeAll(store, deadline));
    probeTime += System.nanoTime() - wall;
  }

  /**
   * The clock of the probe budget, in nanoseconds: {@link System#nanoTime()}, or under the virtual
   * clock ({@link FreeSearch#VIRTUAL_CLOCK}) the calls of consistency of the store, {@link
   * FreeSearch#VIRTUAL_PROPAGATIONS_PER_MS} to a millisecond, so that probing reaches the same
   * variables whatever the load of the machine.
   *
   * @param store the store of the variables.
   * @return the time of the clock.
   */
  static long probeClock(Store store) {
    if (FreeSearch.VIRTUAL_CLOCK) {
      return store.numberConsistencyCalls * 1_000_000L / FreeSearch.VIRTUAL_PROPAGATIONS_PER_MS;
    }
    return System.nanoTime();
  }

  /**
   * Probes the search variables before search, until the deadline of {@link #probeClock}.
   *
   * @param store the store.
   * @param deadline the deadline.
   */
  abstract void probeAll(Store store, long deadline);

  /**
   * Runs the probes with the store recording nothing: no change for lazy clause generation or the
   * domain tracker, no failure for weighted-degree, AFC or activity heuristics.
   */
  static void quietly(Store store, Runnable probes) {
    DomainChangeRecorder recorder = store.domainChangeRecorder;
    DomainChangeRecorder tracker = store.domainTracker;
    boolean weights = store.variableWeightManagement;
    boolean afc = store.afcManagement();
    boolean activity = store.activityManagement();
    store.domainChangeRecorder = null;
    store.domainTracker = null;
    store.variableWeightManagement = false;
    store.afcManagement(false);
    store.activityManagement(false);
    try {
      probes.run();
    } finally {
      store.domainChangeRecorder = recorder;
      store.domainTracker = tracker;
      store.variableWeightManagement = weights;
      store.afcManagement(afc);
      store.activityManagement(activity);
      // the probes are no failures of the search
      store.recentlyFailedConstraint = null;
    }
  }

  /**
   * Makes a decision at a new level of the store, propagates it and takes the level back; inside
   * {@link #quietly}.
   *
   * @param store the store.
   * @param decision the decision, made at the store's current level.
   * @return log P after the propagation of the decision, NaN when it failed.
   */
  final double probe(Store store, Runnable decision) {
    probes++;
    int level = store.level;
    store.setLevel(level + 1);
    double after = Double.NaN;
    try {
      decision.run();
      if (store.consistency()) {
        after = logSize();
      }
    } catch (FailException _) {
      after = Double.NaN;
    }
    store.removeLevel(level + 1);
    store.setLevel(level);
    if (Double.isNaN(after)) {
      failedProbes++;
    }
    return after;
  }

  /**
   * Returns the impact of a decision from log P before it and after its propagation.
   *
   * @param logBefore log P before the decision.
   * @param logAfter log P after the propagation of the decision, NaN when it failed.
   * @return 1 - P_after / P_before, between 0 and 1; 1 for a failure.
   */
  static double impactOf(double logBefore, double logAfter) {
    if (Double.isNaN(logAfter)) {
      return 1.0d;
    }
    double impact = 1.0d - StrictMath.exp(logAfter - logBefore);
    return impact < 0.0d ? 0.0d : Math.min(1.0d, impact);
  }

  /** Whether two impacts or estimates are equivalent. */
  static boolean equivalent(double a, double b) {
    return Math.abs(a - b) <= TIE * Math.max(1.0d, Math.max(Math.abs(a), Math.abs(b)));
  }

  /** Draws the random order among equivalent variables for a new node. */
  final void newNode() {
    tieSeed = Store.getRandom().nextLong();
  }

  /**
   * Returns the random key of the variable at position i at this node: among variables of
   * equivalent impact the one with the largest key is chosen.
   *
   * @param i the position.
   * @return the key.
   */
  final long tieKey(int i) {
    long z = tieSeed + (i + 1L) * 0x9E3779B97F4A7C15L;
    z = (z ^ (z >>> 30)) * 0xBF58476D1CE4E5B9L;
    z = (z ^ (z >>> 27)) * 0x94D049BB133111EBL;
    return z ^ (z >>> 31);
  }
}
