/*
 * ProbeCalculator.java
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

package org.jacop.search.restart;

import org.jacop.core.Store;
import org.jacop.search.free.FreeSearch;

/**
 * A calculator for a restart search of two runs: a first run of at most a given time, and, if that
 * run did not explore the whole tree, a second run without limit. Between the two runs it calls a
 * given action, at the root of the search, for example to turn on a propagator whose first,
 * expensive, call the first run avoided.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
public class ProbeCalculator extends Calculator {

  private final long probeNanos;
  private final Runnable afterProbe;
  private long deadline = Long.MAX_VALUE;
  private boolean probing = true;
  // under the virtual clock the store whose calls of consistency measure the first run, and the
  // count at which it ends
  private final Store store;
  private long deadlineCalls = Long.MAX_VALUE;

  /**
   * Creates the calculator.
   *
   * @param probeNanos the longest time of the first run, in nanoseconds, counted from {@link
   *     #start()}.
   * @param afterProbe the action run after the first run when a second one follows.
   */
  public ProbeCalculator(long probeNanos, Runnable afterProbe) {
    this(null, probeNanos, afterProbe);
  }

  /**
   * Creates the calculator; under the virtual clock ({@link FreeSearch#VIRTUAL_CLOCK}) the time of
   * the first run counts the calls of consistency of the store at the rate of free search, so that
   * the first run ends at the same node whatever the load of the machine.
   *
   * @param store the store searched, or null to measure the first run on the wall clock.
   * @param probeNanos the longest time of the first run, in nanoseconds, counted from {@link
   *     #start()}.
   * @param afterProbe the action run after the first run when a second one follows.
   */
  public ProbeCalculator(Store store, long probeNanos, Runnable afterProbe) {
    this.store = FreeSearch.VIRTUAL_CLOCK ? store : null;
    this.probeNanos = probeNanos;
    this.afterProbe = afterProbe;
    startRun(Long.MAX_VALUE);
  }

  /** Starts the clock of the first run. */
  public void start() {
    deadline = System.nanoTime() + probeNanos;
    if (store != null) {
      long calls = probeNanos / 1_000_000L * FreeSearch.VIRTUAL_PROPAGATIONS_PER_MS;
      deadlineCalls =
          calls < Long.MAX_VALUE - store.numberConsistencyCalls
              ? store.numberConsistencyCalls + calls
              : Long.MAX_VALUE;
    }
  }

  // whether the first run has taken its time
  private boolean probeTimeUsed() {
    return store != null
        ? store.numberConsistencyCalls > deadlineCalls
        : System.nanoTime() > deadline;
  }

  @Override
  public boolean executeAfterConsistency(boolean consistent) {
    if (probing && consistent && probeTimeUsed()) {
      // cuts this node and every later one of the first run
      failLimit = -1;
    }
    return super.executeAfterConsistency(consistent);
  }

  @Override
  public void newLimit() {
    // RestartSearch also asks for a new limit after the last run; the action is for a second run
    if (probing && limitReached) {
      probing = false;
      afterProbe.run();
    }
    startRun(Long.MAX_VALUE);
  }

  /**
   * Tells whether the first run is still the current one.
   *
   * @return true until the second run starts.
   */
  public boolean probing() {
    return probing;
  }

  @Override
  public String toString() {
    return "probeCalculator(" + probeNanos / 1_000_000 + " ms)";
  }
}
