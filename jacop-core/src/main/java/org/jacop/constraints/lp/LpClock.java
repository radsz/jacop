/*
 * LpClock.java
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

package org.jacop.constraints.lp;

import org.jacop.search.free.FreeSearch;

/**
 * The clock of the time budgets of the linear relaxation: {@link System#nanoTime()}, or under the
 * virtual clock ({@link FreeSearch#VIRTUAL_CLOCK}) the work of the simplex solves made in the
 * thread, {@link #VIRTUAL_WORK_PER_MS} units (tableau entries of a dense pivot, or the work of the
 * sparse simplex) per millisecond, so that the budgets end at the same point whatever the load of
 * the machine.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class LpClock {

  private LpClock() {}

  /** Whether the virtual clock is on. */
  static final boolean VIRTUAL = FreeSearch.VIRTUAL_CLOCK;

  /**
   * The work of the simplex that counts as one millisecond under the virtual clock (system property
   * {@code jacop.virtualClock.lpWorkPerMs}).
   */
  static final long VIRTUAL_WORK_PER_MS =
      Math.max(1, Long.getLong("jacop.virtualClock.lpWorkPerMs", 1_000_000L));

  private static final ThreadLocal<long[]> WORK = ThreadLocal.withInitial(() -> new long[1]);

  /**
   * Counts work of the simplex for the virtual clock; nothing without it.
   *
   * @param work the work done
   */
  static void add(long work) {
    if (VIRTUAL) {
      WORK.get()[0] += work;
    }
  }

  /**
   * Returns the time of the clock.
   *
   * @return System.nanoTime(), or under the virtual clock the work counted in this thread in
   *     nanoseconds
   */
  static long nanoTime() {
    if (VIRTUAL) {
      return WORK.get()[0] * 1_000_000L / VIRTUAL_WORK_PER_MS;
    }
    return System.nanoTime();
  }
}
