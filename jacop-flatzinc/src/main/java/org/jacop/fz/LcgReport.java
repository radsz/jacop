/*
 * LcgReport.java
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

package org.jacop.fz;

import org.jacop.core.RucopTrace;
import org.jacop.jasat.cdcl.CdclSolver;
import org.jacop.jasat.lcg.LcgSolver;

/**
 * The counters of the LCG solver as rucop, the port of JaCoP to Rust, prints them ({@link
 * RucopTrace#LCG_STATISTICS} and {@link RucopTrace#LCG_PLAIN}).
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class LcgReport {

  private LcgReport() {}

  private static StringBuilder counters(String head, LcgSolver lcg, int status) {
    CdclSolver s = lcg.sat();
    StringBuilder b = new StringBuilder(head);
    add(b, "status", status);
    add(b, "conflicts", s.conflicts);
    add(b, "decisions", s.decisions);
    add(b, "propagations", s.propagations);
    add(b, "restarts", s.restarts);
    add(b, "bound_literals", lcg.boundLiterals);
    add(b, "equality_literals", lcg.equalityLiterals);
    add(b, "reasons", lcg.reasons);
    add(b, "reason_literals", lcg.reasonLiterals);
    return add(b, "solutions", lcg.solutions);
  }

  private static StringBuilder add(StringBuilder b, String name, Object value) {
    return b.append(' ').append(name).append('=').append(value);
  }

  /**
   * Prints the counters after a phase of the search.
   *
   * @param phase the name of the phase.
   * @param lcg the solver.
   * @param status its answer.
   * @param slow whether learning was found too slow.
   * @param taste whether search without learning is due.
   */
  static void phase(String phase, LcgSolver lcg, int status, boolean slow, boolean taste) {
    StringBuilder b = counters("%% rucop_lcg " + phase, lcg, status);
    add(b, "completed", lcg.completedModels);
    add(b, "lcgSlow", slow);
    add(b, "taste", taste);
    if (lcg.coreSearch() != null) {
      add(b, "cores", lcg.coreSearch().cores);
      add(b, "core_lb", lcg.coreSearch().lowerBound);
      add(b, "core_skips", lcg.coreSkips);
      add(b, "probe_skips", lcg.probeSkips);
    }
    if (lcg.lns() != null) {
      add(b, "lns_runs", lcg.lnsRuns);
      add(b, "lns_improved", lcg.lnsImproved);
      add(b, "lns_skips", lcg.lnsStallSkips);
    }
    RucopTrace.line(b.toString());
  }

  /**
   * Prints the counters of the solver run alone: per constraint class the reasons, the generic ones
   * and their atoms, the same for the failures, then the replayed reasons and failures, and the
   * counts of the analysis tools that are on.
   *
   * @param lcg the solver.
   * @param status its answer.
   */
  static void plain(LcgSolver lcg, int status) {
    RucopTrace.line(counters("%% rucop_lcg", lcg, status).toString());
    lcg.explanationStatistics()
        .forEach(
            (name, counts) -> {
              StringBuilder b = new StringBuilder("%% rucop_expl " + name);
              for (long n : counts) {
                b.append(' ').append(n);
              }
              RucopTrace.line(b.toString());
            });
    if (!lcg.linearStatistics().isEmpty()) {
      StringBuilder b = new StringBuilder("%% lcg-linear");
      lcg.linearStatistics().forEach((name, n) -> add(b, name, n));
      RucopTrace.line(b.toString());
    }
    String[] names = {"sampled", "atoms", "needed", "lifted", "beyond", "unchecked", "liftable"};
    lcg.minimalityStatistics()
        .forEach(
            (name, counts) -> {
              StringBuilder b = new StringBuilder("%% lcg-min " + name + ":");
              for (int i = 0; i < names.length; i++) {
                add(b, names[i], counts[i]);
              }
              RucopTrace.line(b.toString());
            });
    if (lcg.checker() != null) {
      StringBuilder b = new StringBuilder("%% rucop_check");
      add(b, "checked", lcg.checker().checked);
      add(b, "skipped", lcg.checker().skipped);
      add(b, "undecided", lcg.checker().undecided);
      add(b, "clauses", lcg.checker().clausesChecked);
      add(b, "clauses_skipped", lcg.checker().clausesSkipped);
      RucopTrace.line(b.toString());
    }
  }
}
