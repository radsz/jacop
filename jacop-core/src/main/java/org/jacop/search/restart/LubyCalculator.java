/*
 * LubyCalculator.java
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

/**
 * Defines functionality for constant calculator for restart search.
 *
 * @author Krzysztof Kuchcinski
 * @version 5.0
 */
public class LubyCalculator extends Calculator {

  final long scale;
  int n;

  /**
   * Constructs a Luby calculator with the given scale factor for restart limits.
   *
   * @param scale the scale factor multiplied with Luby sequence values to compute fail limits.
   */
  public LubyCalculator(int scale) {
    n = 1;
    this.scale = scale;
    startRun(this.scale * getLuby(n));
  }

  /** Resets the fail counter and computes the next fail limit using the Luby sequence. */
  public void newLimit() {
    startRun(grows() ? scale * getLuby(++n) : failLimit);
  }

  @Override
  public boolean grows() {
    return scale > 0;
  }

  @Override
  public boolean neverGrows() {
    return !grows();
  }

  /** {@inheritDoc} */
  @Override
  public void reset() {
    n = 1;
    startRun(scale * getLuby(n));
  }

  @Override
  public String toString() {
    return "lubyCalculator(" + scale + ")";
  }

  /**
   * Computes the i-th value in the Luby sequence.
   *
   * @param i the 1-based index in the Luby sequence.
   * @return the Luby sequence value at position i.
   */
  public int getLuby(int i) {

    double precision = 1E-8;

    if (i == 1) {
      return 1;
    }

    double k = Math.log((double) i + 1) / Math.log(2d);

    if (Math.abs(k - Math.floor(k + 0.5)) < precision) { // k == Math.floor(k + 0.5)
      return (int) Math.pow(2, k - 1);
    } else {
      k = Math.floor(k);
      return getLuby(i - (int) Math.pow(2, k) + 1);
    }
  }
}
