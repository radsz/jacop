/*
 * FloatInterval.java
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

package org.jacop.floats.core;

import static org.jacop.core.Store.ASSERTS_ENABLED;

import java.util.Locale;

/**
 * Defines interval of numbers which is part of FDV definition which consist of one or several
 * intervals.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 * @param min It specifies the minimal value in the interval.
 * @param max It specifies the maximal value in the interval.
 */
public record FloatInterval(double min, double max) {

  /** It creates the largest possible interval. */
  public FloatInterval() {
    this(FloatDomain.MIN_FLOAT, FloatDomain.MAX_FLOAT);
  }

  /**
   * It creates an interval with a given minimum and maximal value.
   *
   * @param min the minimal value in the interval (the left bound).
   * @param max the maximal value in the interval (the right bound).
   */
  public FloatInterval {

    if (ASSERTS_ENABLED && min > max) {
      throw new IllegalStateException(
          String.valueOf("min value " + min + " is larger than max value " + max));
    }
  }

  /**
   * Creates a copy of this float interval.
   *
   * @return a new FloatInterval with the same min and max values.
   */
  public FloatInterval copy() {
    return new FloatInterval(min, max);
  }

  /**
   * It checks equality between intervals.
   *
   * @param interval the inerval to which the comparison is made.
   * @return true if an input interval is equal to this one.
   */
  public boolean eq(FloatInterval interval) {

    double v = Math.max(Math.abs(min - interval.min), Math.abs(max - interval.max));
    return v <= FloatDomain.epsilon(v) && !Double.isInfinite(v);
  }

  /**
   * It returns the right bound of the interval (maximum value).
   *
   * @return the maximal value from the interval.
   */
  @Override
  public double max() {
    return max;
  }

  /**
   * It returns the left range of the interval (minimum value).
   *
   * @return the minimal value from the interval.
   */
  @Override
  public double min() {
    return min;
  }

  /**
   * It checks if an intervals contains only one value (singleton).
   *
   * @return true if domain has only one value.
   */
  public boolean singleton() {

    double large = Math.abs(max) >= Math.abs(min) ? max : min;

    // an interval with an infinite bound (a sum or product of bounds that overflowed) is wider
    // than any epsilon, which is infinite at an infinite bound
    return (max - min) <= FloatDomain.epsilon(large) && !Double.isInfinite(large);
  }

  /**
   * It checks if an intervals contains only value c.
   *
   * @param c integer value to which the singleton is compared to.
   * @return true if variable has a singleton domain and it is equal to value c.
   */
  public boolean singleton(double c) {

    double width = max - min;
    return width <= FloatDomain.epsilon(width) && !Double.isInfinite(width) && c <= max && c >= min;
  }

  @Override
  public String toString() {

    Locale locale = Locale.of("ENGLISH", "GERMANY");
    long p;
    String form;
    if (FloatDomain.format() == Double.MAX_VALUE) {
      form = "%s";
    } else {
      // a format of 10 or more rounds to whole numbers: no digit after the point, not fewer
      p = Math.max(0, (long) Math.ceil(Math.log10(1 / FloatDomain.format())));
      form = // "%s";
          Math.abs(min) >= 1.0E+7d
                  || Math.abs(max) >= 1.0E+7
                  || (Math.abs(min) <= 1.0E-3 && min != 0)
                  || (Math.abs(max) <= 1.0E-3 && max != 0)
              ? "%." + p + "e"
              : "%." + p + "f";
    }
    String result;

    if (!FloatDomain.intervalPrint && singleton()) {
      double mean = (min + max) / 2; // mean value if singleton considering precision
      if (Double.isInfinite(mean)) {
        // the sum of two bounds beyond Double.MAX_VALUE / 2 overflows
        mean = min / 2 + max / 2;
      }
      result = String.format(locale, form, mean);
    } else {
      result =
          String.format(locale, form, min)
              + ".."
              + String.format(
                  locale, form, max); // String.format("%.16f..%.16f", min, max); // interval

      // result += "[±"+ FloatDomain.ulp(min) + "]";

    }
    return result;
  }
}
