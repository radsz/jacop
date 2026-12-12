/*
 * FzConsole.java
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

/**
 * Console output of the FlatZinc front end. Solutions, statistics and the -debug trace go to stdout
 * and errors to stderr, which is how MiniZinc talks to a solver, so they cannot go through a
 * logger.
 *
 * @author Krzysztof Kuchcinski and Radoslaw Szymanek
 * @version 5.0
 */
@SuppressWarnings("java:S106") // stdout and stderr are the interface of a FlatZinc solver
public final class FzConsole {

  private FzConsole() {}

  /**
   * Prints a line to stdout.
   *
   * @param line the line to print
   */
  public static void println(Object line) {
    System.out.println(line);
  }

  /**
   * Prints a line to stderr.
   *
   * @param line the line to print
   */
  public static void printlnErr(Object line) {
    // the threads of a portfolio report an error in the model once for all of them
    if (Portfolio.firstReport(String.valueOf(line))) {
      System.err.println(line);
    }
  }

  /**
   * Prints a warning about the model to stdout; the threads of a portfolio, which all read the
   * model, print it once for all of them.
   *
   * @param line the warning
   */
  public static void printlnWarning(Object line) {
    if (!Portfolio.warning(String.valueOf(line), false)) {
      System.out.println(line);
    }
  }

  /**
   * Prints a warning about the model to stderr; the threads of a portfolio, which all read the
   * model, print it once for all of them.
   *
   * @param line the warning
   */
  public static void printlnWarningErr(Object line) {
    if (!Portfolio.warning(String.valueOf(line), true)) {
      System.err.println(line);
    }
  }

  /**
   * Prints a warning about the search of the model to stderr. The threads of a portfolio print it
   * once for all of them; when the portfolio has a thread with the options given, only that thread
   * prints it, since the others search with settings of their own, where one thread would not print
   * it (an annotation that free search does not read).
   *
   * @param line the warning
   */
  public static void printlnSearchWarningErr(Object line) {
    if (!Portfolio.searchWarning(String.valueOf(line))) {
      System.err.println(line);
    }
  }
}
