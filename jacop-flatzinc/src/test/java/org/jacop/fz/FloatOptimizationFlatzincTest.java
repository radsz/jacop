/*
 * FloatOptimizationFlatzincTest.java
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

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.core.FloatDomain;
import org.jacop.search.DepthFirstSearch;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

/**
 * Float objectives solved to optimality: by bisection of the objective (branch and bound improved
 * the 3-variable linear program mip1 by a few ulps per solution, 16 million solutions in 60 s),
 * with the safe linear relaxation of the float rows and products (Ibex's ex2_1_1, a concave
 * quadratic program) and its point probe (Ibex's ex2_1_10, whose search found nothing better than
 * 547,663 against the optimum 49,318). Each model timed out before.
 */
class FloatOptimizationFlatzincTest {

  @TempDir Path tmp;

  @Test
  void bisectionProvesTheLinearProgramMip1() throws IOException {
    String out = solve("mip1.fzn");
    assertTrue(out.contains("=========="), out);
    // maximise C + 3B + 3D
    double b = value(out, "B");
    double c = value(out, "C");
    double d = value(out, "D");
    assertEquals(39.0, c + 3 * b + 3 * d, 1e-6, out);
  }

  @Test
  void relaxationProvesTheConcaveProgramEx211() throws IOException {
    String out = solve("ex2_1_1.fzn");
    assertTrue(out.contains("=========="), out);
    assertEquals(-17.0, value(out, "objective"), 1e-3, out);
  }

  @Test
  void pointProbeFindsTheOptimumOfEx2110() throws IOException {
    // under free search: the annotated input_order split proves it too, in about 70 s
    String out = solve("ex2_1_10.fzn", "-f");
    assertTrue(out.contains("=========="), out);
    // Ibex 2.8.9: f* in [49317.9686, 49318.0180]; the optimum is proved to a relative 1e-6
    assertEquals(49318.0, value(out, "objective"), 0.1, out);
  }

  /**
   * hakank's transp1, 61 equations and 100 inequalities, run without a time-out: the node budget of
   * a run of the bisection stopped the search as a time-out, so it printed =====TIME-OUT===== after
   * a second, and its annotated search found nothing below the point of the relaxation at the root
   * in 27 s. The relaxation is the whole model, so the bisection starts at once and proves the
   * optimum (199,693.06) within the precision 0.01 of the annotation.
   */
  @Test
  @Timeout(60)
  void linearModelWithoutTimeOutIsProved() throws IOException {
    for (String[] options : new String[][] {{}, {"-f"}}) {
      String out = solveWithoutTimeOut("transp1.fzn", options);
      assertTrue(out.contains("=========="), out);
      assertFalse(out.contains("TIME-OUT"), out);
      assertEquals(199693.06, value(out, "z"), 0.01 * 199693.06, out);
    }
  }

  /**
   * float_lt(x, y), float_le(y, x) over 1e15..2e15 crawled one ulp per pass and timed out; it is
   * unsatisfiable at once. With float_search([x, y], 1000.0, ...), or --precision 1000, a solution
   * equal within the precision of the search is accepted, as before: the first version of the cycle
   * rule read the precision of the root (1e-11) and answered UNSAT, the precision of the annotation
   * being set only when the search starts.
   */
  @Test
  @Timeout(60)
  void strictFloatCycleFailsUnlessTheSearchPrecisionAcceptsIt() throws IOException {
    String out = solve("strict_cycle.fzn");
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    for (String[] options : new String[][] {{}, {"-f"}}) {
      out = solve("search_precision_cycle.fzn", options);
      assertTrue(out.contains("----------"), out);
      assertEquals(value(out, "x"), value(out, "y"), 1000, out);
    }
    out = solve("strict_cycle.fzn", "--precision", "1000");
    assertTrue(out.contains("----------"), out);
    // no precision bound outlives the run that declared it
    assertTrue(Double.isNaN(FloatDomain.precisionBound()));
  }

  /**
   * A model only loaded (FlatzincLoader) is searched by its caller, who may raise the precision
   * after the load: the cycle at 1e15 is then accepted within a precision of 1000, as before. The
   * second version declared the precision of the load (1e-11), failed the model at once and kept
   * the bound for the models built after it in the same JVM.
   */
  @Test
  @Timeout(60)
  void loadedFloatCycleIsLeftToTheCallersPrecision() throws IOException {
    Path fzn = tmp.resolve("strict_cycle.fzn");
    Files.deleteIfExists(fzn);
    try (InputStream in = getClass().getResourceAsStream("floats/strict_cycle.fzn")) {
      Files.copy(in, fzn);
    }
    double precision = FloatDomain.precision();
    PrintStream originalOut = System.out;
    try (PrintStream capture =
        new PrintStream(new ByteArrayOutputStream(), true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      FlatzincLoader loader = new FlatzincLoader(new String[] {fzn.toString()});
      loader.load();
      assertTrue(Double.isNaN(FloatDomain.precisionBound()));
      FloatDomain.setPrecision(1000);
      Store store = loader.getStore();
      assertTrue(store.consistency());
      DepthFirstSearch<Var> search = loader.getDfs();
      search.setPrintInfo(false);
      assertTrue(search.labeling(store, loader.getSelectChoicePoint()));
    } finally {
      System.setOut(originalOut);
      FloatDomain.setPrecision(precision);
    }
  }

  private static double value(String out, String name) {
    Matcher m = Pattern.compile("(?m)^" + name + " = ([-0-9.eE]+);").matcher(out);
    double v = Double.NaN;
    while (m.find()) {
      v = Double.parseDouble(m.group(1));
    }
    return v;
  }

  private String solve(String name, String... options) throws IOException {
    String[] args = new String[options.length + 2];
    System.arraycopy(options, 0, args, 0, options.length);
    args[options.length] = "-t";
    args[options.length + 1] = "30000";
    return solveWithoutTimeOut(name, args);
  }

  private String solveWithoutTimeOut(String name, String... options) throws IOException {
    Path fzn = tmp.resolve(name);
    Files.deleteIfExists(fzn);
    try (InputStream in = getClass().getResourceAsStream("floats/" + name)) {
      Files.copy(in, fzn);
    }
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      String[] args = new String[options.length + 1];
      System.arraycopy(options, 0, args, 0, options.length);
      args[options.length] = fzn.toString();
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
    }
    return buffer.toString(StandardCharsets.UTF_8);
  }
}
