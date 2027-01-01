/*
 * DefinedLastFlatzincTest.java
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

import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.TimeUnit;

/**
 * Runs the FlatZinc front end in a JVM of its own, for the tests of switches that are read when
 * their classes load.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class FlatzincJvm {

  /** The options of the annotation's search alone: no learning, no rewriting of the model. */
  static final List<String> PLAIN =
      List.of(
          "--lcg",
          "off",
          "--presolve",
          "off",
          "--symmetry",
          "off",
          "--components",
          "off",
          "--lp",
          "off");

  private FlatzincJvm() {}

  /**
   * Solves a model.
   *
   * @param dir the directory for the file of the model.
   * @param model the FlatZinc text.
   * @param properties the options of the JVM.
   * @param options the options of the front end, besides -s.
   * @return the output, errors included.
   */
  static String run(Path dir, String model, List<String> properties, List<String> options)
      throws IOException, InterruptedException {
    Path fzn = dir.resolve("model.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    List<String> line = new ArrayList<>();
    line.add(Path.of(System.getProperty("java.home"), "bin", "java").toString());
    line.addAll(properties);
    line.add("-cp");
    line.add(System.getProperty("java.class.path"));
    line.add("org.jacop.fz.Fz2jacop");
    line.add("-s");
    line.addAll(options);
    line.add(fzn.toString());
    ProcessBuilder pb = new ProcessBuilder(line);
    pb.redirectErrorStream(true);
    Process p = pb.start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    boolean ended = p.waitFor(60, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    assertTrue(ended, out);
    return out;
  }
}
