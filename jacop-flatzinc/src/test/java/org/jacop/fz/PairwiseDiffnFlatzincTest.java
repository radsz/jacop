/*
 * PairwiseDiffnFlatzincTest.java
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
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

class PairwiseDiffnFlatzincTest {

  private static final String PROPERTY = "org.jacop.fz.pairwiseDiffn";

  @TempDir Path tmp;

  /**
   * A random packing of boxes into a W x H area whose non-overlap is written pair by pair, as
   * MiniZinc flattens {@code x[i] + w[i] <= x[j] \/ x[j] + w[j] <= x[i] \/ y[i] + h[i] <= y[j] \/
   * y[j] + h[j] <= y[i]}: a four-literal clause over half-reified differences. The literals come in
   * a random order, half-reified or reified, with the coefficients either way round and given in
   * place or by name; the axes are sometimes listed y first; some pairs may lack their clause and
   * some differences may be wider than the box, which the detector must not take as a size.
   *
   * @param random the source of the instance.
   * @param boxes the number of boxes.
   * @param width the width of the area.
   * @param height the height of the area, or the largest height when optimizing.
   * @param allPairs whether every pair of boxes has its clause.
   * @param optimize whether to minimize the height used, or to find all placements.
   * @return the FlatZinc model.
   */
  static String randomModel(
      Random random, int boxes, int width, int height, boolean allPairs, boolean optimize) {
    StringBuilder decls = new StringBuilder("array [1..2] of int: c = [1,-1];\n");
    StringBuilder cons = new StringBuilder();
    int[] w = new int[boxes];
    int[] h = new int[boxes];
    List<String> out = new ArrayList<>();
    for (int i = 0; i < boxes; i++) {
      w[i] = 1 + random.nextInt(Math.max(1, width / 2));
      h[i] = 1 + random.nextInt(Math.max(1, Math.min(width, height / 2)));
      decls.append("var 0..").append(width - w[i]).append(": x").append(i).append(";\n");
      decls.append("var 0..").append(height - h[i]).append(": y").append(i).append(";\n");
      out.add("x" + i);
      out.add("y" + i);
    }
    int literals = 0;
    for (int i = 0; i < boxes; i++) {
      for (int j = i + 1; j < boxes; j++) {
        if (!allPairs && random.nextInt(6) == 0) {
          continue;
        }
        // one pair in a while is kept wider apart on x than the boxes need
        int gap = !allPairs && random.nextInt(8) == 0 ? 1 : 0;
        List<String> clause = new ArrayList<>();
        String[][] diff = {
          {"x" + i, "x" + j, String.valueOf(w[i] + gap)},
          {"x" + j, "x" + i, String.valueOf(w[j] + gap)},
          {"y" + i, "y" + j, String.valueOf(h[i])},
          {"y" + j, "y" + i, String.valueOf(h[j])}
        };
        for (String[] d : diff) {
          String b = "b" + literals++;
          decls.append("var bool: ").append(b).append(";\n");
          String kind = random.nextBoolean() ? "int_lin_le_imp" : "int_lin_le_reif";
          cons.append("constraint ").append(kind).append("(");
          int form = random.nextInt(3);
          if (form == 0) {
            cons.append("c,[").append(d[0]).append(",").append(d[1]).append("]");
          } else if (form == 1) {
            cons.append("[1,-1],[").append(d[0]).append(",").append(d[1]).append("]");
          } else {
            cons.append("[-1,1],[").append(d[1]).append(",").append(d[0]).append("]");
          }
          cons.append(",-").append(d[2]).append(",").append(b).append(");\n");
          clause.add(b);
        }
        Collections.shuffle(clause, random);
        cons.append("constraint bool_clause([").append(String.join(",", clause)).append("],[]);\n");
      }
    }
    StringBuilder fzn = new StringBuilder(decls);
    if (optimize) {
      fzn.append("var 0..").append(height).append(": obj:: output_var;\n");
      for (int i = 0; i < boxes; i++) {
        cons.append("constraint int_lin_le([1,-1],[y")
            .append(i)
            .append(",obj],-")
            .append(h[i])
            .append(");\n");
      }
    } else {
      fzn.append("array [1..")
          .append(out.size())
          .append("] of var int: p:: output_array([1..")
          .append(out.size())
          .append("]) = [")
          .append(String.join(",", out))
          .append("];\n");
    }
    fzn.append(cons);
    fzn.append(optimize ? "solve minimize obj;\n" : "solve satisfy;\n");
    return fzn.toString();
  }

  @Test
  void diffnKeepsAllPlacements() throws IOException {
    Random random = new Random(2027);
    int posted = 0;
    int satisfiable = 0;
    int trials = Integer.getInteger("pairwiseDiffn.trials", 40);
    for (int trial = 0; trial < trials; trial++) {
      String model = randomModel(random, 4, 4, 4, trial % 2 == 0, false);
      posted += run(model, true, "-debug", "-n", "1").contains("% pairwise diffn:") ? 1 : 0;
      Set<String> expected = solutions(run(model, false, "-a", "--lcg", "off"));
      satisfiable += expected.isEmpty() ? 0 : 1;
      assertEquals(
          expected,
          solutions(run(model, true, "-a", "--lcg", "off")),
          "trial " + trial + "\n" + model);
      assertEquals(
          expected, solutions(run(model, true, "-a")), "trial " + trial + " lcg\n" + model);
    }
    assertTrue(posted >= trials / 2, "posted " + posted);
    assertTrue(satisfiable > trials / 4, "satisfiable " + satisfiable);
  }

  @Test
  void diffnKeepsTheOptimum() throws IOException {
    Random random = new Random(31415);
    int posted = 0;
    int trials = Integer.getInteger("pairwiseDiffn.trials", 40);
    for (int trial = 0; trial < trials; trial++) {
      String model = randomModel(random, 6, 5, 14, trial % 2 == 0, true);
      String off = run(model, false, "-s");
      for (String mode : new String[] {"-s", "-f"}) {
        String on = run(model, true, "-debug", mode);
        posted += on.contains("% pairwise diffn:") ? 1 : 0;
        assertEquals(objective(off), objective(on), "trial " + trial + " " + mode + "\n" + model);
      }
    }
    assertTrue(posted >= trials, "posted " + posted);
  }

  /**
   * A strip packing whose clauses leave the proof to search: the diffn reasons over all boxes and
   * proves it, which the tests above cannot see, since a missing diffn keeps every solution.
   */
  @Test
  void diffnProvesStripPacking() throws IOException {
    // 16 boxes in a strip 10 wide: proved in 0.1 s with the diffn, unproved in 5 s without
    String model = randomModel(new Random(10), 16, 10, 60, true, true);
    String on = run(model, true, "-debug", "-t", "10000");
    assertTrue(on.contains("% pairwise diffn: 1 diffn, 16 boxes"), on);
    assertTrue(on.contains("=========="), "not proved:\n" + on);
    String off = run(model, false, "-t", "3000");
    assertTrue(!off.contains("=========="), "proved without diffn:\n" + off);
  }

  private static String objective(String out) {
    String last = null;
    for (String line : out.split("\\R")) {
      if (line.startsWith("obj = ")) {
        last = line;
      }
    }
    return out.contains("==========") ? last : "unproved " + last;
  }

  private String run(String model, boolean on, String... options) throws IOException {
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    String[] args = Arrays.copyOf(options, options.length + 1);
    args[options.length] = fzn.toString();
    System.setProperty(PROPERTY, Boolean.toString(on));
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
      System.clearProperty(PROPERTY);
    }
    return buffer.toString(StandardCharsets.UTF_8);
  }

  private static Set<String> solutions(String out) {
    Set<String> solutions = new TreeSet<>();
    Arrays.stream(out.split("----------"))
        .map(
            s ->
                String.join(
                    " ",
                    Arrays.stream(s.strip().split("\\R"))
                        .filter(l -> !l.isBlank() && !l.startsWith("%"))
                        .toList()))
        .filter(s -> !s.isEmpty() && !s.startsWith("==========") && !s.contains("UNSATISFIABLE"))
        .forEach(solutions::add);
    return solutions;
  }
}
