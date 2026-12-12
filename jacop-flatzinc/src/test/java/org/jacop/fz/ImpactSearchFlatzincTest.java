/*
 * ImpactSearchFlatzincTest.java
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
import java.util.List;
import java.util.Random;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;

/**
 * The impact variable selection of int_search (Impact-Based Search, Refalo CP 2004) under lazy
 * clause generation, without learning and under free search: every solution of the n-queens, with
 * assignments and with splits, and the optimum of small knapsacks, as with first_fail.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
@Timeout(120)
class ImpactSearchFlatzincTest {

  @TempDir Path tmp;

  private static final List<List<String>> MODES =
      List.of(List.of("--lcg"), List.of("--lcg", "off"), List.of("--lcg", "-f"));

  private static String queens(int n, String heuristic, String indomain) {
    StringBuilder s = new StringBuilder();
    StringBuilder q = new StringBuilder();
    for (int i = 0; i < n; i++) {
      s.append("var 0..").append(n - 1).append(": q").append(i).append(":: output_var;\n");
      q.append(i == 0 ? "" : ",").append('q').append(i);
    }
    s.append("array [1..").append(n).append("] of var int: q = [").append(q).append("];\n");
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        s.append("constraint int_ne(q").append(i).append(",q").append(j).append(");\n");
        s.append("constraint int_lin_ne([1,-1],[q").append(i).append(",q").append(j);
        s.append("],").append(j - i).append(");\n");
        s.append("constraint int_lin_ne([1,-1],[q").append(j).append(",q").append(i);
        s.append("],").append(j - i).append(");\n");
      }
    }
    s.append("solve :: int_search(q, ")
        .append(heuristic)
        .append(", ")
        .append(indomain)
        .append(", complete) satisfy;\n");
    return s.toString();
  }

  private static String knapsack(Random random, int n, String heuristic) {
    StringBuilder s = new StringBuilder();
    StringBuilder x = new StringBuilder();
    StringBuilder w = new StringBuilder();
    StringBuilder p = new StringBuilder();
    for (int i = 0; i < n; i++) {
      s.append("var 0..2: x").append(i).append(":: output_var;\n");
      x.append(i == 0 ? "" : ",").append('x').append(i);
      w.append(i == 0 ? "" : ",").append(1 + random.nextInt(20));
      p.append(i == 0 ? "" : ",").append(1 + random.nextInt(20));
    }
    s.append("var 0..1000: profit:: output_var;\n");
    s.append("constraint int_lin_le([").append(w).append("],[").append(x).append("],40);\n");
    s.append("constraint int_lin_eq([").append(p).append(",-1],[").append(x);
    s.append(",profit],0);\n");
    s.append("solve :: int_search([")
        .append(x)
        .append("], ")
        .append(heuristic)
        .append(", indomain_max, complete) maximize profit;\n");
    return s.toString();
  }

  private String run(String model, List<String> mode, boolean all) throws IOException {
    Path fzn = tmp.resolve("impact.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    List<String> args = new ArrayList<>(List.of("-t", "30000"));
    if (all) {
      args.add("-a");
    }
    args.addAll(mode);
    args.add(fzn.toString());
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args.toArray(new String[0]));
    } finally {
      System.setOut(originalOut);
    }
    return out.toString(StandardCharsets.UTF_8);
  }

  private static int count(String output, String what) {
    int c = 0;
    for (int i = output.indexOf(what); i >= 0; i = output.indexOf(what, i + 1)) {
      c++;
    }
    return c;
  }

  @Test
  void everyQueensSolution() throws IOException {
    for (String indomain : List.of("indomain_min", "indomain_split", "indomain_reverse_split")) {
      for (List<String> mode : List.of(List.of("--lcg", "off"), List.of("--lcg"))) {
        String out = run(queens(7, "impact", indomain), mode, true);
        assertEquals(40, count(out, "----------"), indomain + " " + mode + "\n" + out);
        assertTrue(out.contains("=========="), out);
      }
    }
  }

  @Test
  void everySetSolution() throws IOException {
    String model =
        """
        var set of 1..6: s:: output_var;
        var set of 1..6: t:: output_var;
        var 0..6: c;
        constraint set_card(s, c);
        constraint int_eq(c, 3);
        constraint set_subset(t, s);
        solve :: set_search([s, t], %s, indomain_min, complete) satisfy;
        """;
    for (List<String> mode : List.of(List.of("--lcg", "off"), List.of("--lcg"))) {
      // 20 sets of three elements, each with 8 subsets
      for (String heuristic : List.of("input_order", "impact")) {
        String out = run(model.formatted(heuristic), mode, true);
        assertEquals(160, count(out, "----------"), heuristic + " " + mode + "\n" + out);
        assertTrue(out.contains("=========="), out);
      }
    }
  }

  @Test
  void floatSolutionAndProbes() throws IOException {
    String model =
        """
        var 0.0..10.0: x:: output_var;
        var 0.0..10.0: y:: output_var;
        var 0.0..10.0: z:: output_var;
        constraint float_lin_eq([1.0, 1.0, 1.0], [x, y, z], 7.5);
        constraint float_lin_le([1.0, -1.0], [y, x], -1.0);
        constraint float_times(x, z, y);
        solve :: float_search([x, y, z], 0.001, impact, indomain_split, complete) satisfy;
        """;
    Pattern value = Pattern.compile("([xyz]) = (-?[0-9.eE+-]+);");
    for (List<String> mode : List.of(List.of("--lcg", "off"), List.of("--lcg"))) {
      List<String> statistics = new ArrayList<>(mode);
      statistics.add("--search-statistics");
      statistics.add("-s");
      String out = run(model, statistics, false);
      assertEquals(1, count(out, "----------"), mode + "\n" + out);
      Matcher m = value.matcher(out);
      double[] v = new double[3];
      while (m.find()) {
        v[m.group(1).charAt(0) - 'x'] = Double.parseDouble(m.group(2));
      }
      assertEquals(7.5, v[0] + v[1] + v[2], 0.01, out);
      assertTrue(v[1] - v[0] <= -1.0 + 0.01, out);
      assertEquals(v[1], v[0] * v[2], 0.05, out);
      assertTrue(out.contains("impactProbes="), out);
    }
  }

  @Test
  void knapsackOptimum() throws IOException {
    Pattern profit = Pattern.compile("profit = (\\d+);");
    Random random = new Random(11);
    for (int round = 0; round < 4; round++) {
      long seed = random.nextLong();
      int expected = -1;
      for (String heuristic : List.of("first_fail", "impact")) {
        for (List<String> mode : MODES) {
          String out = run(knapsack(new Random(seed), 12, heuristic), mode, false);
          assertTrue(out.contains("=========="), heuristic + " " + mode + "\n" + out);
          Matcher m = profit.matcher(out);
          int last = -1;
          while (m.find()) {
            last = Integer.parseInt(m.group(1));
          }
          if (expected < 0) {
            expected = last;
          }
          assertEquals(expected, last, heuristic + " " + mode + "\n" + out);
        }
      }
    }
  }
}
