/*
 * TokenAggregationFlatzincTest.java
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
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * The counts of {@link org.jacop.fz.constraints.TokenAggregationDetector} keep the solutions and
 * the optimum of random capacitated facility location models with unit tokens, and raise the root
 * bound of the linear relaxation.
 */
class TokenAggregationFlatzincTest {

  private static final String PROPERTY = "org.jacop.fz.tokenAggregation";

  @TempDir Path tmp;

  /**
   * A random facility location model in the style of the 2026 MiniZinc Challenge warehouse model:
   * the demand of every customer is split into unit tokens, each token picks a facility and pays
   * the customer's cost of it through an element constraint, a cardinality constraint counts the
   * tokens of each facility, a facility serves at most its capacity once open, and some pairs of
   * tokens of different customers must not share a facility.
   *
   * @param random the source of the instance.
   * @param customers the number of customers.
   * @param facilities the number of facilities.
   * @param maxDemand the largest demand of a customer.
   * @param optimize whether to minimize the cost, or to find all assignments within a cost bound.
   * @return the FlatZinc model.
   */
  static String randomModel(
      Random random, int customers, int facilities, int maxDemand, boolean optimize) {
    StringBuilder fzn = new StringBuilder();
    List<String> tokens = new ArrayList<>();
    List<Integer> owner = new ArrayList<>();
    int[][] cost = new int[customers][facilities];
    for (int c = 0; c < customers; c++) {
      for (int f = 0; f < facilities; f++) {
        cost[c][f] = 1 + random.nextInt(20);
      }
      // two customers with one cost array: one group of both their tokens
      if (c > 0 && random.nextInt(4) == 0) {
        cost[c] = cost[c - 1].clone();
      }
      int demand = 1 + random.nextInt(maxDemand);
      for (int k = 0; k < demand; k++) {
        String t = "x" + tokens.size();
        tokens.add(t);
        owner.add(c);
        fzn.append("var 1..").append(facilities).append(": ").append(t).append(";\n");
        fzn.append("var 0..100: e").append(tokens.size() - 1).append(";\n");
      }
    }
    int n = tokens.size();
    for (int f = 0; f < facilities; f++) {
      fzn.append("var 0..").append(n).append(": n").append(f).append(";\n");
      fzn.append("var 0..1: o").append(f).append(";\n");
    }
    fzn.append("var 0..100000: obj:: output_var;\n");
    fzn.append("array [1..")
        .append(n)
        .append("] of var int: out:: output_array([1..")
        .append(n)
        .append("]) = [")
        .append(String.join(",", tokens))
        .append("];\n");
    for (int t = 0; t < n; t++) {
      fzn.append("constraint array_int_element(x")
          .append(t)
          .append(",")
          .append(Arrays.toString(cost[owner.get(t)]).replace(" ", ""))
          .append(",e")
          .append(t)
          .append(");\n");
    }
    List<String> counters = new ArrayList<>();
    List<String> values = new ArrayList<>();
    for (int f = 0; f < facilities; f++) {
      counters.add("n" + f);
      values.add(String.valueOf(f + 1));
    }
    fzn.append("constraint jacop_count_values([")
        .append(String.join(",", tokens))
        .append("],[")
        .append(String.join(",", values))
        .append("],[")
        .append(String.join(",", counters))
        .append("]);\n");
    int[] fixed = new int[facilities];
    for (int f = 0; f < facilities; f++) {
      int capacity = 1 + random.nextInt(Math.max(1, (2 * n) / facilities + 1));
      fixed[f] = 10 + random.nextInt(40);
      fzn.append("constraint int_lin_le([1,-")
          .append(capacity)
          .append("],[n")
          .append(f)
          .append(",o")
          .append(f)
          .append("],0);\n");
    }
    for (int k = 0; k < n / 3; k++) {
      int a = random.nextInt(n);
      int b = random.nextInt(n);
      if (!owner.get(a).equals(owner.get(b))) {
        fzn.append("constraint int_ne(x").append(a).append(",x").append(b).append(");\n");
      }
    }
    StringBuilder weights = new StringBuilder();
    StringBuilder vars = new StringBuilder();
    for (int f = 0; f < facilities; f++) {
      weights.append(fixed[f]).append(",");
      vars.append("o").append(f).append(",");
    }
    for (int t = 0; t < n; t++) {
      weights.append("1,");
      vars.append("e").append(t).append(",");
    }
    fzn.append("constraint int_lin_eq([")
        .append(weights)
        .append("-1],[")
        .append(vars)
        .append("obj],0);\n");
    if (optimize) {
      fzn.append("solve minimize obj;\n");
    } else {
      fzn.append("constraint int_le(obj,").append(60 + 12 * n).append(");\n");
      fzn.append("solve satisfy;\n");
    }
    return fzn.toString();
  }

  @Test
  void countsKeepAllSolutions() throws IOException {
    Random random = new Random(2026);
    int posted = 0;
    int satisfiable = 0;
    int trials = Integer.getInteger("tokenAggregation.trials", 40);
    for (int trial = 0; trial < trials; trial++) {
      String model = randomModel(random, 3, 3, 3, false);
      posted += run(model, true, "-debug", "-n", "1").contains("% token aggregation") ? 1 : 0;
      Set<String> expected = solutions(run(model, false, "-a", "--lcg", "off"));
      satisfiable += expected.isEmpty() ? 0 : 1;
      assertEquals(
          expected,
          solutions(run(model, true, "-a", "--lcg", "off")),
          "trial " + trial + "\n" + model);
      assertEquals(
          expected, solutions(run(model, true, "-a")), "trial " + trial + " lcg\n" + model);
    }
    assertTrue(posted > trials / 2, "posted " + posted);
    assertTrue(satisfiable > trials / 4, "satisfiable " + satisfiable);
  }

  @Test
  void countsKeepTheOptimum() throws IOException {
    Random random = new Random(53031);
    int trials = Integer.getInteger("tokenAggregation.trials", 40);
    for (int trial = 0; trial < trials; trial++) {
      String model = randomModel(random, 4, 4, 3, true);
      String off = run(model, false, "-s");
      for (String mode : new String[] {"-s", "-f"}) {
        String on = run(model, true, mode);
        assertEquals(objective(off), objective(on), "trial " + trial + " " + mode + "\n" + model);
        assertEquals(
            off.contains("UNSATISFIABLE"),
            on.contains("UNSATISFIABLE"),
            "trial " + trial + " " + mode + "\n" + model);
      }
    }
  }

  /**
   * The counts raise the root bound of the linear relaxation: without them it sees no cost of a
   * token beyond its cheapest facility, whatever the capacities. The tests above cannot see counts
   * posted weaker or not at all, since that keeps every solution.
   */
  @Test
  void countsRaiseTheRootBound() throws IOException {
    Random random = new Random(43502);
    int raised = 0;
    int trials = 4;
    StringBuilder seen = new StringBuilder();
    for (int trial = 0; trial < trials; trial++) {
      String model = randomModel(random, 30, 12, 8, true);
      double off = rootBound(run(model, false, "-f", "-s", "-v", "-t", "3000"));
      double on = rootBound(run(model, true, "-f", "-s", "-v", "-t", "3000"));
      assertTrue(on >= off - 1e-6, "trial " + trial + " " + on + " < " + off + "\n" + model);
      raised += on > off + 1e-6 ? 1 : 0;
      seen.append(off).append("->").append(on).append(" ");
    }
    assertTrue(raised >= trials - 1, "raised " + raised + " of " + trials + ": " + seen);
  }

  private static double rootBound(String out) {
    for (String line : out.split("\\R")) {
      if (line.startsWith("%%%mzn-stat: lpRootBound=")) {
        return Double.parseDouble(line.substring(25).strip());
      }
    }
    return Double.NEGATIVE_INFINITY;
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

  /**
   * A cardinality constraint that does not count every value of the tokens: a token on an uncounted
   * value still pays its cost, so the cost row of its group must price that value too. Pricing only
   * the counted values cut off every assignment that used an uncounted facility.
   */
  @Test
  void uncountedValuesKeepTheirCost() throws IOException {
    String tokens =
        """
        var 1..3: x1;
        var 1..3: x2;
        var 1..3: x3;
        var 1..3: x4;
        var 0..4: n1;
        var 0..4: n2;
        var 1..6: c1;
        var 1..6: c2;
        var 1..6: c3;
        var 1..6: c4;
        var 0..24: obj:: output_var;
        array [1..4] of var int: x:: output_array([1..4]) = [x1,x2,x3,x4];
        constraint array_int_element(x1,[5,5,1],c1);
        constraint array_int_element(x2,[5,5,1],c2);
        constraint array_int_element(x3,[6,6,2],c3);
        constraint array_int_element(x4,[6,6,2],c4);
        constraint jacop_count_values([x1,x2,x3,x4],[1,2],[n1,n2]);
        constraint int_lin_eq([1,1,1,1,-1],[c1,c2,c3,c4,obj],0);
        """;
    String minimize = tokens + "solve minimize obj;\n";
    assertTrue(run(minimize, true, "-debug").contains("% token aggregation"));
    assertEquals("obj = 6;", objective(run(minimize, true, "--lcg", "off")));
    assertEquals("obj = 6;", objective(run(minimize, true)));
    String bounded = tokens + "constraint int_le(obj,14);\nsolve satisfy;\n";
    Set<String> expected = solutions(run(bounded, false, "-a", "--lcg", "off"));
    assertEquals(33, expected.size());
    assertEquals(expected, solutions(run(bounded, true, "-a", "--lcg", "off")));
    assertEquals(expected, solutions(run(bounded, true, "-a")));

    Random random = new Random(76);
    int trials = Integer.getInteger("tokenAggregation.trials", 40);
    for (int trial = 0; trial < trials; trial++) {
      boolean optimize = trial % 2 == 0;
      String model = dropCountedValues(random, randomModel(random, 3, 3, 3, optimize));
      if (optimize) {
        String off = run(model, false, "-s");
        for (String mode : new String[] {"-s", "-f"}) {
          assertEquals(
              objective(off), objective(run(model, true, mode)), "trial " + trial + "\n" + model);
        }
      } else {
        Set<String> all = solutions(run(model, false, "-a", "--lcg", "off"));
        assertEquals(
            all,
            solutions(run(model, true, "-a", "--lcg", "off")),
            "trial " + trial + "\n" + model);
        assertEquals(all, solutions(run(model, true, "-a")), "trial " + trial + " lcg\n" + model);
      }
    }
  }

  // the model with the cardinality constraint counting only some of the facilities
  private static String dropCountedValues(Random random, String model) {
    String head = "constraint jacop_count_values([";
    int start = model.indexOf(head);
    int end = model.indexOf('\n', start);
    String[] parts = model.substring(start + head.length(), end - ");".length()).split("\\],\\[");
    String[] values = parts[1].split(",");
    String[] counters = parts[2].replace("]", "").split(",");
    List<String> keptValues = new ArrayList<>();
    List<String> keptCounters = new ArrayList<>();
    int dropped = random.nextInt(values.length);
    int kept = (dropped + 1 + random.nextInt(values.length - 1)) % values.length;
    for (int k = 0; k < values.length; k++) {
      if (k == kept || k != dropped && random.nextBoolean()) {
        keptValues.add(values[k]);
        keptCounters.add(counters[k]);
      }
    }
    String count =
        head
            + parts[0]
            + "],["
            + String.join(",", keptValues)
            + "],["
            + String.join(",", keptCounters)
            + "]);";
    return model.substring(0, start) + count + model.substring(end);
  }

  /**
   * A cost group counts every value of its cost array that a token can take, so the limit on the
   * counters of one cardinality constraint counts those too: two groups over cost arrays of 100,001
   * values need 200,002 counters, though the cardinality constraint counts 2 values.
   */
  @Test
  void uncountedValuesCountAgainstTheLimitOfCounters() throws IOException {
    int n = 100_001;
    StringBuilder fzn = new StringBuilder();
    for (int t = 0; t < 4; t++) {
      fzn.append("var 1..").append(n).append(": x").append(t).append(";\n");
      fzn.append("var 0..9: c").append(t).append(";\n");
    }
    fzn.append("var 0..4: n1;\nvar 0..4: n2;\nvar 0..40: obj :: output_var;\n");
    for (int t = 0; t < 4; t++) {
      fzn.append("constraint array_int_element(x").append(t).append(",[9,9");
      for (int v = 3; v <= n; v++) {
        fzn.append(v == n - t / 2 ? ",1" : ",5");
      }
      fzn.append("],c").append(t).append(");\n");
    }
    fzn.append("constraint jacop_count_values([x0,x1,x2,x3],[1,2],[n1,n2]);\n");
    fzn.append("constraint int_lin_eq([1,1,1,1,-1],[c0,c1,c2,c3,obj],0);\n");
    fzn.append("solve minimize obj;\n");
    String out = run(fzn.toString(), true, "-debug");
    assertFalse(out.contains("% token aggregation"), out);
    assertEquals("obj = 4;", objective(out));
  }
}
