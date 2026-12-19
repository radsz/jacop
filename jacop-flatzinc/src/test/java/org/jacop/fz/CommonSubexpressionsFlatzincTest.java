/*
 * CommonSubexpressionsFlatzincTest.java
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
import java.util.List;
import java.util.Random;
import java.util.TreeSet;
import java.util.function.IntFunction;
import java.util.function.Supplier;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Random models in which constraints compute the same function of the same inputs, as MiniZinc
 * leaves them after its own aliasing: merging their outputs and removing duplicates must keep every
 * solution and every optimum.
 */
class CommonSubexpressionsFlatzincTest {

  private static final Pattern OBJECTIVE = Pattern.compile("solve (?:minimize|maximize) (v\\d+);");

  private static final String PROPERTY = "org.jacop.fz.cse";

  @TempDir Path tmp;

  private static String randomModel(Random random, boolean optimise) {
    StringBuilder fzn = new StringBuilder();
    int n = 3 + random.nextInt(2);
    for (int i = 0; i < n; i++) {
      fzn.append("var 0..").append(2 + random.nextInt(2)).append(": x").append(i);
      fzn.append(":: output_var;\n");
    }
    List<String> constraints = new ArrayList<>();
    List<String> bools = new ArrayList<>();
    List<String> ints = new ArrayList<>();
    int k = 4 + random.nextInt(5);
    for (int c = 0; c < k; c++) {
      // inputs from a small pool, so that the same function of the same inputs comes again
      String x = "x" + random.nextInt(2);
      String y = "x" + (1 + random.nextInt(2));
      String b = "b" + c;
      String r = "r" + c;
      switch (random.nextInt(8)) {
        case 0 -> {
          constraints.add("constraint int_eq_reif(" + x + "," + y + "," + b + ")");
          bools.add(b);
        }
        case 1 -> {
          constraints.add("constraint int_le_reif(" + x + "," + y + "," + b + ")");
          bools.add(b);
        }
        case 2 -> {
          constraints.add("constraint int_ne_reif(" + y + "," + x + "," + b + ")");
          bools.add(b);
        }
        case 3 -> {
          constraints.add(
              "constraint int_lin_le_reif([1,-1],["
                  + x
                  + ","
                  + y
                  + "],"
                  + random.nextInt(2)
                  + ","
                  + b
                  + ")");
          bools.add(b);
        }
        case 4 -> {
          constraints.add("constraint int_plus(" + x + "," + y + "," + r + ")");
          ints.add(r);
        }
        case 5 -> {
          constraints.add("constraint int_max(" + y + "," + x + "," + r + ")");
          ints.add(r);
        }
        case 6 -> {
          constraints.add("constraint int_le(" + x + "," + y + ")");
          constraints.add("constraint int_le(" + x + "," + y + ")");
        }
        default -> {
          constraints.add("constraint int_times(" + x + "," + y + "," + r + ")");
          ints.add(r);
        }
      }
    }
    // connectives over the reified outputs, which become equal after merging
    for (int c = 0; c + 1 < bools.size() && c < 3; c++) {
      String a = bools.get(random.nextInt(bools.size()));
      String b = bools.get(random.nextInt(bools.size()));
      constraints.add("constraint bool_and(" + a + "," + b + ",a" + c + ")");
      constraints.add("constraint bool_and(" + b + "," + a + ",a" + c + "x)");
      constraints.add("constraint bool_clause([a" + c + ",a" + c + "x],[" + a + "])");
      fzn.append("var bool: a").append(c).append(";\nvar bool: a").append(c).append("x;\n");
    }
    // equalities left in the model
    if (bools.size() >= 2 && random.nextBoolean()) {
      constraints.add("constraint bool_eq(" + bools.get(0) + "," + bools.get(1) + ")");
    }
    if (ints.size() >= 2 && random.nextBoolean()) {
      constraints.add(
          "constraint int_lin_eq([1,-1],["
              + ints.get(0)
              + ","
              + ints.get(ints.size() - 1)
              + "],0)");
    }
    if (!bools.isEmpty() && random.nextInt(3) == 0) {
      constraints.add("constraint array_bool_or([" + bools.get(0) + "],o)");
      constraints.add("constraint bool_clause([o],[" + bools.get(bools.size() - 1) + "])");
      fzn.append("var bool: o;\n");
    }
    // the integers of the Booleans, summed with the integer outputs
    List<String> terms = new ArrayList<>(ints);
    for (int i = 0; i < bools.size(); i++) {
      constraints.add("constraint bool2int(" + bools.get(i) + ",i" + i + ")");
      fzn.append("var 0..1: i").append(i).append(";\n");
      terms.add("i" + i);
    }
    for (String b : bools) {
      fzn.append("var bool: ").append(b).append(random.nextInt(4) == 0 ? ":: output_var" : "");
      fzn.append(";\n");
    }
    for (String r : ints) {
      fzn.append("var 0..9: ").append(r).append(";\n");
    }
    if (!terms.isEmpty()) {
      int[] a = IntStream.range(0, terms.size()).map(i -> 1 + random.nextInt(2)).toArray();
      String sum =
          "constraint int_lin_le("
              + Arrays.toString(a).replace(" ", "")
              + ","
              + terms.stream().collect(Collectors.joining(",", "[", "]"))
              + ","
              + (terms.size() + random.nextInt(4 * terms.size()))
              + ")";
      constraints.add(sum);
    }
    if (optimise) {
      fzn.append("var -100..100: obj:: output_var;\n");
    }
    constraints.forEach(c -> fzn.append(c).append(";\n"));
    if (optimise) {
      List<String> all = new ArrayList<>(terms);
      for (int i = 0; i < n; i++) {
        all.add("x" + i);
      }
      int[] a =
          IntStream.range(0, all.size() + 1)
              .map(i -> i == all.size() ? -1 : random.nextInt(5) - 2)
              .toArray();
      all.add("obj");
      fzn.append("constraint int_lin_eq(")
          .append(Arrays.toString(a).replace(" ", ""))
          .append(",")
          .append(all.stream().collect(Collectors.joining(",", "[", "]")))
          .append(",0);\n");
      fzn.append(random.nextBoolean() ? "solve maximize obj;\n" : "solve minimize obj;\n");
    } else {
      fzn.append("solve satisfy;\n");
    }
    return fzn.toString();
  }

  @Test
  void mergingKeepsAllSolutions() throws IOException {
    Random random = new Random(43);
    int merged = 0;
    int trials = Integer.getInteger("cse.trials", 300);
    for (int trial = 0; trial < trials; trial++) {
      String model = randomModel(random, false);
      String on = run(model, true, "-a", "-debug");
      merged += on.contains("% common subexpressions") ? 1 : 0;
      String off = run(model, false, "-a");
      assertEquals(solutions(off), solutions(on), "trial " + trial + "\n" + model + "\n" + on);
    }
    assertTrue(merged > trials / 2, "merged " + merged);
  }

  @Test
  void mergingKeepsOptima() throws IOException {
    Random random = new Random(44);
    int trials = Integer.getInteger("cse.trials", 300) * 2 / 3;
    for (int trial = 0; trial < trials; trial++) {
      String model = randomModel(random, true);
      String expected = optimum(run(model, false, "--lcg", "off"));
      for (String[] options :
          List.of(
              new String[] {"--lcg", "off"}, new String[] {"--lcg", "on"}, new String[] {"-f"})) {
        assertEquals(
            expected,
            optimum(run(model, true, options)),
            "trial " + trial + " " + Arrays.toString(options) + "\n" + model);
      }
    }
  }

  @Test
  void equalReificationsBecomeOne() throws IOException {
    String model =
        """
        var 0..3: x:: output_var;
        var 0..3: y:: output_var;
        var bool: b1;
        var bool: b2;
        var 0..1: i1;
        var 0..1: i2;
        constraint int_eq_reif(x,y,b1);
        constraint int_eq_reif(y,x,b2);
        constraint bool2int(b1,i1);
        constraint bool2int(b2,i2);
        constraint int_lin_le([1,1],[i1,i2],1);
        solve satisfy;
        """;
    String out = run(model, true, "-a", "-debug");
    assertTrue(out.contains("% common subexpressions: 1 outputs merged"), out);
    // i1 + i2 <= 1 with i1 = i2 means x != y
    assertEquals(12, solutions(out), out);
    assertEquals(12, solutions(run(model, false, "-a")));
  }

  /** An int_eq or bool_eq with a constant is neither an equality of two variables nor a key. */
  @Test
  void equalitiesWithConstantsAreKept() throws IOException {
    String model =
        """
        var 0..3: x:: output_var;
        var 0..3: y:: output_var;
        var bool: b:: output_var;
        constraint int_eq(x,2);
        constraint int_eq(2,y);
        constraint bool_eq(b,true);
        constraint int_le(x,y);
        constraint int_le(x,y);
        solve satisfy;
        """;
    String out = run(model, true, "-a", "-debug");
    assertTrue(out.contains("1 duplicate constraints removed"), out);
    assertEquals(1, solutions(out), out);
    assertTrue(out.contains("x = 2;") && out.contains("y = 2;") && out.contains("b = true;"), out);
  }

  /** Clauses and connectives whose arrays mix constants and variables (gfd-schedule). */
  @Test
  void arraysWithConstantsAndVariables() throws IOException {
    String model =
        """
        var bool: a:: output_var;
        var bool: b:: output_var;
        var bool: r1:: output_var;
        var bool: r2:: output_var;
        constraint array_bool_or([a,false,b],r1);
        constraint array_bool_or([b,a,false],r2);
        constraint bool_clause([a,true],[b]);
        constraint bool_clause([true,a],[b]);
        solve satisfy;
        """;
    String out = run(model, true, "-a", "-debug");
    assertTrue(out.contains("% common subexpressions: 1 outputs merged"), out);
    assertEquals(4, solutions(out), out);
    assertEquals(4, solutions(run(model, false, "-a")));
  }

  /** An element of a float array in a constraint is not an integer variable to count. */
  @Test
  void floatArrayElementsAreSkipped() throws IOException {
    String model =
        """
        array [1..2] of var 0.0..1.0: f:: output_array([1..2]);
        var 0..3: x:: output_var;
        var 0..3: y:: output_var;
        constraint float_lin_eq([1.0,1.0],[f[1],f[2]],1.0);
        constraint float_le(0.5,f[1]);
        constraint int_le(x,y);
        constraint int_le(x,y);
        solve satisfy;
        """;
    String out = run(model, true, "-debug");
    assertTrue(out.contains("1 duplicate constraints removed"), out);
    assertEquals(1, solutions(out), out);
  }

  /**
   * A cumulative, disjunctive or diffn whose arguments come from one small pool of variables and
   * constants, so that one variable plays several roles (a start and a duration, a use and the
   * limit, an origin and a length), with equalities that the front end aliases: the solutions and
   * the optimum must not change with aliasing, LCG or symmetry breaking.
   */
  @Test
  void aliasingKeepsSolutionsOfSchedulingConstraintsWithVariablesInSeveralRoles()
      throws IOException {
    Random random = new Random(45);
    int trials = Integer.getInteger("cse.trials", 300);
    List<String[]> configurations =
        List.of(
            new String[] {"--lcg", "off", "--symmetry", "off"},
            new String[] {"--lcg", "on"},
            new String[] {"--lcg", "on", "--symmetry", "on"});
    for (int trial = 0; trial < trials; trial++) {
      String model = schedulingModel(random, trial % 9);
      Matcher solve = OBJECTIVE.matcher(model);
      boolean optimise = solve.find();
      String objective = optimise ? solve.group(1) : model;
      String expected = null;
      for (String[] configuration : configurations) {
        String[] options = optimise ? configuration : concat(configuration, "-a");
        for (boolean cse : new boolean[] {false, true}) {
          String out = run(model, cse, options);
          String answer = optimise ? lastValue(out, objective) : solutionSet(out);
          if (expected == null) {
            expected = answer;
          } else {
            assertEquals(
                expected,
                answer,
                "trial " + trial + " " + Arrays.toString(options) + " cse " + cse + "\n" + model);
          }
        }
      }
    }
  }

  private static String schedulingModel(Random random, int kind) {
    int nv = 3 + random.nextInt(4);
    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i < nv; i++) {
      int lo = random.nextInt(2);
      int hi = lo + 1 + random.nextInt(3);
      if (random.nextInt(4) == 0) {
        fzn.append("var {").append(lo).append(", ").append(hi + 1).append("}: v").append(i);
      } else {
        fzn.append("var ").append(lo).append("..").append(hi).append(": v").append(i);
      }
      fzn.append(" :: output_var;\n");
    }
    int nb = 3;
    for (int i = 0; i < nb; i++) {
      fzn.append("var bool: b").append(i).append(" :: output_var;\n");
    }
    int n = 2 + random.nextInt(2);
    IntFunction<String> ints =
        k ->
            pool(
                k,
                () -> random.nextInt(4) == 0 ? "" + random.nextInt(3) : "v" + random.nextInt(nv));
    IntFunction<String> bools =
        k ->
            pool(
                k,
                () ->
                    random.nextInt(4) == 0 ? "" + random.nextBoolean() : "b" + random.nextInt(nb));
    String limit = random.nextInt(5) == 0 ? "" + (1 + random.nextInt(2)) : "v" + random.nextInt(nv);
    String c =
        switch (kind) {
          case 0 ->
              "jacop_cumulative("
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + limit
                  + ")";
          case 1 ->
              "jacop_cumulative_optional("
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + limit
                  + ", "
                  + bools.apply(n)
                  + ")";
          case 2 ->
              "jacop_cumulatives("
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(3)
                  + ", "
                  + (random.nextInt(4) != 0)
                  + ", "
                  + random.nextInt(2)
                  + ")";
          case 3 ->
              "jacop_cumulatives_optional("
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(3)
                  + ", "
                  + (random.nextInt(4) != 0)
                  + ", "
                  + random.nextInt(2)
                  + ", "
                  + bools.apply(n)
                  + ")";
          case 4 ->
              "jacop_disjunctive_optional("
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + bools.apply(n)
                  + ")";
          case 5 ->
              "jacop_disjunctive_strict_optional("
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + bools.apply(n)
                  + ")";
          case 6 -> "jacop_diff2(" + ints.apply(4 * n) + ")";
          case 7 ->
              "jacop_diff2_strict("
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ", "
                  + ints.apply(n)
                  + ")";
          default -> {
            int k = 1 + random.nextInt(3);
            yield "jacop_diffn_k("
                + ints.apply(k * n)
                + ", "
                + ints.apply(k * n)
                + ", "
                + k
                + ", "
                + random.nextBoolean()
                + ")";
          }
        };
    fzn.append("constraint ").append(c).append(";\n");
    int equalities = 1 + random.nextInt(2);
    for (int e = 0; e < equalities; e++) {
      int a = random.nextInt(nv);
      int b = random.nextInt(nv);
      if (a == b) {
        b = (a + 1) % nv;
      }
      int t = random.nextInt(10);
      if (t < 6) {
        fzn.append("constraint int_eq(v").append(a).append(", v").append(b).append(");\n");
      } else if (t < 8) {
        fzn.append("constraint int_lin_eq([1, -1], [v")
            .append(a)
            .append(", v")
            .append(b)
            .append("], 0);\n");
      } else {
        fzn.append("constraint bool_eq(b")
            .append(random.nextInt(nb))
            .append(", b")
            .append(random.nextInt(nb))
            .append(");\n");
      }
    }
    int extra = random.nextInt(4);
    for (int e = 0; e < extra; e++) {
      String x = "v" + random.nextInt(nv);
      String y = "v" + random.nextInt(nv);
      String z = "v" + random.nextInt(nv);
      String z2 = "v" + random.nextInt(nv);
      String b = "b" + random.nextInt(nb);
      String b2 = "b" + random.nextInt(nb);
      fzn.append(
          switch (random.nextInt(12)) {
            case 0 -> "constraint int_plus(" + x + ", " + y + ", " + z + ");\n";
            case 1 ->
                "constraint int_max("
                    + x
                    + ", "
                    + y
                    + ", "
                    + z
                    + ");\nconstraint int_max("
                    + y
                    + ", "
                    + x
                    + ", "
                    + z2
                    + ");\n";
            case 2 ->
                "constraint int_times("
                    + x
                    + ", "
                    + y
                    + ", "
                    + z
                    + ");\nconstraint int_times("
                    + x
                    + ", "
                    + y
                    + ", "
                    + z2
                    + ");\n";
            case 3 -> "constraint int_eq_reif(" + x + ", " + y + ", " + b + ");\n";
            case 4 -> "constraint int_eq_reif(" + x + ", " + random.nextInt(3) + ", " + b + ");\n";
            case 5 -> "constraint bool2int(" + b + ", " + x + ");\n";
            case 6 ->
                "constraint array_int_element("
                    + x
                    + ", [2, 0, 1, 3], "
                    + z
                    + ");\nconstraint array_int_element("
                    + x
                    + ", [2, 0, 1, 3], "
                    + z2
                    + ");\n";
            case 7 -> "constraint int_lin_eq([1, 1, -1], [" + x + ", " + y + ", " + z + "], 0);\n";
            case 8 ->
                "constraint int_le_reif("
                    + x
                    + ", "
                    + y
                    + ", "
                    + b
                    + ");\nconstraint int_le_reif("
                    + x
                    + ", "
                    + y
                    + ", "
                    + b2
                    + ");\n";
            case 9 -> "constraint int_ne(" + x + ", " + y + ");\n";
            case 10 ->
                "constraint int_min("
                    + x
                    + ", "
                    + y
                    + ", "
                    + z
                    + ");\nconstraint int_min("
                    + x
                    + ", "
                    + y
                    + ", "
                    + z2
                    + ");\n";
            default -> "constraint int_le(" + x + ", " + y + ");\n";
          });
    }
    switch (random.nextInt(6)) {
      case 0 -> fzn.append("solve minimize v").append(random.nextInt(nv)).append(";\n");
      case 1 -> fzn.append("solve maximize v").append(random.nextInt(nv)).append(";\n");
      case 2 ->
          fzn.append("solve :: int_search([v")
              .append(random.nextInt(nv))
              .append(", v")
              .append(random.nextInt(nv))
              .append("], input_order, indomain_max, complete) satisfy;\n");
      default -> fzn.append("solve satisfy;\n");
    }
    return fzn.toString();
  }

  private static String pool(int k, Supplier<String> element) {
    return IntStream.range(0, k)
        .mapToObj(i -> element.get())
        .collect(Collectors.joining(", ", "[", "]"));
  }

  private static String[] concat(String[] options, String option) {
    String[] all = Arrays.copyOf(options, options.length + 1);
    all[options.length] = option;
    return all;
  }

  // the solutions as a sorted set and the final status line
  private static String solutionSet(String out) {
    String[] parts = out.split("----------\\R", -1);
    TreeSet<String> set = new TreeSet<>(Arrays.asList(parts).subList(0, parts.length - 1));
    assertEquals(parts.length - 1, set.size(), "a solution twice\n" + out);
    return set + "|" + parts[parts.length - 1].replaceAll("(?m)^%.*\\R?", "").trim();
  }

  // the value of the objective in the last solution and the final status
  private static String lastValue(String out, String objective) {
    String last = "none";
    for (String line : out.split("\\R")) {
      if (line.startsWith(objective + " = ")) {
        last = line;
      }
    }
    return last
        + "|"
        + (out.contains("==========") ? "optimal" : out.contains("UNSATISFIABLE") ? "unsat" : out);
  }

  private static int solutions(String out) {
    return out.split("----------", -1).length - 1;
  }

  private String run(String model, boolean cse, String... options) throws IOException {
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(fzn, model);
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    String[] args = Arrays.copyOf(options, options.length + 1);
    args[options.length] = fzn.toString();
    System.setProperty(PROPERTY, String.valueOf(cse));
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
      System.clearProperty(PROPERTY);
    }
    return buffer.toString(StandardCharsets.UTF_8);
  }

  // the value of obj in the last solution, or the status when there is none
  private static String optimum(String out) {
    String last = "UNSATISFIABLE";
    for (String line : out.split("\\R")) {
      if (line.startsWith("obj = ")) {
        last = line.substring(line.indexOf('=') + 2, line.length() - 1);
      }
    }
    assertTrue(out.contains("==========") || out.contains("UNSATISFIABLE"), out);
    return last;
  }
}
