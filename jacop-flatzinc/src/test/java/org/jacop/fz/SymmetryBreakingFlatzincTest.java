/*
 * SymmetryBreakingFlatzincTest.java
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
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.IntUnaryOperator;
import java.util.function.LongSupplier;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Checks symmetry breaking in presolve on random models built to have symmetries: a random
 * permutation of the variables, and constraints closed under it. With symmetry breaking a model
 * must stay satisfiable or unsatisfiable, and keep its optimum; presolve runs in checking mode, so
 * every solution is also checked against the loaded model.
 *
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
class SymmetryBreakingFlatzincTest {

  private static final Pattern GENERATORS = Pattern.compile("symmetryGenerators=(\\d+)");
  private static final Pattern OBJECTIVE = Pattern.compile("obj = (-?\\d+);");

  @TempDir Path tmp;

  /**
   * Fails unless a run printed a solution or proved the model unsatisfiable, so that a model the
   * front end rejects (it printed an error on stderr) does not pass every comparison unchecked.
   */
  private static void assertAnswered(String out, String model) {
    assertTrue(
        out.contains("----------") || out.contains("=====UNSATISFIABLE====="),
        "no answer for\n" + model + "\n" + out);
  }

  @Test
  void pigeonholeIsRefutedWithFewFailures() throws IOException {
    int holes = 7;
    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i <= holes; i++) {
      for (int h = 0; h < holes; h++) {
        fzn.append("var bool: p_").append(i).append('_').append(h).append(";\n");
      }
    }
    for (int i = 0; i <= holes; i++) {
      List<String> row = new ArrayList<>();
      for (int h = 0; h < holes; h++) {
        row.add("p_" + i + "_" + h);
      }
      fzn.append("constraint bool_clause([").append(String.join(",", row)).append("],[]);\n");
    }
    for (int h = 0; h < holes; h++) {
      for (int i = 0; i <= holes; i++) {
        for (int j = i + 1; j <= holes; j++) {
          fzn.append("constraint bool_clause([],[p_")
              .append(i)
              .append('_')
              .append(h)
              .append(",p_")
              .append(j)
              .append('_')
              .append(h)
              .append("]);\n");
        }
      }
    }
    fzn.append("solve satisfy;\n");
    String model = fzn.toString();

    String off =
        FlatzincTestRunner.run(
            tmp, model, "--search-statistics", "--presolve", "on", "--symmetry", "off");
    String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--presolve", "check");
    assertTrue(off.contains("=====UNSATISFIABLE====="), off);
    assertTrue(on.contains("=====UNSATISFIABLE====="), on);
    // the pigeons and the holes are interchangeable: 7 + 6 generators
    assertEquals(13, generators(on));
    assertTrue(failures(on) * 10 < failures(off), on + "\n" + off);
  }

  @Test
  void readingTheModelCountsInTheTimeGiven() throws IOException {
    // building the graph of a large model took several times the second given to the
    // automorphism search (groupsplitter: 7 s); it now stops when the time is up
    String model =
        """
        array [1..4] of var 1..4: x :: output_array([1..4]);
        constraint jacop_alldiff(x);
        solve satisfy;
        """;
    String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--symmetry", "on");
    assertTrue(on.contains("symmetryConstraints=2"), on);
    String time = System.setProperty("org.jacop.fz.symmetryTime", "0");
    try {
      String out = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--symmetry", "on");
      assertTrue(out.contains("symmetryConstraints=0"), out);
      assertTrue(out.contains("symmetrySearchComplete=false"), out);
      assertTrue(out.contains("time limit"), out);
      assertTrue(out.contains("----------"), out);
    } finally {
      if (time == null) {
        System.clearProperty("org.jacop.fz.symmetryTime");
      } else {
        System.setProperty("org.jacop.fz.symmetryTime", time);
      }
    }
  }

  @Test
  void theTimeEndingAtAnyCheckLeavesTheModelSolved() throws IOException {
    // the time given ran out while the Schreier-Sims cuts were posted, where its check was not
    // caught, and the solver stopped with SymmetryBreaking$OutOfTime (steelmillslab,
    // skill-allocation, ptv and others with -f on a loaded machine); the time now ends at each
    // check in turn, on a model whose cuts are implied and on one (a 6-cycle) that gets 3 cuts
    String[] models = {
      """
      array [1..5] of var 1..5: x :: output_array([1..5]);
      constraint jacop_alldiff(x);
      solve satisfy;
      """,
      """
      array [1..6] of var 1..3: x :: output_array([1..6]);
      constraint int_ne(x[1], x[2]);
      constraint int_ne(x[2], x[3]);
      constraint int_ne(x[3], x[4]);
      constraint int_ne(x[4], x[5]);
      constraint int_ne(x[5], x[6]);
      constraint int_ne(x[6], x[1]);
      solve satisfy;
      """
    };
    LongSupplier clock = SymmetryBreaking.clock;
    try {
      for (String model : models) {
        long[] calls = {0};
        SymmetryBreaking.clock =
            () -> {
              calls[0]++;
              return 0;
            };
        String all = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--symmetry", "on");
        assertTrue(all.contains("symmetrySearchComplete=true"), all);
        long checks = calls[0];
        assertTrue(checks > 2, all);
        for (long k = 0; k <= checks; k++) {
          long[] left = {k};
          SymmetryBreaking.clock = () -> left[0]-- > 0 ? 0 : Long.MAX_VALUE / 2;
          String out =
              FlatzincTestRunner.run(tmp, model, "--search-statistics", "--symmetry", "on");
          assertTrue(out.contains("----------"), "time out at check " + k + "\n" + out);
        }
      }
    } finally {
      SymmetryBreaking.clock = clock;
    }
  }

  @Test
  void aHugeTableIsReadWithinTheTimeGiven() throws IOException {
    // groupsplitter: tables of up to 300,000 integers, each the argument of about 30 constraints;
    // one string per tuple element made building the graph take up to 38 s, far past the second
    // given, so its symmetries were never searched
    int tuples = 50_000;
    int tables = 20;
    StringBuilder fzn =
        new StringBuilder("array [1..").append(3 * tuples).append("] of int: t = [");
    for (int i = 0; i < tuples; i++) {
      fzn.append(i > 0 ? "," : "")
          .append(i % 7)
          .append(',')
          .append(i % 11)
          .append(',')
          .append(i / 77);
    }
    fzn.append("];\n");
    for (int k = 0; k < tables; k++) {
      fzn.append("var 0..6: a").append(k).append(";\nvar 0..10: b").append(k).append(";\n");
      fzn.append("var 0..").append((tuples - 1) / 77).append(": c").append(k).append(";\n");
    }
    for (int k = 0; k < tables; k++) {
      fzn.append("constraint jacop_table_int([a").append(k).append(",b").append(k);
      fzn.append(",c").append(k).append("], t);\n");
    }
    fzn.append("solve satisfy;\n");
    String out =
        FlatzincTestRunner.run(tmp, fzn.toString(), "--search-statistics", "--symmetry", "on");
    assertFalse(out.contains("time limit"), out);
    assertTrue(out.contains("symmetrySearchComplete=true"), out);
    // the tables are interchangeable: one orbitope of 20 columns
    assertTrue(out.contains("symmetryOrbitopes=1"), out);
    assertTrue(out.contains("----------"), out);
  }

  @Test
  void modelLexLeadersKeyAHugeTableOnce() throws IOException {
    // Benzenoide (XCSP 2023): a table of four million tuples on 728 constraints and lex-leader
    // constraints in the model; the key of each constraint spelt out every tuple, 70 MB each, and
    // the keys of all constraints did not fit in 12 GB. Here 40 scopes of a table of 200,000
    // tuples and lex-leader constraints for the swaps of the first scope with the others: each
    // swap maps the model onto itself, and every constraint is keyed under each of them.
    int tuples = 200_000;
    int tables = 40;
    StringBuilder fzn =
        new StringBuilder("array [1..").append(3 * tuples).append("] of int: t = [");
    for (int i = 0; i < tuples; i++) {
      fzn.append(i > 0 ? "," : "")
          .append(i % 7)
          .append(',')
          .append(i % 11)
          .append(',')
          .append(i / 77);
    }
    fzn.append("];\n");
    for (int k = 0; k < tables; k++) {
      fzn.append("var 0..6: a").append(k).append(":: output_var;\nvar 0..10: b").append(k);
      fzn.append(";\nvar 0..").append((tuples - 1) / 77).append(": c").append(k).append(";\n");
    }
    for (int k = 0; k < tables; k++) {
      fzn.append("constraint jacop_table_int([a").append(k).append(",b").append(k);
      fzn.append(",c").append(k).append("], t);\n");
    }
    // lex-leader constraints for the swaps of the first scope with each other scope
    List<String> all = new ArrayList<>();
    for (int k = 0; k < tables; k++) {
      all.addAll(List.of("a" + k, "b" + k, "c" + k));
    }
    for (int k = 1; k < tables; k++) {
      List<String> swapped = new ArrayList<>(all);
      Collections.swap(swapped, 0, 3 * k);
      Collections.swap(swapped, 1, 3 * k + 1);
      Collections.swap(swapped, 2, 3 * k + 2);
      fzn.append("constraint jacop_lex_lesseq_int([").append(String.join(",", all));
      fzn.append("],[").append(String.join(",", swapped)).append("]);\n");
    }
    fzn.append("solve satisfy;\n");
    long start = System.nanoTime();
    String out =
        FlatzincTestRunner.run(tmp, fzn.toString(), "--search-statistics", "--symmetry", "on");
    long seconds = (System.nanoTime() - start) / 1_000_000_000L;
    assertTrue(out.contains("----------"), out);
    assertTrue(seconds < 60, seconds + " s");
  }

  @Test
  void tablesWithTheSameTuplesAreInterchangeable() throws IOException {
    // an array of constants is one key in the graph, the same for arrays with the same elements,
    // given by name or written out
    String model =
        """
        array [1..6] of int: t1 = [1,2, 2,3, 3,1];
        array [1..6] of int: t2 = [1,2, 2,3, 3,1];
        var 1..3: x1;
        var 1..3: x2;
        var 1..3: y1;
        var 1..3: y2;
        var 1..3: z1;
        var 1..3: z2;
        constraint jacop_table_int([x1,x2], t1);
        constraint jacop_table_int([y1,y2], t2);
        constraint jacop_table_int([z1,z2], T);
        solve satisfy;
        """;
    String same = model.replace("T)", "[1,2,2,3,3,1])");
    String out = FlatzincTestRunner.run(tmp, same, "--search-statistics", "--symmetry", "on");
    assertEquals(2, generators(out), out);
    // a table with other tuples is not interchangeable with the others
    String other = model.replace("T)", "[1,1,2,2,3,3])");
    out = FlatzincTestRunner.run(tmp, other, "--search-statistics", "--symmetry", "on");
    assertEquals(1, generators(out), out);
  }

  @Test
  void aVariableDeclaredAsAnotherIsTheSameVariable() throws IOException {
    // XCSP3 Cryptanalysis-4-12-128: c and d are declared as a and b, which the front end posts as
    // c = a and d = b; without these equalities in the graph, c and d looked interchangeable and
    // c <= d removed every solution (a = c = true in all of them): wrong UNSAT
    String model =
        """
        var bool: a;
        var bool: b;
        var bool: e;
        var bool: c :: output_var = a;
        var bool: d :: output_var = b;
        var 0..1: x1;
        var 0..1: x2;
        constraint bool2int(c, x1);
        constraint bool2int(d, x2);
        constraint int_lin_eq([1, 1], [x1, x2], 1);
        constraint bool_clause([a, e], []);
        constraint bool_clause([a], [e]);
        solve satisfy;
        """;
    for (String lcg : new String[] {"on", "off"}) {
      String out = FlatzincTestRunner.run(tmp, model, "--symmetry", "on", "--lcg", lcg);
      assertTrue(out.contains("c = true;"), lcg + "\n" + out);
    }
  }

  @Test
  void aSearchForTheLargestValuesMeetsTheLargestSolutionFirst() throws IOException {
    // any two of the four may be 1; the search tries 1 first, so it meets x = [1, 1, 0, 0] first,
    // which the lex-leader constraints must keep
    String model =
        """
        array [1..4] of var 0..1: x :: output_array([1..4]);
        constraint int_lin_le([1,1,1,1], x, 2);
        constraint int_lin_le([-1,-1,-1,-1], x, -2);
        solve :: int_search(x, input_order, indomain_max, complete) satisfy;
        """;
    String out = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--symmetry", "on");
    assertTrue(out.contains("x = array1d(1..4, [1, 1, 0, 0]);"), out);
    assertTrue(out.contains("failures=0"), out);
    assertTrue(generators(out) > 0, out);
  }

  /**
   * The model with a search annotation over its x variables that tries the largest values first.
   */
  private static String largestFirst(String model) {
    List<String> xs = new ArrayList<>();
    Matcher m = Pattern.compile("var [^:]+: (x\\d+)").matcher(model);
    while (m.find()) {
      xs.add(m.group(1));
    }
    return model.replace(
        "solve ",
        "solve :: int_search(["
            + String.join(",", xs)
            + "], input_order, indomain_max, complete) ");
  }

  @Test
  void freeSearchLeavesTheMachinesOfAMakespanUnordered() throws IOException {
    // identical machines with the largest load minimized (P||Cmax): value precedence on the
    // machines multiplied the failures of --lcg -f, so free search leaves it out
    String model =
        """
        array [1..6] of var 1..3: mc :: output_array([1..6]);
        array [1..3] of var 0..30: load;
        var 0..30: makespan :: output_var;
        constraint jacop_bin_packing(mc, load, [7, 6, 5, 4, 3, 3], 1);
        constraint jacop_maximum(makespan, load);
        solve :: int_search(mc, first_fail, indomain_min, complete) minimize makespan;
        """;
    String annotated =
        FlatzincTestRunner.run(tmp, model, "--search-statistics", "--symmetry", "on");
    assertTrue(annotated.contains("symmetryValuePrecedences=1"), annotated);
    for (String[] options :
        new String[][] {
          {"--search-statistics", "-f", "--symmetry", "on"},
          {"--search-statistics", "-f", "--lcg", "--symmetry", "on"}
        }) {
      String free = FlatzincTestRunner.run(tmp, model, options);
      assertTrue(free.contains("symmetryValuePrecedences=0"), free);
      assertEquals(10, objective(free, "makespan"), free);
    }
    assertEquals(10, objective(annotated, "makespan"), annotated);
  }

  @Test
  void allSolutionsOfASatisfactionProblemAreKept() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_ne(x, y);
        solve satisfy;
        """;
    String out =
        FlatzincTestRunner.run(tmp, model, "-a", "--search-statistics", "--presolve", "check");
    assertEquals(6, FlatzincTestRunner.solutions(out).size(), out);
    assertFalse(out.contains("symmetryGenerators"), out);
  }

  @Test
  void randomSymmetricModelsKeepSatisfiabilityAndOptimum() throws IOException {
    Random random = new Random(5);
    int trials = Integer.getInteger("symmetry.trials", 300);
    int broken = 0;
    for (int trial = 0; trial < trials; trial++) {
      boolean optimise = random.nextBoolean();
      String model = randomModel(random, optimise);
      String off = FlatzincTestRunner.run(tmp, model, "--presolve", "off");
      assertAnswered(off, model);
      String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--presolve", "check");
      String what = "trial " + trial + "\n" + model + "\n" + on;
      boolean unsat = off.contains("=====UNSATISFIABLE=====");
      assertEquals(unsat, on.contains("=====UNSATISFIABLE====="), what);
      if (optimise && !unsat) {
        assertEquals(objective(off), objective(on), what);
      }
      // without presolve, as fzn-jacop runs by default; compared with LCG without symmetry
      // breaking
      String lcgOff = FlatzincTestRunner.run(tmp, model, "--symmetry", "off", "--lcg");
      String lcgOn = FlatzincTestRunner.run(tmp, model, "--symmetry", "on", "--lcg");
      // a search for the largest values first keeps the largest solution of each orbit
      if (trial % 2 == 0) {
        lcgOn = FlatzincTestRunner.run(tmp, largestFirst(model), "--symmetry", "on", "--lcg");
      }
      boolean lcgUnsat = lcgOff.contains("=====UNSATISFIABLE=====");
      assertEquals(lcgUnsat, lcgOn.contains("=====UNSATISFIABLE====="), what + "\n" + lcgOn);
      if (optimise && !lcgUnsat) {
        assertEquals(objective(lcgOff), objective(lcgOn), what + "\n" + lcgOn);
      }
      if (generators(on) > 0) {
        broken++;
      }
    }
    assertTrue(broken > trials / 3, "broken " + broken);
  }

  /**
   * Schreier-Sims cuts (org.jacop.fz.symmetry.schreierSims=on) keep the lexicographically smallest
   * (or largest) solution the other symmetry breaking constraints keep, so the random models of the
   * tests above stay satisfiable or unsatisfiable and keep their optimum, with LCG reasons checked.
   */
  @Test
  void schreierSimsCutsKeepSatisfiabilityAndOptimum() throws IOException {
    Random random = new Random(Long.getLong("symmetry.seed", 17));
    int trials = Integer.getInteger("symmetry.trials", 300) / 2;
    int cut = 0;
    String old = System.setProperty("org.jacop.fz.symmetry.schreierSims", "on");
    System.setProperty("jacop.lcg.check", "true");
    try {
      for (int trial = 0; trial < trials; trial++) {
        boolean optimise = random.nextBoolean();
        int kind = trial % 3;
        String model =
            switch (kind) {
              case 0 -> randomModel(random, optimise);
              case 1 -> randomValueModel(random, optimise);
              default -> randomMatrixModel(random, optimise);
            };
        String off = FlatzincTestRunner.run(tmp, model, "--presolve", "off");
        assertAnswered(off, model);
        // the LCG arms of variable-symmetric models are compared with LCG without symmetry breaking
        String lcgOff =
            kind == 0 ? FlatzincTestRunner.run(tmp, model, "--symmetry", "off", "--lcg") : off;
        String what = "trial " + trial + "\n" + model;
        String[][] arms = {
          {"--search-statistics", "--presolve", "check"},
          {"--search-statistics", "--lcg", "--symmetry", "on"},
          {"--search-statistics", "-f", "--symmetry", "on"},
          {"largest", "--search-statistics", "--lcg", "--symmetry", "on"},
        };
        for (String[] arm : arms) {
          boolean largest = arm[0].equals("largest");
          String[] options = largest ? Arrays.copyOfRange(arm, 1, arm.length) : arm;
          if (kind == 0 && options[1].equals("-f")) {
            continue;
          }
          String base = options[1].equals("--presolve") ? off : lcgOff;
          String on;
          try {
            on = FlatzincTestRunner.run(tmp, largest ? largestFirst(model) : model, options);
          } catch (RuntimeException e) {
            throw new AssertionError(what + "\n" + String.join(" ", arm), e);
          }
          String why = what + "\n" + String.join(" ", arm) + "\n" + on;
          boolean unsat = base.contains("=====UNSATISFIABLE=====");
          assertEquals(unsat, on.contains("=====UNSATISFIABLE====="), why);
          if (optimise && !unsat) {
            assertEquals(objective(base, "obj"), objective(on, "obj"), why);
          }
          Matcher m = Pattern.compile("symmetrySchreierSimsCuts=(\\d+)").matcher(on);
          if (m.find() && Integer.parseInt(m.group(1)) > 0) {
            cut++;
          }
        }
      }
    } finally {
      System.clearProperty("jacop.lcg.check");
      if (old == null) {
        System.clearProperty("org.jacop.fz.symmetry.schreierSims");
      } else {
        System.setProperty("org.jacop.fz.symmetry.schreierSims", old);
      }
    }
    assertTrue(cut > 0, "cuts posted in " + cut);
  }

  @Test
  void randomSetModelsKeepSatisfiabilityAndOptimum() throws IOException {
    Random random = new Random(Long.getLong("symmetry.seed", 17));
    int trials = Integer.getInteger("symmetry.trials", 300) / 2;
    int broken = 0;
    for (int trial = 0; trial < trials; trial++) {
      boolean optimise = random.nextBoolean();
      String model = randomSetModel(random, optimise);
      String what = "trial " + trial + "\n" + model;
      String off = FlatzincTestRunner.run(tmp, model, "--symmetry", "off");
      assertAnswered(off, model);
      boolean unsat = off.contains("=====UNSATISFIABLE=====");
      for (String[] options :
          new String[][] {
            {"--search-statistics", "--symmetry", "on"},
            {"--search-statistics", "--symmetry", "on", "-f"},
            {"--search-statistics", "--symmetry", "on", "--lcg"},
          }) {
        String on = FlatzincTestRunner.run(tmp, model, options);
        String why = what + "\n" + String.join(" ", options) + "\n" + on;
        assertEquals(unsat, on.contains("=====UNSATISFIABLE====="), why);
        if (optimise && !unsat) {
          assertEquals(objective(off, "obj"), objective(on, "obj"), why);
        }
        if (options.length == 3 && generators(on) > 0) {
          broken++;
        }
      }
    }
    assertTrue(broken > trials / 4, "broken " + broken);
  }

  @Test
  void elementsOfSetsAreInterchangeableValues() throws IOException {
    // monomatch (MiniZinc Challenge 2021) with n = 3: 12 cards of 3 symbols out of 13, every two
    // sharing exactly one symbol. Cards and symbols are both interchangeable: a row and a column
    // orbitope of the card-symbol matrix. At most 7 such cards exist, so the model is UNSAT.
    String fzn = monomatch(3, 12);
    String out = FlatzincTestRunner.run(tmp, fzn, "--search-statistics", "--symmetry", "on", "-f");
    // 11 generators permute the cards, 12 the symbols
    assertEquals(23, generators(out), out);
    assertTrue(out.contains("symmetryOrbitopes=2"), out);
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    // with 7 cards it is the Fano plane, which the symmetry breaking keeps
    out = FlatzincTestRunner.run(tmp, monomatch(3, 7), "--search-statistics", "--symmetry", "on");
    assertEquals(18, generators(out), out);
    assertTrue(out.contains("----------"), out);
  }

  /**
   * The monomatch model of order n with m cards, as MiniZinc flattens it for JaCoP: the cards,
   * their cardinalities, the pairwise intersections and their cardinalities, then all_different.
   */
  private static String monomatch(int n, int m) {
    int items = n * n + n + 1;
    StringBuilder v = new StringBuilder();
    StringBuilder cards = new StringBuilder("[");
    StringBuilder cardinalities = new StringBuilder();
    StringBuilder meets = new StringBuilder();
    StringBuilder ones = new StringBuilder();
    StringBuilder different = new StringBuilder();
    for (int i = 0; i < m; i++) {
      v.append("var set of 1..").append(items).append(": s").append(i).append(";\n");
      cards.append(i > 0 ? "," : "").append("s").append(i);
      cardinalities.append("constraint set_card(s").append(i).append(",").append(n);
      cardinalities.append(");\n");
    }
    for (int i = 0; i < m; i++) {
      for (int j = i + 1; j < m; j++) {
        String x = "x" + i + "_" + j;
        v.append("var set of 1..").append(items).append(": ").append(x);
        v.append(" ::var_is_introduced :: is_defined_var;\n");
        meets.append("constraint set_intersect(s").append(i).append(",s").append(j);
        meets.append(",").append(x).append(") :: defines_var(").append(x).append(");\n");
        ones.append("constraint set_card(").append(x).append(",1);\n");
        different.append("constraint set_ne(s").append(i).append(",s").append(j);
        different.append(");\n");
      }
    }
    cards.append("]");
    return v.toString()
        + "array [1.."
        + m
        + "] of var set of 1.."
        + items
        + ": cards :: output_array([1.."
        + m
        + "]) = "
        + cards
        + ";\n"
        + cardinalities
        + meets
        + ones
        + different
        + "solve :: set_search(cards, input_order, indomain_min, complete) satisfy;\n";
  }

  @Test
  void randomSetValueModelsKeepSatisfiabilityAndOptimum() throws IOException {
    Random random = new Random(Long.getLong("symmetry.seed", 23));
    int trials = Integer.getInteger("symmetry.trials", 300) / 2;
    int broken = 0;
    for (int trial = 0; trial < trials; trial++) {
      boolean optimise = random.nextBoolean();
      String model = randomSetValueModel(random, optimise);
      String what = "trial " + trial + "\n" + model;
      String off = FlatzincTestRunner.run(tmp, model, "--symmetry", "off");
      assertAnswered(off, model);
      boolean unsat = off.contains("=====UNSATISFIABLE=====");
      for (String[] options :
          new String[][] {
            {"--search-statistics", "--symmetry", "on"},
            {"--search-statistics", "--symmetry", "on", "-f"},
            {"--search-statistics", "--symmetry", "on", "--lcg"},
          }) {
        String on = FlatzincTestRunner.run(tmp, model, options);
        String why = what + "\n" + String.join(" ", options) + "\n" + on;
        assertEquals(unsat, on.contains("=====UNSATISFIABLE====="), why);
        if (optimise && !unsat) {
          assertEquals(objective(off, "obj"), objective(on, "obj"), why);
        }
        if (options.length == 3 && generators(on) > 0) {
          broken++;
        }
      }
    }
    assertTrue(broken > trials / 8, "broken " + broken);
  }

  /**
   * Set variables over upper bounds that differ in some values, joined by set operations and
   * comparisons whose results are bounded in cardinality. Some models also fix elements, compare
   * sets lexicographically, give a constant set or link an element to an integer, which keeps
   * values (or the whole group) in place. The objective is the weighted cardinality of a set or the
   * sum of the cardinalities.
   */
  private static String randomSetValueModel(Random random, boolean optimise) {
    int n = 3 + random.nextInt(3);
    int k = 3 + random.nextInt(3);
    StringBuilder m = new StringBuilder();
    StringBuilder c = new StringBuilder();
    for (int i = 0; i < k; i++) {
      // most sets range over 1..n, some miss a value
      int miss = random.nextInt(3) == 0 ? 1 + random.nextInt(n) : 0;
      StringBuilder lub = new StringBuilder("{");
      for (int e = 1, first = 1; e <= n; e++) {
        if (e != miss) {
          lub.append(first == 1 ? "" : ",").append(e);
          first = 0;
        }
      }
      lub.append("}");
      m.append("var set of ").append(lub).append(": s").append(i).append(";\n");
      int lo = random.nextInt(n);
      m.append("var ").append(lo).append("..").append(lo + random.nextInt(2)).append(": c");
      m.append(i).append(";\n");
      c.append("constraint set_card(s").append(i).append(",c").append(i).append(");\n");
    }
    int aux = 0;
    String[] ops = {"set_intersect", "set_union", "set_diff", "set_symdiff"};
    for (int i = 0; i < k; i++) {
      for (int j = i + 1; j < k; j++) {
        switch (random.nextInt(5)) {
          case 0, 1 -> {
            String x = "x" + aux++;
            m.append("var set of 1..").append(n).append(": ").append(x).append(";\n");
            m.append("var 0..").append(1 + random.nextInt(2)).append(": d").append(x);
            m.append(";\n");
            c.append("constraint ").append(ops[random.nextInt(ops.length)]).append("(s");
            c.append(i).append(",s").append(j).append(",").append(x).append(");\n");
            c.append("constraint set_card(").append(x).append(",d").append(x).append(");\n");
          }
          case 2 -> c.append("constraint set_ne(s").append(i).append(",s").append(j).append(");\n");
          case 3 -> {
            String b = "b" + aux++;
            m.append("var bool: ").append(b).append(";\n");
            c.append("constraint set_subset_reif(s").append(i).append(",s").append(j);
            c.append(",").append(b).append(");\n");
          }
          default -> {
            // the pair is left unconstrained
          }
        }
      }
    }
    // what keeps values in place
    switch (random.nextInt(6)) {
      case 0 ->
          c.append("constraint set_in(")
              .append(1 + random.nextInt(n))
              .append(",s")
              .append(random.nextInt(k))
              .append(");\n");
      case 1 ->
          c.append("constraint set_le(s")
              .append(random.nextInt(k))
              .append(",s")
              .append(random.nextInt(k))
              .append(");\n");
      case 2 ->
          c.append("constraint set_eq(s")
              .append(random.nextInt(k))
              .append(",{")
              .append(1 + random.nextInt(n))
              .append("});\n");
      case 3 -> {
        m.append("var 1..").append(n).append(": y;\n");
        c.append("constraint set_in(y,s").append(random.nextInt(k)).append(");\n");
      }
      default -> {
        // nothing keeps the values in place
      }
    }
    // the objective weighs the elements of one set: the weights keep values apart
    m.append("var 0..").append(n * n + k * n).append(": obj :: output_var;\n");
    StringBuilder vs = new StringBuilder("[");
    StringBuilder w = new StringBuilder("[");
    for (int e = 1; e <= n; e++) {
      vs.append(e > 1 ? "," : "").append(e);
      w.append(e > 1 ? "," : "").append(random.nextBoolean() ? 1 : e);
    }
    vs.append("]");
    w.append("]");
    if (random.nextBoolean()) {
      c.append("constraint jacop_sum_set(").append(vs).append(",").append(w).append(",s");
      c.append(random.nextInt(k)).append(",obj);\n");
    } else {
      // or counts the elements of all sets, which renaming them keeps
      StringBuilder ones = new StringBuilder("[-1");
      StringBuilder cs = new StringBuilder("[obj");
      for (int i = 0; i < k; i++) {
        ones.append(",1");
        cs.append(",c").append(i);
      }
      c.append("constraint int_lin_eq(").append(ones).append("],").append(cs).append("],0);\n");
    }
    StringBuilder sets = new StringBuilder("[");
    for (int i = 0; i < k; i++) {
      sets.append(i > 0 ? "," : "").append("s").append(i);
    }
    sets.append("]");
    String goal = optimise ? (random.nextBoolean() ? "minimize obj" : "maximize obj") : "satisfy";
    return m.toString()
        + c
        + "solve :: set_search("
        + sets
        + ", input_order, indomain_min, complete) "
        + goal
        + ";\n";
  }

  /**
   * Set variables s0.. over 1..n, interchangeable unless some of them are given elements: their
   * cardinalities, the cardinalities of their pairwise intersections, pairwise difference, and the
   * cardinality of their union (a chain of binary unions) as the objective.
   */
  private static String randomSetModel(Random random, boolean optimise) {
    int n = 3 + random.nextInt(3);
    int k = 3 + random.nextInt(3);
    StringBuilder m = new StringBuilder();
    for (int i = 0; i < k; i++) {
      m.append("var set of 1..").append(n).append(": s").append(i).append(";\n");
    }
    StringBuilder c = new StringBuilder();
    int card = 1 + random.nextInt(n - 1);
    boolean fixedCard = random.nextInt(3) > 0;
    boolean bounded = random.nextInt(4) > 0;
    boolean different = random.nextBoolean();
    for (int i = 0; i < k; i++) {
      m.append("var 0..").append(n).append(": c").append(i).append(";\n");
      c.append("constraint set_card(s").append(i).append(",c").append(i).append(");\n");
      if (fixedCard) {
        c.append("constraint int_eq(c").append(i).append(",").append(card).append(");\n");
      }
    }
    int meet = random.nextInt(2);
    for (int i = 0; i < k; i++) {
      for (int j = i + 1; j < k; j++) {
        String v = "i" + i + "_" + j;
        m.append("var set of 1..").append(n).append(": ").append(v).append(";\n");
        m.append("var 0..").append(n).append(": d").append(v).append(";\n");
        c.append("constraint set_intersect(s").append(i).append(",s").append(j).append(",");
        c.append(v).append(");\n");
        c.append("constraint set_card(").append(v).append(",d").append(v).append(");\n");
        if (bounded) {
          c.append("constraint int_le(d").append(v).append(",").append(meet).append(");\n");
        }
        if (different) {
          c.append("constraint set_ne(s").append(i).append(",s").append(j).append(");\n");
        }
      }
    }
    // some sets get an element of their own, which leaves them out of the symmetry
    for (int i = 0; i < k; i++) {
      if (random.nextInt(6) == 0) {
        c.append("constraint set_in(").append(1 + random.nextInt(n)).append(",s").append(i);
        c.append(");\n");
      }
    }
    // the union of the sets, as a chain
    String prev = "s0";
    for (int i = 1; i < k; i++) {
      String u = "u" + i;
      m.append("var set of 1..").append(n).append(": ").append(u).append(";\n");
      c.append("constraint set_union(").append(prev).append(",s").append(i).append(",");
      c.append(u).append(");\n");
      prev = u;
    }
    m.append("var 0..").append(n).append(": obj :: output_var;\n");
    c.append("constraint set_card(").append(prev).append(",obj);\n");
    StringBuilder sets = new StringBuilder("[");
    for (int i = 0; i < k; i++) {
      sets.append(i > 0 ? "," : "").append("s").append(i);
    }
    sets.append("]");
    String goal = optimise ? (random.nextBoolean() ? "minimize obj" : "maximize obj") : "satisfy";
    return m.toString()
        + c
        + "solve :: set_search("
        + sets
        + ", input_order, indomain_min, complete) "
        + goal
        + ";\n";
  }

  @Test
  void randomEncodedValueModelsKeepSatisfiabilityAndOptimum() throws IOException {
    Random random = new Random(Long.getLong("symmetry.seed", 19));
    int trials = Integer.getInteger("symmetry.trials", 300) / 2;
    int broken = 0;
    for (int trial = 0; trial < trials; trial++) {
      boolean optimise = random.nextInt(3) > 0;
      String model = randomEncodedModel(random, optimise);
      String what = "trial " + trial + "\n" + model;
      String off = FlatzincTestRunner.run(tmp, model, "--symmetry", "off");
      assertAnswered(off, model);
      boolean unsat = off.contains("=====UNSATISFIABLE=====");
      for (String[] options :
          new String[][] {
            {"--search-statistics", "--symmetry", "on"},
            {"--search-statistics", "--symmetry", "on", "-f"},
            {"--search-statistics", "--symmetry", "on", "--lcg"},
          }) {
        String on = FlatzincTestRunner.run(tmp, model, options);
        String why = what + "\n" + String.join(" ", options) + "\n" + on;
        assertEquals(unsat, on.contains("=====UNSATISFIABLE====="), why);
        if (optimise && !unsat) {
          assertEquals(objective(off, "obj"), objective(on, "obj"), why);
        }
        if (options.length == 3 && precedences(on) > 0) {
          broken++;
        }
      }
    }
    assertTrue(broken > trials / 4, "broken " + broken);
  }

  /**
   * Tasks x0.. assigned to teams 1..m, with the used teams collected in a set as MiniZinc flattens
   * {@code {t | t in 1..m where exists(i)(x[i] = t)}}: a variable u_t in {0, t}, a singleton set
   * variable per team and a chain of unions. Some teams are incompatible with some tasks, the same
   * for all teams of one class; some tasks conflict. The objective is the number of teams used.
   */
  private static String randomEncodedModel(Random random, boolean optimise) {
    int n = 3 + random.nextInt(4);
    int m = 3 + random.nextInt(3);
    // the class of each team: teams of a class are interchangeable
    int[] cls = new int[m + 1];
    for (int t = 1; t <= m; t++) {
      cls[t] = random.nextInt(2);
    }
    StringBuilder v = new StringBuilder();
    StringBuilder c = new StringBuilder();
    for (int i = 0; i < n; i++) {
      v.append("var 1..").append(m).append(": x").append(i).append(" :: output_var;\n");
      int banned = random.nextInt(3);
      for (int t = 1; t <= m; t++) {
        String b = "b" + i + "_" + t;
        v.append("var bool: ").append(b).append(";\n");
        c.append("constraint int_eq_reif(x").append(i).append(",").append(t).append(",");
        c.append(b).append(");\n");
        if (banned < 2 && cls[t] == banned && random.nextInt(4) == 0) {
          c.append("constraint int_ne(x").append(i).append(",").append(t).append(");\n");
        }
      }
    }
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        if (random.nextInt(3) == 0) {
          c.append("constraint int_ne(x").append(i).append(",x").append(j).append(");\n");
        }
      }
    }
    for (int t = 1; t <= m; t++) {
      StringBuilder bs = new StringBuilder("[");
      for (int i = 0; i < n; i++) {
        bs.append(i > 0 ? "," : "").append("b").append(i).append("_").append(t);
      }
      bs.append("]");
      v.append("var bool: used").append(t).append(";\n");
      v.append("var {0,").append(t).append("}: u").append(t).append(";\n");
      v.append("var bool: in").append(t).append(";\n");
      v.append("var set of ").append(t).append("..").append(t).append(": z").append(t);
      v.append(";\n");
      c.append("constraint bool_clause_reif(").append(bs).append(",[],used").append(t);
      c.append(");\n");
      c.append("constraint int_eq_reif(u").append(t).append(",").append(t).append(",used");
      c.append(t).append(");\n");
      c.append("constraint set_in_reif(u").append(t).append(",z").append(t).append(",in");
      c.append(t).append(");\n");
      c.append("constraint bool_eq(in").append(t).append(",used").append(t).append(");\n");
    }
    String prev = "z1";
    for (int t = 2; t <= m; t++) {
      v.append("var set of 1..").append(m).append(": w").append(t).append(";\n");
      c.append("constraint set_union(").append(prev).append(",z").append(t).append(",w");
      c.append(t).append(");\n");
      prev = "w" + t;
    }
    v.append("var 0..").append(m).append(": obj :: output_var;\n");
    c.append("constraint set_card(").append(prev).append(",obj);\n");
    if (!optimise) {
      c.append("constraint int_le(obj,").append(1 + random.nextInt(m)).append(");\n");
    }
    return v.toString()
        + c
        + "solve :: int_search(["
        + xs(n)
        + "], input_order, indomain_min, complete) "
        + (optimise ? "minimize obj" : "satisfy")
        + ";\n";
  }

  @Test
  void interchangeableValuesNeedEveryPermutationFixingTheRest() {
    // the symmetric group of 4 points, from a 4-cycle and a swap
    assertEquals(
        List.of("[0, 1, 2, 3]"), classes(4, new int[] {1, 2, 3, 0}, new int[] {1, 0, 2, 3}));
    // the symmetries of a square permute its corners, but not in every way
    assertEquals(List.of(), classes(4, new int[] {1, 2, 3, 0}, new int[] {3, 2, 1, 0}));
    // the alternating group of 4 points
    assertEquals(List.of(), classes(4, new int[] {1, 2, 0, 3}, new int[] {0, 2, 3, 1}));
    // 0 and 1 swap together with 2 and 3; never alone
    assertEquals(List.of(), classes(4, new int[] {1, 0, 3, 2}));
    // the product of a 3-cycle and a swap of 3 and 4, with the swap of 0 and 1
    assertEquals(
        List.of("[0, 1, 2]", "[3, 4]"),
        classes(5, new int[] {1, 2, 0, 4, 3}, new int[] {1, 0, 2, 3, 4}));
    // (0 1)(2 3) and (0 1) generate (2 3) too, which a stabilizer chain finds
    assertEquals(
        List.of("[0, 1]", "[2, 3]"), classes(4, new int[] {1, 0, 3, 2}, new int[] {1, 0, 2, 3}));
  }

  private static List<String> classes(int n, int[]... generators) {
    return SymmetryBreaking.symmetricClasses(List.of(generators), n).stream()
        .map(Arrays::toString)
        .toList();
  }

  @Test
  void colouringValuesAreInterchangeable() throws IOException {
    // a 5-cycle with 3 colours: 30 colourings, 5 up to colour permutations
    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i < 5; i++) {
      fzn.append("var 1..3: x").append(i).append(" :: output_var;\n");
    }
    for (int i = 0; i < 5; i++) {
      fzn.append("constraint int_lin_ne([1,-1],[x")
          .append(i)
          .append(",x")
          .append((i + 1) % 5)
          .append("],0);\n");
    }
    fzn.append("solve satisfy;\n");
    String on =
        FlatzincTestRunner.run(tmp, fzn.toString(), "--search-statistics", "--presolve", "check");
    assertEquals(1, precedences(on), on);
    // value precedence: x0 = 1, and the first other colour is 2
    assertTrue(on.contains("x0 = 1;"), on);
  }

  /**
   * A value precedence chain of k values over n variables removes up to k - 1 values of each
   * variable on one branch, which lazy clause generation keeps as a solver variable each: 2000
   * variables of 2001 interchangeable values made 2 million atoms, and 8000 ran out of a 1 GB heap.
   * Only the first values of a chain that long are posted.
   */
  @Test
  void aLongPrecedenceChainRemovesBoundedValuesOnABranch()
      throws IOException, InterruptedException {
    int[] chain = new int[927];
    Arrays.setAll(chain, i -> i);
    int[] prefix = SymmetryBreaking.chainPrefix(8000, chain);
    assertEquals(132, prefix.length);
    assertTrue(8000L * (prefix.length - 1) <= SymmetryBreaking.MAX_CHAIN_REMOVALS);
    assertSame(chain, SymmetryBreaking.chainPrefix(1000, chain));

    int n = 2000;
    Random random = new Random(1);
    StringBuilder fzn = new StringBuilder();
    fzn.append("array [1..").append(n).append("] of var 0..").append(n).append(": x;\n");
    for (int i = 2; i <= n; i++) {
      fzn.append("constraint int_ne(x[1],x[").append(i).append("]);\n");
    }
    for (int k = 0; k < 2 * n; k++) {
      int a = 1 + random.nextInt(n);
      int b = 1 + (a + random.nextInt(n - 1)) % n;
      fzn.append("constraint int_ne(x[").append(a).append("],x[").append(b).append("]);\n");
    }
    fzn.append("solve satisfy;\n");
    String out =
        FlatzincJvm.run(
            tmp,
            fzn.toString(),
            List.of("-Xmx1g", "-Djacop.virtualClock=true"),
            List.of("--search-statistics"));
    assertTrue(out.contains("----------"), out);
    assertEquals(1, precedences(out), out);
    Matcher atoms = Pattern.compile("lcgAtoms=(\\d+)").matcher(out);
    assertTrue(atoms.find(), out);
    // 1,990,288 atoms with the whole chain of 2001 values, under a million with its first 525
    assertTrue(Long.parseLong(atoms.group(1)) < 1_300_000, out);
  }

  @Test
  void modelLexLeadersKeepValuesInterchangeable() throws IOException {
    // XCSP 2026 ColoredGrid: a Latin square whose diagonals are all different too, that is n
    // disjoint solutions of n queens, with the model's lex-leader constraints for the symmetries
    // of the square; the colours stay interchangeable (n = 9 was refuted in 3.6 s, no answer at
    // 300 s without value precedence)
    for (int n : new int[] {5, 6, 7}) {
      String model = coloredGrid(n, gridLines(n, true, List.of()), squareSymmetries(n));
      String off =
          FlatzincTestRunner.run(
              tmp, model, "--search-statistics", "--presolve", "on", "--symmetry", "off");
      String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--presolve", "check");
      assertEquals(off.contains("=====UNSATISFIABLE====="), on.contains("=====UNSATISFIABLE====="));
      assertEquals(n == 6, on.contains("=====UNSATISFIABLE====="), on);
      assertEquals(1, precedences(on), on);
    }
  }

  @Test
  void modelLexLeadersOfNoSymmetryKeepValueSymmetryOff() throws IOException {
    // random lines on a Latin square of order 4, closed or not under the symmetry whose lex-leader
    // constraint the model holds; value precedence is posted only when the lines are closed, and
    // satisfiability never changes
    Random random = new Random(20261115L);
    int n = 4;
    int fired = 0;
    for (int trial = 0; trial < 60; trial++) {
      int[] symmetry = squareSymmetries(n)[random.nextInt(7)];
      List<int[]> extra = new ArrayList<>();
      int lines = random.nextInt(5);
      for (int l = 0; l < lines; l++) {
        List<Integer> cells = new ArrayList<>();
        for (int c = 0; c < n * n; c++) {
          cells.add(c);
        }
        Collections.shuffle(cells, random);
        extra.add(cells.subList(0, 2 + random.nextInt(3)).stream().mapToInt(i -> i).toArray());
      }
      if (random.nextBoolean()) {
        for (int l = 0; l < lines; l++) {
          int[] line = extra.get(l);
          int[] image = line;
          // the orbit of the line under the symmetry
          for (int k = 0; k < 4; k++) {
            int[] next = new int[image.length];
            for (int i = 0; i < image.length; i++) {
              next[i] = symmetry[image[i]];
            }
            image = next;
            extra.add(image);
          }
        }
      }
      List<int[]> all = gridLines(n, random.nextBoolean(), extra);
      boolean closed = closedUnder(all, symmetry);
      String model = coloredGrid(n, all, new int[][] {symmetry});
      String off =
          FlatzincTestRunner.run(
              tmp, model, "--search-statistics", "--presolve", "on", "--symmetry", "off");
      String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--presolve", "check");
      assertEquals(
          off.contains("=====UNSATISFIABLE====="),
          on.contains("=====UNSATISFIABLE====="),
          "trial " + trial + "\n" + model + "\n" + on);
      // a model refuted at the root reports no symmetry statistics
      if (on.contains("symmetryValuePrecedences=")) {
        assertEquals(closed ? 1 : 0, precedences(on), "trial " + trial + "\n" + model + "\n" + on);
        fired += closed ? 1 : 0;
      }
    }
    assertTrue(fired >= 10, "value precedence posted in " + fired + " models");
  }

  /**
   * The lines of a square of order n: rows, columns, the diagonals if asked, and the extra ones.
   */
  private static List<int[]> gridLines(int n, boolean diagonals, List<int[]> extra) {
    List<int[]> lines = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      int[] row = new int[n];
      int[] column = new int[n];
      for (int j = 0; j < n; j++) {
        row[j] = i * n + j;
        column[j] = j * n + i;
      }
      lines.add(row);
      lines.add(column);
    }
    if (diagonals) {
      for (int d = -(n - 2); d <= n - 2; d++) {
        List<Integer> down = new ArrayList<>();
        List<Integer> up = new ArrayList<>();
        for (int i = 0; i < n; i++) {
          int j = i + d;
          if (j >= 0 && j < n) {
            down.add(i * n + j);
            up.add(i * n + (n - 1 - j));
          }
        }
        lines.add(down.stream().mapToInt(c -> c).toArray());
        lines.add(up.stream().mapToInt(c -> c).toArray());
      }
    }
    lines.addAll(extra);
    return lines;
  }

  /**
   * The seven symmetries of a square of order n other than the identity, as maps of the cells
   * (numbered row by row).
   */
  private static int[][] squareSymmetries(int n) {
    int[][] maps = new int[7][n * n];
    for (int i = 0; i < n; i++) {
      for (int j = 0; j < n; j++) {
        int c = i * n + j;
        int m = n - 1;
        maps[0][c] = j * n + i;
        maps[1][c] = (m - j) * n + (m - i);
        maps[2][c] = j * n + (m - i);
        maps[3][c] = (m - i) * n + (m - j);
        maps[4][c] = (m - j) * n + i;
        maps[5][c] = i * n + (m - j);
        maps[6][c] = (m - i) * n + j;
      }
    }
    return maps;
  }

  /** Whether the set of lines, each taken as a set of cells, is closed under the map. */
  private static boolean closedUnder(List<int[]> lines, int[] map) {
    Set<Set<Integer>> sets = new HashSet<>();
    for (int[] line : lines) {
      sets.add(new TreeSet<>(Arrays.stream(line).boxed().toList()));
    }
    for (Set<Integer> line : sets) {
      Set<Integer> image = new TreeSet<>();
      for (int c : line) {
        image.add(map[c]);
      }
      if (!sets.contains(image)) {
        return false;
      }
    }
    return true;
  }

  /**
   * A square of order n over the values 0..n-1 whose lines are all different, with the lex-leader
   * constraint {@code X <=lex X o sigma} of each given map sigma of the cells, as lex_chain_lesseq
   * over two columns.
   */
  private static String coloredGrid(int n, List<int[]> lines, int[][] symmetries) {
    StringBuilder fzn = new StringBuilder();
    for (int c = 0; c < n * n; c++) {
      fzn.append("var 0..").append(n - 1).append(": x").append(c).append(" :: output_var;\n");
    }
    for (int[] line : lines) {
      if (line.length > 1) {
        fzn.append("constraint jacop_alldiff([")
            .append(String.join(",", Arrays.stream(line).mapToObj(c -> "x" + c).toList()))
            .append("]);\n");
      }
    }
    for (int[] map : symmetries) {
      List<String> pairs = new ArrayList<>();
      for (int c = 0; c < n * n; c++) {
        pairs.add("x" + c);
        pairs.add("x" + map[c]);
      }
      fzn.append("constraint jacop_lex_chain_lesseq_int([")
          .append(String.join(",", pairs))
          .append("],2);\n");
    }
    fzn.append("solve satisfy;\n");
    return fzn.toString();
  }

  @Test
  void fewestColoursKeepValuePrecedence() throws IOException {
    // the number of colours bounds every colour, which breaks their symmetry; relabelling the
    // colours by first use never raises the largest one, so the precedence chain is still posted
    StringBuilder fzn = new StringBuilder("var 1..4: colours :: output_var;\n");
    for (int i = 0; i < 5; i++) {
      fzn.append("var 1..4: x").append(i).append(" :: output_var;\n");
    }
    for (int i = 0; i < 5; i++) {
      fzn.append("constraint int_lin_ne([1,-1],[x")
          .append(i)
          .append(",x")
          .append((i + 1) % 5)
          .append("],0);\n");
      fzn.append("constraint int_lin_le([1,-1],[x").append(i).append(",colours],0);\n");
    }
    fzn.append("solve minimize colours;\n");
    String on =
        FlatzincTestRunner.run(tmp, fzn.toString(), "--search-statistics", "--presolve", "check");
    assertEquals(1, precedences(on), on);
    assertEquals(3, objective(on, "colours"), on);
  }

  /**
   * A bin packing that minimizes the bins used, flattened as MiniZinc flattens {@code bin[i] <=
   * bins} and {@code b > bins -> load[b] = 0}: {@code bool_clause([r1, r2], [])} with {@code
   * int_eq_imp(load[b], 0, r1)} and {@code int_le_imp(c, bins, r2)}, here with c = b + shift.
   */
  private static String emptiedBins(int shift) {
    return emptiedBins(new int[] {5, 5, 4, 4, 3, 3}, 9, 4, shift);
  }

  private static String emptiedBins(int[] sizes, int capacity, int bins, int shift) {
    StringBuilder fzn = new StringBuilder("var 1..").append(bins).append(": bins :: output_var;\n");
    for (int b = 1; b <= bins; b++) {
      fzn.append("var 0..").append(capacity).append(": l").append(b).append(";\n");
    }
    StringBuilder xs = new StringBuilder();
    StringBuilder ls = new StringBuilder();
    StringBuilder ws = new StringBuilder();
    for (int i = 0; i < sizes.length; i++) {
      fzn.append("var 1..").append(bins).append(": x").append(i).append(" :: output_var;\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
      ws.append(i == 0 ? "" : ",").append(sizes[i]);
    }
    for (int b = 1; b <= bins; b++) {
      ls.append(b == 1 ? "" : ",").append('l').append(b);
    }
    for (int b = 2; b <= bins; b++) {
      fzn.append("var bool: e").append(b).append(";\nvar bool: a").append(b).append(";\n");
    }
    fzn.append("constraint jacop_bin_packing([")
        .append(xs)
        .append("],[")
        .append(ls)
        .append("],[")
        .append(ws)
        .append("],1);\n");
    for (int i = 0; i < sizes.length; i++) {
      fzn.append("constraint int_lin_le([1,-1],[x").append(i).append(",bins],0);\n");
    }
    for (int b = 2; b <= bins; b++) {
      fzn.append("constraint bool_clause([e").append(b).append(",a").append(b).append("],[]);\n");
      fzn.append("constraint int_eq_imp(l").append(b).append(",0,e").append(b).append(");\n");
      fzn.append("constraint int_le_imp(")
          .append(b + shift)
          .append(",bins,a")
          .append(b)
          .append(");\n");
    }
    fzn.append("solve minimize bins;\n");
    return fzn.toString();
  }

  /** The fewest bins of the given capacity that hold the items, by trying every assignment. */
  private static int fewestBins(int[] sizes, int capacity) {
    for (int bins = 1; ; bins++) {
      if (packs(sizes, 0, new int[bins], capacity)) {
        return bins;
      }
    }
  }

  private static boolean packs(int[] sizes, int i, int[] load, int capacity) {
    if (i == sizes.length) {
      return true;
    }
    for (int b = 0; b < load.length; b++) {
      if (load[b] + sizes[i] <= capacity) {
        load[b] += sizes[i];
        boolean ok = packs(sizes, i + 1, load, capacity);
        load[b] -= sizes[i];
        if (ok) {
          return true;
        }
      }
    }
    return false;
  }

  @Test
  void binCompletionPacksShuffledTripletsAtTheBound() throws IOException {
    // three bins of 10, each full with three items, listed out of order: bin completion finds the
    // packing at the bound, which is printed as the first solution and proved optimal
    int[] sizes = {4, 3, 2, 5, 3, 3, 2, 4, 4};
    String out =
        FlatzincTestRunner.run(
            tmp,
            emptiedBins(sizes, 10, 5, 0),
            "--search-statistics",
            "--presolve",
            "check",
            "--lcg",
            "on");
    assertTrue(out.contains("binCompletionFound=true"), out);
    assertEquals(3, objective(out, "bins"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void binCompletionAgreesWithBruteForce() throws IOException {
    Random random = new Random(5);
    for (int trial = 0; trial < 12; trial++) {
      int n = 3 + random.nextInt(5);
      int capacity = 6 + random.nextInt(8);
      int[] sizes = new int[n];
      for (int i = 0; i < n; i++) {
        sizes[i] = 1 + random.nextInt(capacity);
      }
      int optimum = fewestBins(sizes, capacity);
      for (String completion : new String[] {"on", "off"}) {
        String out =
            FlatzincTestRunner.run(
                tmp,
                emptiedBins(sizes, capacity, n, 0),
                "--presolve",
                "check",
                "--lcg",
                "on",
                "--free-config",
                "bin-completion=" + completion);
        assertEquals(optimum, objective(out, "bins"), Arrays.toString(sizes) + " " + out);
        assertTrue(out.contains("=========="), out);
      }
    }
  }

  @Test
  void binsEmptiedAboveTheObjectiveKeepValuePrecedence() throws IOException {
    // z < b -> load[b] = 0 bounds the bins used like x <= z: relabelling the bins by first use
    // leaves every bin above the largest one used empty, so the bins get a value precedence chain
    for (String lcg : new String[] {"on", "off"}) {
      String on =
          FlatzincTestRunner.run(
              tmp, emptiedBins(0), "--search-statistics", "--presolve", "check", "--lcg", lcg);
      assertEquals(1, precedences(on), on);
      assertEquals(3, objective(on, "bins"), on);
    }
  }

  @Test
  void binsEmptiedBelowTheirNumberStayDistinct() throws IOException {
    // z < b + 1 -> load[b] = 0 also empties bin b when z = b, so bin b is not like the bins below
    // it
    String on =
        FlatzincTestRunner.run(tmp, emptiedBins(1), "--search-statistics", "--presolve", "check");
    assertEquals(0, precedences(on), on);
    // bin b holds items only when bins > b, bin 4 never: with 3 bins only bins 1 and 2 hold the
    // items (24 > 2 * 9), with 4 bins bins 1 to 3 do
    assertEquals(4, objective(on, "bins"), on);
  }

  @Test
  void haplotypesChosenByIndexAreInterchangeable() throws IOException {
    // pure parsimony haplotyping: three genotypes, each explained by two of k binary haplotypes
    // chosen by index; renaming the haplotypes renames the rows of h with the index values, so the
    // index variables get a value precedence chain. Two haplotypes cannot explain the genotypes
    // 22, 01 and 00 (22 needs 01 with 10, or 00 with 11), three can.
    int[][] genotypes = {{2, 2}, {0, 1}, {0, 0}};
    for (int k = 2; k <= 3; k++) {
      String model = haplotypeModel(genotypes, k, k == 2);
      String off =
          FlatzincTestRunner.run(
              tmp, model, "--search-statistics", "--presolve", "on", "--symmetry", "off");
      String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--presolve", "check");
      assertEquals(1, precedences(on), on);
      assertEquals(
          off.contains("=====UNSATISFIABLE====="), on.contains("=====UNSATISFIABLE====="), on);
      assertEquals(k == 2, on.contains("=====UNSATISFIABLE====="), on);
      if (k == 3) {
        // the first genotype takes the first two haplotypes (1-based indices here)
        assertTrue(on.contains("s_0_0 = 1;") && on.contains("s_0_1 = 2;"), on);
      }
    }
  }

  @Test
  void randomHaplotypeModelsKeepSatisfiability() throws IOException {
    Random random = new Random(11);
    int trials = Integer.getInteger("symmetry.trials", 300) / 10;
    int unsat = 0;
    for (int trial = 0; trial < trials; trial++) {
      int[][] genotypes = new int[2 + random.nextInt(4)][2 + random.nextInt(3)];
      for (int[] g : genotypes) {
        for (int j = 0; j < g.length; j++) {
          g[j] = random.nextInt(3);
        }
      }
      String model = haplotypeModel(genotypes, 2 + random.nextInt(3), random.nextBoolean());
      String off = FlatzincTestRunner.run(tmp, model, "--symmetry", "off", "--lcg");
      assertAnswered(off, model);
      String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--presolve", "check");
      String lcg = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--lcg");
      boolean refuted = off.contains("=====UNSATISFIABLE=====");
      assertEquals(refuted, on.contains("=====UNSATISFIABLE====="), model + "\n" + on);
      assertEquals(refuted, lcg.contains("=====UNSATISFIABLE====="), model + "\n" + lcg);
      if (refuted) {
        unsat++;
      }
    }
    assertTrue(unsat > 0 && unsat < trials, "unsatisfiable " + unsat + " of " + trials);
  }

  /**
   * A haplotype inference model: binary haplotypes {@code h_i_j}, and for each genotype two
   * haplotype indices {@code s_g_0, s_g_1}; a site of value 0 or 1 takes that value in both chosen
   * haplotypes, a site of value 2 takes different values. The elements are 0-based ({@code
   * jacop_array_var_int_element_nonshifted}) or 1-based ({@code array_var_int_element}).
   */
  private static String haplotypeModel(int[][] genotypes, int k, boolean nonshifted) {
    int sites = genotypes[0].length;
    int low = nonshifted ? 0 : 1;
    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i < k; i++) {
      for (int j = 0; j < sites; j++) {
        fzn.append("var 0..1: h_").append(i).append('_').append(j).append(" :: output_var;\n");
      }
    }
    StringBuilder constraints = new StringBuilder();
    for (int g = 0; g < genotypes.length; g++) {
      for (int p = 0; p < 2; p++) {
        fzn.append("var ")
            .append(low)
            .append("..")
            .append(low + k - 1)
            .append(": s_")
            .append(g)
            .append('_')
            .append(p)
            .append(" :: output_var;\n");
      }
      for (int j = 0; j < sites; j++) {
        StringBuilder column = new StringBuilder("[");
        for (int i = 0; i < k; i++) {
          column.append(i > 0 ? "," : "").append("h_").append(i).append('_').append(j);
        }
        column.append(']');
        String[] result = new String[2];
        for (int p = 0; p < 2; p++) {
          if (genotypes[g][j] < 2) {
            result[p] = String.valueOf(genotypes[g][j]);
          } else {
            result[p] = "r_" + g + "_" + j + "_" + p;
            fzn.append("var 0..1: ").append(result[p]).append(";\n");
          }
          String index = "s_" + g + "_" + p;
          constraints
              .append("constraint ")
              .append(
                  nonshifted ? "jacop_array_var_int_element_nonshifted(" : "array_var_int_element(")
              .append(index)
              .append(',')
              .append(column)
              .append(',')
              .append(result[p])
              .append(nonshifted ? ",0);\n" : ");\n");
        }
        if (genotypes[g][j] == 2) {
          constraints
              .append("constraint int_lin_eq([1,1],[")
              .append(result[0])
              .append(',')
              .append(result[1])
              .append("],1);\n");
        }
      }
    }
    return fzn.append(constraints).append("solve satisfy;\n").toString();
  }

  @Test
  void identicalBinsAreInterchangeable() throws IOException {
    String model =
        """
        array [1..5] of int: w = [5,4,4,3,2];
        var 1..4: b1 :: output_var;
        var 1..4: b2 :: output_var;
        var 1..4: b3 :: output_var;
        var 1..4: b4 :: output_var;
        var 1..4: b5 :: output_var;
        var 0..8: l1;
        var 0..8: l2;
        var 0..8: l3;
        var 0..8: l4;
        var bool: u1;
        var bool: u2;
        var bool: u3;
        var bool: u4;
        var 0..4: used :: output_var;
        constraint jacop_bin_packing([b1,b2,b3,b4,b5],[l1,l2,l3,l4],w,1);
        constraint int_lt_reif(0,l1,u1);
        constraint int_lt_reif(0,l2,u2);
        constraint int_lt_reif(0,l3,u3);
        constraint int_lt_reif(0,l4,u4);
        constraint bool_lin_eq([1,1,1,1],[u1,u2,u3,u4],used);
        solve minimize used;
        """;
    String off =
        FlatzincTestRunner.run(
            tmp, model, "--search-statistics", "--presolve", "on", "--symmetry", "off");
    String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--presolve", "check");
    assertEquals(objective(off, "used"), objective(on, "used"), on);
    assertEquals(3, objective(on, "used"), on);
    assertEquals(1, precedences(on), on);
    assertTrue(on.contains("b1 = 1;"), on);
  }

  @Test
  void presolveNarrowsDomainsAtTheLevelPropagationRaised() throws IOException {
    // Alldistinct raises the level before its consistency; with the precedence chain posted,
    // presolve propagated it inside a round of rules and dual reductions then narrowed a load at
    // the level before (an assertion with jacop.asserts.enabled)
    String model =
        """
        var 1..3: x0 :: output_var;
        var bool: e0_1;
        var bool: e0_2;
        var bool: e0_3;
        var 1..3: x1 :: output_var;
        var bool: e1_1;
        var bool: e1_2;
        var bool: e1_3;
        var 1..3: x2 :: output_var;
        var bool: e2_1;
        var bool: e2_2;
        var bool: e2_3;
        var 1..3: x3 :: output_var;
        var bool: e3_1;
        var bool: e3_2;
        var bool: e3_3;
        var 1..3: x4 :: output_var;
        var bool: e4_1;
        var bool: e4_2;
        var bool: e4_3;
        var 0..5: c1;
        var 0..15: l1;
        var 0..5: c2;
        var 0..15: l2;
        var 0..5: c3;
        var 0..15: l3;
        constraint int_ne(x2,x4);
        constraint bool_clause([e1_3,e4_3],[e3_3]);
        constraint bool_clause([e1_1,e4_1],[e3_1]);
        constraint bool_clause([e1_2,e4_2],[e3_2]);
        constraint jacop_alldiff([x4,x1,x0]);
        constraint int_ne(x4,x2);
        constraint int_le(c2,l2);
        constraint int_le(c3,l3);
        constraint int_le(c1,l1);
        constraint int_eq_reif(x0,1,e0_1);
        constraint int_eq_reif(x0,2,e0_2);
        constraint int_eq_reif(x0,3,e0_3);
        constraint int_eq_reif(x1,1,e1_1);
        constraint int_eq_reif(x1,2,e1_2);
        constraint int_eq_reif(x1,3,e1_3);
        constraint int_eq_reif(x2,1,e2_1);
        constraint int_eq_reif(x2,2,e2_2);
        constraint int_eq_reif(x2,3,e2_3);
        constraint int_eq_reif(x3,1,e3_1);
        constraint int_eq_reif(x3,2,e3_2);
        constraint int_eq_reif(x3,3,e3_3);
        constraint int_eq_reif(x4,1,e4_1);
        constraint int_eq_reif(x4,2,e4_2);
        constraint int_eq_reif(x4,3,e4_3);
        constraint jacop_count([x0,x1,x2,x3,x4],1,c1);
        constraint jacop_count([x0,x1,x2,x3,x4],2,c2);
        constraint jacop_count([x0,x1,x2,x3,x4],3,c3);
        solve satisfy;
        """;
    String on = FlatzincTestRunner.run(tmp, model, "--search-statistics", "--presolve", "check");
    assertEquals(1, precedences(on), on);
    assertTrue(on.contains("x0 = 1;"), on);
  }

  @Test
  void randomValueSymmetricModelsKeepSatisfiabilityAndOptimum() throws IOException {
    Random random = new Random(Long.getLong("symmetry.seed", 11));
    int trials = Integer.getInteger("symmetry.trials", 300);
    int broken = 0;
    for (int trial = 0; trial < trials; trial++) {
      boolean optimise = random.nextBoolean();
      String model = randomValueModel(random, optimise);
      String off = FlatzincTestRunner.run(tmp, model, "--presolve", "off");
      assertAnswered(off, model);
      String what = "trial " + trial + "\n" + model;
      boolean unsat = off.contains("=====UNSATISFIABLE=====");
      for (String[] options :
          new String[][] {
            {"--search-statistics", "--presolve", "check"},
            {"--search-statistics", "--presolve", "check", "--lcg"},
            // without presolve, as fzn-jacop runs by default, and with the annotation search
            {"--search-statistics", "--lcg", "--symmetry", "on"},
            {"--search-statistics", "-f", "--symmetry", "on"},
          }) {
        String on;
        try {
          on = FlatzincTestRunner.run(tmp, model, options);
        } catch (RuntimeException e) {
          throw new AssertionError(what + "\n" + String.join(" ", options), e);
        }
        String why = what + "\n" + String.join(" ", options) + "\n" + on;
        assertEquals(unsat, on.contains("=====UNSATISFIABLE====="), why);
        if (optimise && !unsat) {
          assertEquals(objective(off, "obj"), objective(on, "obj"), why);
        }
        if (options.length == 3 && precedences(on) > 0) {
          broken++;
        } else if (options.length == 3 && Boolean.getBoolean("dumpnp") && trial < 60) {
          java.nio.file.Files.writeString(
              java.nio.file.Path.of("/tmp/claude-0/np" + trial + ".fzn"), model);
        }
      }
    }
    assertTrue(broken > trials / 8, "broken " + broken);
  }

  @Test
  void randomMatrixModelsKeepSatisfiabilityAndOptimum() throws IOException {
    Random random = new Random(Long.getLong("symmetry.seed", 13));
    int trials = Integer.getInteger("symmetry.trials", 300) / 2;
    int chains = 0;
    for (int trial = 0; trial < trials; trial++) {
      boolean optimise = random.nextBoolean();
      String model = randomMatrixModel(random, optimise);
      String off = FlatzincTestRunner.run(tmp, model, "--presolve", "off");
      assertAnswered(off, model);
      String what = "trial " + trial + "\n" + model;
      boolean unsat = off.contains("=====UNSATISFIABLE=====");
      for (String[] options :
          new String[][] {
            {"--search-statistics", "--presolve", "check"},
            {"--search-statistics", "--presolve", "check", "--lcg"},
            // without presolve, as fzn-jacop runs by default, and with the annotation search
            {"--search-statistics", "--lcg", "--symmetry", "on"},
            {"--search-statistics", "-f", "--symmetry", "on"},
          }) {
        String on;
        try {
          on = FlatzincTestRunner.run(tmp, model, options);
        } catch (RuntimeException e) {
          throw new AssertionError(what + "\n" + String.join(" ", options), e);
        }
        String why = what + "\n" + String.join(" ", options) + "\n" + on;
        assertEquals(unsat, on.contains("=====UNSATISFIABLE====="), why);
        if (optimise && !unsat) {
          assertEquals(objective(off, "obj"), objective(on, "obj"), why);
        }
        Matcher m = Pattern.compile("symmetryOrbitopes=(\\d+)").matcher(on);
        if (options.length == 3 && m.find() && Integer.parseInt(m.group(1)) > 0) {
          chains++;
        }
      }
    }
    assertTrue(chains > trials / 8, "orbitopes " + chains);
  }

  /**
   * A 0/1 matrix x_r_c with a flag o_c per column, closed under every permutation of the columns (a
   * cycle and a swap) and, in some models, a random permutation of the rows.
   */
  private static String randomMatrixModel(Random random, boolean optimise) {
    int rows = 3 + random.nextInt(3);
    int cols = 3 + random.nextInt(2);
    int[] w = random.ints(rows, 1, 5).toArray();
    int cap = 3 + random.nextInt(5);
    int[] cycle = new int[cols];
    for (int i = 0; i < cols; i++) {
      cycle[i] = (i + 1) % cols;
    }
    int[] swap = identityOf(cols);
    swap[0] = 1;
    swap[1] = 0;
    int[] pi = random.nextBoolean() ? permutation(rows, random) : identityOf(rows);
    // rows that the permutation maps to each other have the same weight
    for (int i = 0; i < rows; i++) {
      int j = pi[i];
      while (j != i) {
        w[j] = w[i];
        j = pi[j];
      }
    }
    Set<String> constraints = new LinkedHashSet<>();
    for (int c = 0; c < cols; c++) {
      StringBuilder ws = new StringBuilder();
      StringBuilder xs = new StringBuilder();
      for (int r = 0; r < rows; r++) {
        ws.append(w[r]).append(',');
        xs.append("x_").append(r).append('_').append(c).append(',');
        constraints.add("bool_clause([o_" + c + "],[x_" + r + "_" + c + "])");
      }
      constraints.add(
          "bool_lin_le(["
              + ws.substring(0, ws.length() - 1)
              + "],["
              + xs.substring(0, xs.length() - 1)
              + "],"
              + cap
              + ")");
    }
    for (int r = 0; r < rows; r++) {
      StringBuilder xs = new StringBuilder();
      for (int c = 0; c < cols; c++) {
        xs.append(c > 0 ? "," : "").append("x_").append(r).append('_').append(c);
      }
      constraints.add("bool_clause([" + xs + "],[])");
    }
    int base = 1 + random.nextInt(3);
    for (int t = 0; t < base; t++) {
      // a clause over cells, and its images
      int[] rs = random.ints(2, 0, rows).toArray();
      int[] cs = random.ints(2, 0, cols).toArray();
      boolean[] neg = {random.nextBoolean(), random.nextBoolean()};
      List<int[][]> queue = new ArrayList<>();
      Set<String> seen = new LinkedHashSet<>();
      queue.add(new int[][] {rs, cs});
      for (int head = 0; head < queue.size() && head < 400; head++) {
        int[] r = queue.get(head)[0];
        int[] c = queue.get(head)[1];
        if (!seen.add(Arrays.toString(r) + Arrays.toString(c))) {
          continue;
        }
        List<String> pos = new ArrayList<>();
        List<String> ngs = new ArrayList<>();
        for (int i = 0; i < 2; i++) {
          (neg[i] ? ngs : pos).add("x_" + r[i] + "_" + c[i]);
        }
        if (!(pos.size() == 1 && pos.equals(ngs))) {
          constraints.add(
              "bool_clause([" + String.join(",", pos) + "],[" + String.join(",", ngs) + "])");
        }
        queue.add(new int[][] {Arrays.stream(r).map(i -> pi[i]).toArray(), c});
        for (int[] g : List.of(cycle, swap)) {
          queue.add(new int[][] {r, Arrays.stream(c).map(i -> g[i]).toArray()});
        }
      }
    }
    StringBuilder fzn = new StringBuilder();
    for (int r = 0; r < rows; r++) {
      for (int c = 0; c < cols; c++) {
        fzn.append("var bool: x_").append(r).append('_').append(c).append(" :: output_var;\n");
      }
    }
    List<String> flags = new ArrayList<>();
    for (int c = 0; c < cols; c++) {
      fzn.append("var bool: o_").append(c).append(";\n");
      flags.add("o_" + c);
    }
    if (optimise) {
      fzn.append("var 0..").append(cols).append(": obj :: output_var;\n");
    }
    for (String c : constraints) {
      fzn.append("constraint ").append(c).append(";\n");
    }
    if (optimise) {
      fzn.append("constraint bool_lin_eq([")
          .append(String.join(",", Collections.nCopies(cols, "1")))
          .append("],[")
          .append(String.join(",", flags))
          .append("],obj);\n");
      fzn.append(random.nextBoolean() ? "solve minimize obj;\n" : "solve maximize obj;\n");
    } else {
      fzn.append("solve satisfy;\n");
    }
    return fzn.toString();
  }

  private static int precedences(String out) {
    Matcher m = Pattern.compile("symmetryValuePrecedences=(\\d+)").matcher(out);
    return m.find() ? Integer.parseInt(m.group(1)) : 0;
  }

  private static int objective(String out, String name) {
    Matcher m = Pattern.compile(name + " = (-?\\d+);").matcher(out);
    int last = Integer.MIN_VALUE;
    while (m.find()) {
      last = Integer.parseInt(m.group(1));
    }
    return last;
  }

  /**
   * A model over variables x0.. with values 1..k, their indicators e_i_v (x_i = v), their counts
   * c_v and the loads l_v of a bin packing, closed under a random permutation of the values and of
   * the variables x: a constraint is posted with its images until they repeat. Some models also
   * compare x by number, which leaves them without value symmetry.
   */
  private static String randomValueModel(Random random, boolean optimise) {
    int n = 3 + random.nextInt(4);
    int k = 2 + random.nextInt(3);
    // the values are permuted by a random permutation, or in every way (a k-cycle and a swap)
    List<int[]> sigmas = new ArrayList<>();
    if (random.nextBoolean()) {
      sigmas.add(permutation(k, random));
    } else {
      int[] cycle = new int[k];
      for (int i = 0; i < k; i++) {
        cycle[i] = (i + 1) % k;
      }
      int[] swap = identityOf(k);
      swap[0] = 1;
      swap[1] = 0;
      sigmas.add(cycle);
      sigmas.add(swap);
    }
    int[] pi = random.nextBoolean() ? permutation(n, random) : identityOf(n);

    Set<String> constraints = new LinkedHashSet<>();
    int base = 2 + random.nextInt(4);
    for (int t = 0; t < base; t++) {
      ValueTemplate tmpl = valueTemplate(random, n, k);
      // the images of the constraint under the permutations, breadth first
      List<int[][]> queue = new ArrayList<>();
      Set<String> seen = new LinkedHashSet<>();
      queue.add(new int[][] {tmpl.x, tmpl.v});
      for (int head = 0; head < queue.size() && head < 200; head++) {
        int[] x = queue.get(head)[0];
        int[] v = queue.get(head)[1];
        if (!seen.add(Arrays.toString(x) + Arrays.toString(v))) {
          continue;
        }
        constraints.add(tmpl.text.of(x, v));
        queue.add(new int[][] {Arrays.stream(x).map(i -> pi[i]).toArray(), v});
        for (int[] sigma : sigmas) {
          queue.add(new int[][] {x, Arrays.stream(v).map(i -> sigma[i]).toArray()});
        }
      }
    }

    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i < n; i++) {
      fzn.append("var 1..").append(k).append(": x").append(i).append(" :: output_var;\n");
      for (int c = 1; c <= k; c++) {
        fzn.append("var bool: e").append(i).append('_').append(c).append(";\n");
        constraints.add("int_eq_reif(x" + i + "," + c + ",e" + i + "_" + c + ")");
      }
    }
    for (int c = 1; c <= k; c++) {
      fzn.append("var 0..").append(n).append(": c").append(c).append(";\n");
      fzn.append("var 0..").append(3 * n).append(": l").append(c).append(";\n");
      constraints.add("jacop_count([" + xs(n) + "]," + c + ",c" + c + ")");
    }
    if (optimise) {
      fzn.append("var 0..").append(3 * n * k).append(": obj :: output_var;\n");
    }
    StringBuilder loads = new StringBuilder();
    StringBuilder weights = new StringBuilder();
    for (int c = 1; c <= k; c++) {
      loads.append(c > 1 ? "," : "").append('l').append(c);
    }
    for (int i = 0; i < n; i++) {
      weights.append(i > 0 ? "," : "").append(1 + random.nextInt(3));
    }
    if (random.nextBoolean()) {
      // the weights follow the permutation of the items, so they are the same along its cycles
      int[] w = new int[n];
      for (int i = 0; i < n; i++) {
        int j = i;
        int min = i;
        do {
          j = pi[j];
          min = Math.min(min, j);
        } while (j != i);
        w[i] = 1 + min % 3;
      }
      constraints.add(
          "jacop_bin_packing(["
              + xs(n)
              + "],["
              + loads
              + "],"
              + Arrays.toString(w).replace(" ", "")
              + ",1)");
    }
    for (String c : constraints) {
      fzn.append("constraint ").append(c).append(";\n");
    }
    int form = random.nextInt(4);
    if (optimise && form > 0) {
      // the largest value of the x, of all of them (a dominance keeps value precedence) or of some
      int bounded = form == 3 ? n - 1 : n;
      if (form == 1) {
        List<String> xs = new ArrayList<>();
        for (int i = 0; i < bounded; i++) {
          xs.add("x" + i);
        }
        fzn.append("constraint jacop_maximum(obj,[").append(String.join(",", xs)).append("]);\n");
      } else {
        for (int i = 0; i < bounded; i++) {
          fzn.append(
              random.nextBoolean()
                  ? "constraint int_le(x" + i + ",obj);\n"
                  : "constraint int_lin_le([1,-1],[x" + i + ",obj],0);\n");
        }
      }
    } else if (optimise) {
      List<String> ones = new ArrayList<>();
      List<String> terms = new ArrayList<>();
      for (int c = 1; c <= k; c++) {
        ones.add("1");
        terms.add("l" + c);
      }
      for (int c = 1; c <= k; c++) {
        ones.add("2");
        terms.add("c" + c);
      }
      ones.add("-1");
      terms.add("obj");
      fzn.append("constraint int_lin_eq([")
          .append(String.join(",", ones))
          .append("],[")
          .append(String.join(",", terms))
          .append("],0);\n");
    }
    if (optimise) {
      fzn.append(random.nextBoolean() ? "solve minimize obj;\n" : "solve maximize obj;\n");
    } else {
      fzn.append("solve satisfy;\n");
    }
    return fzn.toString();
  }

  private static String xs(int n) {
    List<String> xs = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      xs.add("x" + i);
    }
    return String.join(",", xs);
  }

  private static int[] identityOf(int n) {
    int[] p = new int[n];
    for (int i = 0; i < n; i++) {
      p[i] = i;
    }
    return p;
  }

  /** A constraint over variables x and values v (0-based, value v + 1), written by text. */
  private static final class ValueTemplate {
    final int[] x;
    final int[] v;
    final ValueText text;

    ValueTemplate(int[] x, int[] v, ValueText text) {
      this.x = x;
      this.v = v;
      this.text = text;
    }
  }

  private interface ValueText {
    String of(int[] x, int[] v);
  }

  private static ValueTemplate valueTemplate(Random r, int n, int k) {
    int[] x = r.ints(0, n).distinct().limit(3).toArray();
    int[] v = r.ints(3, 0, k).toArray();
    int bound = 1 + r.nextInt(3);
    ValueText text =
        switch (r.nextInt(20)) {
          case 0, 14, 15, 16 -> (xs, vs) -> "int_ne(x" + xs[0] + ",x" + xs[1] + ")";
          case 1 -> (xs, vs) -> "int_lin_ne([1,-1],[x" + xs[0] + ",x" + xs[1] + "],0)";
          case 2 -> (xs, vs) -> "int_ne(x" + xs[0] + "," + (vs[0] + 1) + ")";
          case 3 -> (xs, vs) -> "jacop_alldiff([x" + xs[0] + ",x" + xs[1] + ",x" + xs[2] + "])";
          case 4 ->
              (xs, vs) ->
                  "bool_clause([e"
                      + xs[0]
                      + "_"
                      + (vs[0] + 1)
                      + ",e"
                      + xs[1]
                      + "_"
                      + (vs[1] + 1)
                      + "],[e"
                      + xs[2]
                      + "_"
                      + (vs[0] + 1)
                      + "])";
          case 5 -> (xs, vs) -> "int_le(c" + (vs[0] + 1) + "," + bound + ")";
          case 6 -> (xs, vs) -> "int_le(l" + (vs[0] + 1) + "," + (bound + 2) + ")";
          case 7 -> (xs, vs) -> "int_le(c" + (vs[0] + 1) + ",l" + (vs[1] + 1) + ")";
          case 8 ->
              (xs, vs) ->
                  "array_int_element(c"
                      + (vs[2] + 1)
                      + ",["
                      + (vs[0] + 1)
                      + ","
                      + (vs[1] + 1)
                      + ","
                      + (vs[0] + 1)
                      + "],x"
                      + xs[0]
                      + ")";
          case 9 ->
              (xs, vs) ->
                  "int_eq_reif(x" + xs[0] + ",x" + xs[1] + ",e" + xs[2] + "_" + (vs[0] + 1) + ")";
          case 10 ->
              (xs, vs) -> "jacop_atmost([x" + xs[0] + ",x" + xs[1] + "]," + (vs[0] + 1) + ",1)";
          case 11 ->
              (xs, vs) -> "jacop_nvalue(c" + (vs[0] + 1) + ",[x" + xs[0] + ",x" + xs[1] + "])";
          case 12 -> (xs, vs) -> "int_le(x" + xs[0] + ",x" + xs[1] + ")";
          case 17, 18 ->
              (xs, vs) -> "jacop_alldiff([x" + xs[0] + ",x" + xs[1] + ",x" + xs[2] + "])";
          default ->
              (xs, vs) ->
                  "jacop_count([x"
                      + xs[0]
                      + ",x"
                      + xs[1]
                      + "],"
                      + (vs[0] + 1)
                      + ",c"
                      + (vs[1] + 1)
                      + ")";
        };
    return new ValueTemplate(x, v, text);
  }

  private static int generators(String out) {
    Matcher m = GENERATORS.matcher(out);
    return m.find() ? Integer.parseInt(m.group(1)) : 0;
  }

  private static long failures(String out) {
    Matcher m = Pattern.compile("failures=(\\d+)").matcher(out);
    long last = -1;
    while (m.find()) {
      last = Long.parseLong(m.group(1));
    }
    return last;
  }

  private static int objective(String out) {
    Matcher m = OBJECTIVE.matcher(out);
    int last = Integer.MIN_VALUE;
    while (m.find()) {
      last = Integer.parseInt(m.group(1));
    }
    return last;
  }

  /**
   * A model over integer variables x0.. and Boolean variables b0.., with random constraints and
   * their images under a random permutation of each kind of variables.
   */
  private static String randomModel(Random random, boolean optimise) {
    int ints = 4 + random.nextInt(4);
    int bools = 3 + random.nextInt(3);
    int max = 2 + random.nextInt(2);
    int[] pi = permutation(ints, random);
    int[] pb = permutation(bools, random);

    Set<String> constraints = new LinkedHashSet<>();
    int base = 2 + random.nextInt(4);
    for (int k = 0; k < base; k++) {
      Template t = template(random, ints, bools, max);
      // the constraint and its images under the permutations until they repeat
      int[] x = t.x;
      int[] b = t.b;
      for (int step = 0; step < 60; step++) {
        constraints.add(t.text(x, b));
        x = Arrays.stream(x).map(v -> pi[v]).toArray();
        b = Arrays.stream(b).map(v -> pb[v]).toArray();
      }
    }

    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i < ints; i++) {
      fzn.append("var 0..").append(max).append(": x").append(i).append(" :: output_var;\n");
    }
    for (int i = 0; i < bools; i++) {
      fzn.append("var bool: b").append(i).append(" :: output_var;\n");
    }
    if (optimise) {
      fzn.append("var 0..").append(ints * max).append(": obj :: output_var;\n");
    }
    for (String c : constraints) {
      fzn.append("constraint ").append(c).append(";\n");
    }
    if (optimise) {
      List<String> ones = new ArrayList<>(Collections.nCopies(ints, "1"));
      ones.add("-1");
      List<String> xs = new ArrayList<>();
      for (int i = 0; i < ints; i++) {
        xs.add("x" + i);
      }
      xs.add("obj");
      fzn.append("constraint int_lin_eq([")
          .append(String.join(",", ones))
          .append("],[")
          .append(String.join(",", xs))
          .append("],0);\n");
      fzn.append(random.nextBoolean() ? "solve minimize obj;\n" : "solve maximize obj;\n");
    } else {
      fzn.append("solve satisfy;\n");
    }
    return fzn.toString();
  }

  /** A random permutation made of a few cycles. */
  private static int[] permutation(int n, Random random) {
    List<Integer> order = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      order.add(i);
    }
    Collections.shuffle(order, random);
    int[] p = new int[n];
    for (int i = 0; i < n; i++) {
      p[i] = i;
    }
    int i = 0;
    while (i < n) {
      int len = Math.min(n - i, 1 + random.nextInt(3));
      for (int k = 0; k < len; k++) {
        p[order.get(i + k)] = order.get(i + (k + 1) % len);
      }
      i += len;
    }
    return p;
  }

  /** A constraint over integer variables x and Boolean variables b, written by text. */
  private static final class Template {
    final int[] x;
    final int[] b;
    final Text text;

    Template(int[] x, int[] b, Text text) {
      this.x = x;
      this.b = b;
      this.text = text;
    }

    String text(int[] xs, int[] bs) {
      return text.of(i -> xs[i], i -> bs[i]);
    }
  }

  private interface Text {
    String of(IntUnaryOperator x, IntUnaryOperator b);
  }

  private static Template template(Random r, int ints, int bools, int max) {
    int[] x = r.ints(4, 0, ints).toArray();
    int[] b = r.ints(3, 0, bools).toArray();
    int c0 = r.nextInt(5) - 2;
    int c1 = r.nextInt(5) - 2;
    int c2 = r.nextInt(5) - 2;
    int k = r.nextInt(2 * max + 1) - max / 2;
    int v = r.nextInt(max + 1);
    Text text =
        switch (r.nextInt(18)) {
          case 0 -> (xs, bs) -> "int_le(" + xv(xs, 0) + "," + xv(xs, 1) + ")";
          case 1 -> (xs, bs) -> "int_ne(" + xv(xs, 0) + "," + xv(xs, 1) + ")";
          case 2 ->
              (xs, bs) ->
                  "int_lin_le(["
                      + c0
                      + ","
                      + c1
                      + ","
                      + c2
                      + "],["
                      + xv(xs, 0)
                      + ","
                      + xv(xs, 1)
                      + ","
                      + xv(xs, 2)
                      + "],"
                      + k
                      + ")";
          case 3 -> (xs, bs) -> "int_plus(" + xv(xs, 0) + "," + xv(xs, 1) + "," + xv(xs, 2) + ")";
          case 4 -> (xs, bs) -> "int_max(" + xv(xs, 0) + "," + xv(xs, 1) + "," + xv(xs, 2) + ")";
          case 5 ->
              (xs, bs) -> "jacop_alldiff([" + xv(xs, 0) + "," + xv(xs, 1) + "," + xv(xs, 2) + "])";
          case 6 ->
              (xs, bs) ->
                  "jacop_count(["
                      + xv(xs, 0)
                      + ","
                      + xv(xs, 1)
                      + ","
                      + xv(xs, 2)
                      + "],"
                      + v
                      + ","
                      + xv(xs, 3)
                      + ")";
          case 7 ->
              (xs, bs) ->
                  "jacop_maximum("
                      + xv(xs, 3)
                      + ",["
                      + xv(xs, 0)
                      + ","
                      + xv(xs, 1)
                      + ","
                      + xv(xs, 2)
                      + "])";
          case 8 ->
              (xs, bs) -> "int_eq_reif(" + xv(xs, 0) + "," + xv(xs, 1) + "," + bv(bs, 0) + ")";
          case 9 ->
              (xs, bs) -> "bool_clause([" + bv(bs, 0) + "," + bv(bs, 1) + "],[" + bv(bs, 2) + "])";
          case 10 ->
              (xs, bs) -> "array_bool_or([" + bv(bs, 0) + "," + bv(bs, 1) + "]," + bv(bs, 2) + ")";
          case 11 ->
              (xs, bs) ->
                  "int_lin_le_reif(["
                      + c0
                      + ","
                      + c1
                      + "],["
                      + xv(xs, 0)
                      + ","
                      + xv(xs, 1)
                      + "],"
                      + k
                      + ","
                      + bv(bs, 0)
                      + ")";
          case 12 ->
              (xs, bs) ->
                  "jacop_cumulative(["
                      + xv(xs, 0)
                      + ","
                      + xv(xs, 1)
                      + ","
                      + xv(xs, 2)
                      + "],[1,"
                      + (1 + v)
                      + ",2],["
                      + (1 + v)
                      + ",1,1],2)";
          case 13 ->
              (xs, bs) -> "jacop_nvalue(" + xv(xs, 3) + ",[" + xv(xs, 0) + "," + xv(xs, 1) + "])";
          case 14 -> (xs, bs) -> "bool_xor(" + bv(bs, 0) + "," + bv(bs, 1) + "," + bv(bs, 2) + ")";
          case 15 -> (xs, bs) -> "int_times(" + xv(xs, 0) + "," + xv(xs, 1) + "," + xv(xs, 2) + ")";
          case 16 ->
              (xs, bs) ->
                  "int_lin_eq(["
                      + c0
                      + ","
                      + c1
                      + "],["
                      + xv(xs, 0)
                      + ","
                      + xv(xs, 1)
                      + "],"
                      + k
                      + ")";
          default -> (xs, bs) -> "bool2int(" + bv(bs, 0) + "," + xv(xs, 0) + ")";
        };
    return new Template(x, b, text);
  }

  private static String xv(IntUnaryOperator xs, int i) {
    return "x" + xs.applyAsInt(i);
  }

  private static String bv(IntUnaryOperator bs, int i) {
    return "b" + bs.applyAsInt(i);
  }

  private static final Pattern SWAPS = Pattern.compile("symmetryValueSwaps=(\\d+)");

  /**
   * The exchanges of interchangeable values that {@link ConditionalValueSwaps} breaks keep the
   * lexicographically smallest (or, for indomain_max, largest) solution over the sequence, which is
   * the first one a search in input order finds: random patience games (cards of a few ranks, a
   * table of the ranks that may follow each other, piles as precedences) give the same first
   * solution, or no solution, with and without symmetry breaking, with and without LCG.
   */
  @Test
  void conditionalValueSwapsKeepFirstSolution() throws IOException {
    Random random = new Random(Long.getLong("symmetry.seed", 23));
    int trials = Integer.getInteger("symmetry.trials", 300);
    int broken = 0;
    int solved = 0;
    for (int trial = 0; trial < trials; trial++) {
      String model = patienceModel(random, trial % 3 == 2);
      for (String lcg : new String[] {"on", "off"}) {
        String off = FlatzincTestRunner.run(tmp, model, "--symmetry", "off", "--lcg", lcg);
        assertAnswered(off, model);
        String on =
            FlatzincTestRunner.run(
                tmp, model, "--search-statistics", "--symmetry", "on", "--lcg", lcg);
        String what = "trial " + trial + " lcg " + lcg + "\n" + model + "\n" + on;
        assertEquals(firstSolution(off), firstSolution(on), what);
        if (lcg.equals("on")) {
          Matcher m = SWAPS.matcher(on);
          if (m.find() && Integer.parseInt(m.group(1)) > 0) {
            broken++;
          }
          if (!off.contains("=====UNSATISFIABLE=====")) {
            solved++;
          }
        }
      }
    }
    assertTrue(broken > trials / 2, "broken " + broken);
    assertTrue(solved > trials / 5 && solved < trials, "solved " + solved);
  }

  private static String firstSolution(String out) {
    int end = out.indexOf("----------");
    if (end < 0) {
      return out.contains("=====UNSATISFIABLE=====") ? "UNSAT" : "none";
    }
    return Arrays.stream(out.substring(0, end).split("\n"))
        .filter(l -> l.startsWith("x = "))
        .findFirst()
        .orElse("none");
  }

  /**
   * A patience game: the card at each position may follow the one before it when the table of ranks
   * allows it, card 1 comes first, and the cards of a pile are played from the top.
   */
  private static String patienceModel(Random random, boolean largestFirst) {
    int n = 6 + random.nextInt(5);
    int ranks = 2 + random.nextInt(3);
    int[] rank = new int[n + 1];
    for (int v = 1; v <= n; v++) {
      rank[v] = random.nextInt(ranks);
    }
    boolean[][] follows = new boolean[ranks][ranks];
    for (int r = 0; r < ranks; r++) {
      for (int q = 0; q < ranks; q++) {
        follows[r][q] = random.nextInt(3) > 0;
      }
    }
    List<String> tuples = new ArrayList<>();
    for (int u = 1; u <= n; u++) {
      for (int v = 1; v <= n; v++) {
        if (u != v && follows[rank[u]][rank[v]]) {
          tuples.add(u + "," + v);
        }
      }
    }
    StringBuilder m = new StringBuilder();
    m.append("predicate jacop_table_int(array [int] of var int: x,array [int] of int: t);\n");
    m.append("predicate jacop_assignment(array [int] of var int: f,array [int] of var int: invf,")
        .append("int: index_f,int: index_invf);\n");
    m.append("array [1..")
        .append(2 * tuples.size())
        .append("] of int: T = [")
        .append(String.join(",", tuples))
        .append("];\n");
    m.append("array [1..2] of int: C = [1,-1];\n");
    for (int i = 2; i <= n; i++) {
      m.append("var 1..").append(n).append(": x").append(i).append(";\n");
    }
    for (int i = 1; i <= n; i++) {
      m.append("var 1..").append(n).append(": y").append(i).append(";\n");
    }
    List<String> xs = new ArrayList<>(List.of("1"));
    List<String> ys = new ArrayList<>();
    for (int i = 2; i <= n; i++) {
      xs.add("x" + i);
    }
    for (int i = 1; i <= n; i++) {
      ys.add("y" + i);
    }
    m.append("array [1..")
        .append(n)
        .append("] of var int: x :: output_array([1..")
        .append(n)
        .append("]) = [")
        .append(String.join(",", xs))
        .append("];\n");
    m.append("array [1..").append(n).append("] of var int: y = [").append(String.join(",", ys));
    m.append("];\n");
    for (int i = 0; i + 1 < n; i++) {
      m.append("constraint jacop_table_int([")
          .append(xs.get(i))
          .append(",")
          .append(xs.get(i + 1))
          .append("],T);\n");
    }
    m.append("constraint jacop_assignment(x,y,1,1);\n");
    // piles of cards 2..n, played from the top
    List<Integer> cards = new ArrayList<>();
    for (int v = 2; v <= n; v++) {
      cards.add(v);
    }
    Collections.shuffle(cards, random);
    int k = 0;
    while (k < cards.size()) {
      int height = 1 + random.nextInt(3);
      for (int j = k; j + 1 < Math.min(k + height, cards.size()); j++) {
        m.append("constraint int_lin_le(C,[y")
            .append(cards.get(j))
            .append(",y")
            .append(cards.get(j + 1))
            .append("],-1);\n");
      }
      k += height;
    }
    m.append("solve :: int_search(x,input_order,")
        .append(largestFirst ? "indomain_max" : "indomain_min")
        .append(",complete) satisfy;\n");
    return m.toString();
  }
}
