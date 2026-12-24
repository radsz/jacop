/*
 * GoalsFlatzincTest.java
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
import java.util.Collections;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.StringJoiner;
import java.util.TreeSet;
import java.util.concurrent.TimeUnit;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Tests of several objectives in FlatZinc: MiniZinc's goal_hierarchy annotation (lexicographic
 * optimum) and JaCoP's pareto annotation (Pareto front), on random small models against a
 * brute-force enumeration and with the search options that solve each subproblem.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class GoalsFlatzincTest {

  @TempDir Path tmp;

  private static final int N = 4;
  private static final int MAX_VALUE = 3;
  private static final Pattern X = Pattern.compile("x = array1d\\(1\\.\\.\\d+, \\[([^]]*)]\\);");

  /** The model of MiniZinc's goal_hierarchy documentation, compiled by MiniZinc 2.9.4. */
  private static final String HIERARCHY =
      """
      array [1..3] of int: X_INTRODUCED_6_ = [-1,-1,-1];
      array [1..2] of int: X_INTRODUCED_7_ = [1,-1];
      var 0..10: X_INTRODUCED_0_;
      var 0..10: X_INTRODUCED_1_;
      var 0..10: X_INTRODUCED_2_;
      var 0..30: s:: is_defined_var;
      var 0..20: X_INTRODUCED_9_ ::var_is_introduced :: is_defined_var;
      array [1..3] of var int: x:: output_array([1..3]) = [X_INTRODUCED_0_,X_INTRODUCED_1_,\
      X_INTRODUCED_2_];
      constraint int_lin_le(X_INTRODUCED_6_,[X_INTRODUCED_1_,X_INTRODUCED_0_,X_INTRODUCED_2_],-12);
      constraint int_lin_ne(X_INTRODUCED_7_,[X_INTRODUCED_0_,X_INTRODUCED_1_],0);
      constraint int_lin_eq([2,1,-1],[X_INTRODUCED_0_,X_INTRODUCED_2_,s],0):: defines_var(s);
      constraint int_lin_eq([1,1,-1],[X_INTRODUCED_0_,X_INTRODUCED_1_,X_INTRODUCED_9_],0)\
      :: defines_var(X_INTRODUCED_9_);
      solve :: int_search(x,input_order,indomain_min,complete)\
      :: goal_hierarchy([int_min_goal(X_INTRODUCED_9_),max_goal(s),min_goal(X_INTRODUCED_2_)]) \
      satisfy;
      """;

  @Test
  void goalHierarchyGivesLexicographicOptimum() throws IOException {
    // x1 + x2 = 2 at least (x1 != x2 and x3 <= 10), then 2 x1 + x3 = 14 at most
    String out = run(HIERARCHY);
    assertEquals("x = array1d(1..3, [2, 0, 10]);\n----------\n==========\n", out);
    String all = run(HIERARCHY, "-a");
    List<int[]> solutions = solutions(all);
    assertTrue(solutions.size() > 1, all);
    assertTrue(all.endsWith("x = array1d(1..3, [2, 0, 10]);\n----------\n==========\n"), all);
  }

  @Test
  void annotationOrderAndBooleanGoals() throws IOException {
    String model =
        """
        var 0..3: a:: output_var;
        var 0..3: b:: output_var;
        var bool: p:: output_var;
        constraint int_lin_le([1,1],[a,b],4);
        constraint int_le_reif(3,a,p);
        solve :: pareto([sat_goal(p), max_goal(b)]) :: int_search([a,b],input_order,indomain_min,\
        complete) satisfy;
        """;
    // p (a >= 3) and then b <= 1, or not p and b = 3
    String out = run(model);
    assertEquals(
        Set.of("a = 3;\nb = 1;\np = true;\n", "a = 0;\nb = 3;\np = false;\n"),
        Set.copyOf(Arrays.asList(out.replace("==========\n", "").split("----------\n"))),
        out);
    assertTrue(out.endsWith("----------\n==========\n"), out);
  }

  @Test
  void unsatisfiableModel() throws IOException {
    String model =
        """
        var 0..3: a:: output_var;
        constraint int_lt(a,0);
        solve :: goal_hierarchy([min_goal(a)]) satisfy;
        """;
    assertEquals("=====UNSATISFIABLE=====\n", run(model));
    assertEquals("=====UNSATISFIABLE=====\n", run(model.replace("goal_hierarchy", "pareto")));
  }

  @Test
  void floatGoalIsIgnored() throws IOException {
    String model =
        """
        var 0.0..1.0: f:: output_var;
        solve :: goal_hierarchy([float_min_goal(f)]) satisfy;
        """;
    // solved as the satisfaction problem it is without the goal
    assertTrue(run(model).contains("----------\n"));
  }

  @Test
  void randomModelsMatchEnumeration() throws IOException {
    Random rnd = new Random(20261030L);
    String[][] options = {{}, {"-f"}, {"--lcg"}, {"--presolve", "on"}};
    for (int t = 0; t < 16; t++) {
      Instance in = Instance.random(rnd);
      String[] opt = options[t % options.length];
      List<int[]> all = in.enumerate();

      String lex = run(in.model("goal_hierarchy"), opt);
      String pareto = run(in.model("pareto"), opt);
      String message = in + " " + Arrays.toString(opt);
      if (all.isEmpty()) {
        assertEquals("=====UNSATISFIABLE=====\n", lex, message);
        assertEquals("=====UNSATISFIABLE=====\n", pareto, message);
        continue;
      }
      List<int[]> best = solutions(lex);
      assertEquals(1, best.size(), message + lex);
      assertTrue(lex.endsWith("==========\n"), message + lex);
      int[] optimum = all.stream().min(in::compare).orElseThrow();
      assertEquals(
          Arrays.toString(optimum), Arrays.toString(in.objectives(best.get(0))), message + lex);

      assertTrue(pareto.endsWith("==========\n"), message + pareto);
      Set<String> front = new TreeSet<>();
      for (int[] a : all) {
        if (all.stream().noneMatch(b -> in.dominates(b, a))) {
          front.add(Arrays.toString(a));
        }
      }
      Set<String> found = new TreeSet<>();
      for (int[] x : solutions(pareto)) {
        assertTrue(found.add(Arrays.toString(in.objectives(x))), message + pareto);
      }
      assertEquals(front, found, message + pareto);
    }
  }

  /** Binary constraints between four variables and two or three weighted-sum goals. */
  private record Instance(String constraints, int[][] neq, int[][] weights, boolean[] maximize) {

    @Override
    public String toString() {
      return constraints + Arrays.deepToString(weights) + Arrays.toString(maximize);
    }

    @Override
    public boolean equals(Object o) {
      return o instanceof Instance i && toString().equals(i.toString());
    }

    @Override
    public int hashCode() {
      return toString().hashCode();
    }

    static Instance random(Random rnd) {
      StringBuilder c = new StringBuilder();
      List<int[]> neq = new ArrayList<>();
      for (int i = 0; i < N; i++) {
        for (int j = i + 1; j < N; j++) {
          if (rnd.nextInt(10) < 4) {
            neq.add(new int[] {i, j});
            c.append("constraint int_ne(x").append(i).append(",x").append(j).append(");\n");
          }
        }
      }
      if (rnd.nextInt(10) == 0) {
        c.append("constraint int_lt(x0,0);\n");
        neq.add(new int[] {-1, -1});
      }
      int m = 2 + rnd.nextInt(2);
      int[][] weights = new int[m][N];
      boolean[] maximize = new boolean[m];
      for (int o = 0; o < m; o++) {
        for (int i = 0; i < N; i++) {
          weights[o][i] = rnd.nextInt(7) - 3;
        }
        maximize[o] = rnd.nextBoolean();
      }
      return new Instance(c.toString(), neq.toArray(new int[0][]), weights, maximize);
    }

    String model(String annotation) {
      StringBuilder s = new StringBuilder();
      for (int i = 0; i < N; i++) {
        s.append("var 0..").append(MAX_VALUE).append(": x").append(i).append(";\n");
      }
      for (int o = 0; o < weights.length; o++) {
        s.append("var -100..100: o").append(o).append(";\n");
      }
      s.append("array [1..").append(N).append("] of var int: x:: output_array([1..").append(N);
      s.append("]) = [x0");
      for (int i = 1; i < N; i++) {
        s.append(",x").append(i);
      }
      s.append("];\n").append(constraints);
      StringBuilder goals = new StringBuilder();
      for (int o = 0; o < weights.length; o++) {
        s.append("constraint int_lin_eq([");
        for (int i = 0; i < N; i++) {
          s.append(weights[o][i]).append(',');
        }
        s.append("-1],[x0,x1,x2,x3,o").append(o).append("],0);\n");
        goals.append(o == 0 ? "" : ",").append(maximize[o] ? "max_goal(o" : "int_min_goal(o");
        goals.append(o).append(')');
      }
      return s.append("solve :: ")
          .append(annotation)
          .append("([")
          .append(goals)
          .append("]) satisfy;\n")
          .toString();
    }

    List<int[]> enumerate() {
      List<int[]> all = new ArrayList<>();
      int[] x = new int[N];
      for (int c = 0; c < (int) Math.pow(MAX_VALUE + 1.0, N); c++) {
        int r = c;
        for (int i = 0; i < N; i++) {
          x[i] = r % (MAX_VALUE + 1);
          r /= MAX_VALUE + 1;
        }
        if (satisfied(x)) {
          all.add(objectives(x));
        }
      }
      return all;
    }

    boolean satisfied(int[] x) {
      for (int[] c : neq) {
        if (c[0] < 0 || x[c[0]] == x[c[1]]) {
          return false;
        }
      }
      return true;
    }

    int[] objectives(int[] x) {
      int[] v = new int[weights.length];
      for (int o = 0; o < v.length; o++) {
        for (int i = 0; i < N; i++) {
          v[o] += weights[o][i] * x[i];
        }
      }
      return v;
    }

    // lexicographic order, better first
    int compare(int[] a, int[] b) {
      for (int o = 0; o < a.length; o++) {
        if (a[o] != b[o]) {
          return maximize[o] ? Integer.compare(b[o], a[o]) : Integer.compare(a[o], b[o]);
        }
      }
      return 0;
    }

    boolean dominates(int[] a, int[] b) {
      boolean strictly = false;
      for (int o = 0; o < a.length; o++) {
        int d = maximize[o] ? a[o] - b[o] : b[o] - a[o];
        if (d < 0) {
          return false;
        }
        strictly |= d > 0;
      }
      return strictly;
    }
  }

  private static List<int[]> solutions(String out) {
    List<int[]> solutions = new ArrayList<>();
    Matcher m = X.matcher(out);
    while (m.find()) {
      solutions.add(
          Arrays.stream(m.group(1).split(","))
              .map(String::strip)
              .mapToInt(Integer::parseInt)
              .toArray());
    }
    return solutions;
  }

  private String run(String model, String... options) throws IOException {
    Path fzn = tmp.resolve("goals.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String[] args = Arrays.copyOf(options, options.length + 1);
    args[options.length] = fzn.toString();
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      assertEquals(0, new Fz2jacop().callMain(args));
    } finally {
      System.setOut(originalOut);
    }
    return out.toString(StandardCharsets.UTF_8);
  }

  @Test
  void aVariableNamedLikeAGoalVariableKeepsItsConstraintsAndOutput() throws IOException {
    // the goal was copied into a variable X_JACOP_GOAL_0_, declared again over the model's own:
    // the model's 3 <= X_JACOP_GOAL_0_ then held for the goal a, a + a <= 4 failed and the model
    // was refuted, and the model's variable was left out of the output
    String model =
        """
        var 0..3: a:: output_var;
        var 0..3: X_JACOP_GOAL_0_:: output_var;
        constraint int_lin_le([1,1],[a,X_JACOP_GOAL_0_],4);
        constraint int_le(3,X_JACOP_GOAL_0_);
        solve :: goal_hierarchy([max_goal(a)]) satisfy;
        """;
    assertEquals("a = 1;\nX_JACOP_GOAL_0_ = 3;\n----------\n==========\n", run(model));
  }

  // a space between pareto and its parenthesis, which the parser takes, hid the annotation from
  // the look at the end of the model: it was solved as a plain satisfaction, one solution
  @Test
  void aSpaceBeforeTheParenthesisOfParetoKeepsTheFront() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_ne(x,y);
        solve :: pareto ([min_goal(x), min_goal(y)]) satisfy;
        """;
    String front = "x = 1;\ny = 2;\n----------\nx = 2;\ny = 1;\n----------\n==========\n";
    assertEquals(front, run(model.replace("pareto (", "pareto(")));
    assertEquals(front, run(model));
  }

  // the solve item was read from the text: it had to start a line, and a comment after it with a
  // semicolon, or one inside the goal list, made the annotation look unsupported, so the model was
  // solved as a plain satisfaction; a comment before satisfy ended up in the solve item of every
  // subproblem, where it hid the objective
  @Test
  void theSolveItemIsReadAsTheParserReadsIt() throws IOException {
    String front = "x = 1;\ny = 2;\n----------\nx = 2;\ny = 1;\n----------\n==========\n";
    String declarations = "var 1..3: x :: output_var; var 1..3: y :: output_var;";
    String[] models = {
      declarations
          + " constraint int_ne(x,y); solve :: pareto([min_goal(x), min_goal(y)]) satisfy;\n",
      declarations
          + "\nconstraint int_ne(x,y);\nsolve :: pareto([min_goal(x), min_goal(y)]) satisfy; % a;\n",
      declarations
          + "\nconstraint int_ne(x,y);\nsolve :: pareto([min_goal(x), % a\nmin_goal(y)]) satisfy;\n",
      declarations
          + "\nconstraint int_ne(x,y);\nsolve :: pareto([min_goal(x), min_goal(y)]) % a\rsatisfy;\n",
      declarations
          + "\nconstraint int_ne(x,y) :: mzn_note(\"a;b\");\n"
          + "solve :: pareto([min_goal(x), min_goal(y)]) satisfy;\n"
    };
    for (String model : models) {
      assertEquals(front, run(model), model);
    }
  }

  // option -n was dropped for the subproblems and never applied to the goals: all improving
  // solutions and every point of the front were printed, with ==========, as without -n
  @Test
  void optionNPrintsAtMostThatManySolutions() throws IOException {
    String model =
        """
        var 0..5: x :: output_var;
        var 0..5: y :: output_var;
        constraint int_lin_le([1,1],[x,y],6);
        solve :: int_search([x,y],input_order,indomain_min,complete) \
        :: goal_hierarchy([max_goal(x), max_goal(y)]) satisfy;
        """;
    assertEquals("x = 0;\ny = 0;\n----------\nx = 1;\ny = 0;\n----------\n", run(model, "-n", "2"));
    assertEquals("x = 5;\ny = 1;\n----------\n==========\n", run(model, "-n", "1"));
    String pareto = model.replace("goal_hierarchy", "pareto");
    assertEquals(2, run(pareto, "-n", "2").split("----------\n", -1).length - 1);
    assertTrue(run(pareto, "-n", "2").endsWith("----------\n"));
    assertTrue(run(pareto, "-n", "6").endsWith("x = 1;\ny = 5;\n----------\n==========\n"));
  }

  // the subproblems were given the options as typed, so --num-solutions=5 went to each of them as
  // its own -n 5 and stopped it after five solutions: a dominated point came out with a time-out
  @Test
  void optionsWithAnEqualsSignAreReadForTheSubproblems() throws IOException {
    String model =
        """
        var 0..5: x :: output_var;
        var 0..5: y :: output_var;
        constraint int_lin_le([1,1],[x,y],6);
        solve :: int_search([x,y],input_order,indomain_min,complete) \
        :: pareto([max_goal(x), max_goal(y)]) satisfy;
        """;
    String front = run(model);
    assertTrue(front.endsWith("x = 1;\ny = 5;\n----------\n==========\n"), front);
    // the five points of the front, the most the option allows, so without ==========
    String five = front.substring(0, front.length() - "==========\n".length());
    assertEquals(five, run(model, "-n", "5"));
    assertEquals(five, run(model, "--num-solutions=5"));
  }

  // the goals were looked for in the last 1 MB of the model only: a search annotation of more
  // than 1 MB after goal_hierarchy hid it, and the model was solved as a plain satisfaction
  @Test
  void aGoalAnnotationBeforeALongSearchAnnotationIsRead() throws IOException {
    String v = "v".repeat(600);
    String vars = String.join(",", Collections.nCopies(2000, v));
    String model =
        "var 0..1: "
            + v
            + ";\nvar 1..3: x :: output_var;\nvar 1..3: y :: output_var;\n"
            + "constraint int_ne(x,y);\n"
            + "solve :: goal_hierarchy([max_goal(x), max_goal(y)]) :: int_search(["
            + vars
            + "], input_order, indomain_min, complete) satisfy;\n";
    assertTrue(model.length() > 1 << 20);
    assertEquals("x = 3;\ny = 2;\n----------\n==========\n", run(model, "--lcg", "off"));
  }

  // option -o was dropped for the subproblems and not applied to the goals: no file was written
  @Test
  void optionOWritesTheSolutionsToTheFile() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_ne(x,y);
        solve :: int_search([x,y],input_order,indomain_min,complete) \
        :: goal_hierarchy([max_goal(x), max_goal(y)]) satisfy;
        """;
    Path file = tmp.resolve("out.txt");
    String best = "x = 3;\ny = 2;\n----------\n";
    run(model, "-o", file.toString());
    assertEquals(best, Files.readString(file));
    // with -a every solution printed, as for one objective
    String all = run(model, "-a", "-o", file.toString());
    assertEquals(all.replace("==========\n", ""), Files.readString(file));
    assertTrue(all.endsWith(best + "==========\n"), all);
    String front = run(model.replace("goal_hierarchy", "pareto"), "-o", file.toString());
    assertEquals(front.replace("==========\n", ""), Files.readString(file));
    assertEquals(
        "=====UNSATISFIABLE=====\n",
        run(model.replace("int_ne(x,y)", "int_lt(x,1)"), "-o", file.toString()));
    assertEquals("=====UNSATISFIABLE=====", Files.readString(file));
  }

  // a run with goals returned before the command line set up its shutdown hook and watchdog: killed
  // by SIGTERM it printed nothing, though the best solution so far is kept back to be printed at
  // its end, and a run past its time-out went on until its search stopped
  @Test
  void aRunOfGoalsKilledOrPastItsTimeOutPrintsItsKeptSolution() throws Exception {
    // a dense knapsack: a first solution at once, no proof of the optimum for minutes
    StringBuilder model = new StringBuilder();
    int n = 80;
    StringJoiner xs = new StringJoiner(",");
    for (int i = 0; i < n; i++) {
      model.append("var 0..20: x").append(i).append(" :: output_var;\n");
      xs.add("x" + i);
    }
    model.append("var 0..100000: obj :: output_var;\n");
    for (int r = 0; r < n; r++) {
      StringJoiner c = new StringJoiner(",");
      long sum = 0;
      for (int i = 0; i < n; i++) {
        int w = 1 + (i * 37 + r * 11 + i * r) % 49;
        c.add(Integer.toString(w));
        sum += w;
      }
      model.append("constraint int_lin_le([" + c + "],[" + xs + "]," + sum * 5 + ");\n");
    }
    StringJoiner w = new StringJoiner(",");
    for (int i = 0; i < n; i++) {
      w.add(Integer.toString(1 + (i * 23) % 49));
    }
    model.append("constraint int_lin_eq([" + w + ",-1],[" + xs + ",obj],0);\n");
    model.append("solve :: goal_hierarchy([max_goal(obj), min_goal(x0)]) satisfy;\n");
    Path fzn = tmp.resolve("killed.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    Path javaBin = Path.of(System.getProperty("java.home"), "bin", "java");
    String out = "";
    // killed: later kills only when the run had no solution yet (a slow machine)
    for (long delay : new long[] {2500, 6000}) {
      Process p = start(javaBin, "-Dx=x", "-1", fzn);
      assertFalse(p.waitFor(delay, TimeUnit.MILLISECONDS), "the run ended before it was killed");
      p.destroy(); // SIGTERM
      assertTrue(p.waitFor(30, TimeUnit.SECONDS));
      out = Files.readString(tmp.resolve("killed.out")).replace("\r\n", "\n");
      if (!out.isEmpty() && !out.startsWith("=====UNKNOWN=====")) {
        break;
      }
    }
    assertTrue(out.endsWith("----------\n%% =====TIME-OUT=====\n"), out);
    assertEquals(1, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("\nobj = "), out);
    // past its time-out: the watchdog fires 2 s after the start (a grace of -28 s), the search
    // stops at 30 s
    Process p = start(javaBin, "-Djacop.fz.timeOutGrace=-28000", "30000", fzn);
    assertTrue(p.waitFor(20, TimeUnit.SECONDS), "the watchdog did not end the run");
    out = Files.readString(tmp.resolve("killed.out")).replace("\r\n", "\n");
    assertTrue(out.endsWith("%% =====TIME-OUT=====\n"), out);
    assertTrue(out.split("----------", -1).length - 1 <= 1, out);
  }

  // a run of the model from the command line, with a JVM property and the time-out (-1 for none)
  private Process start(Path javaBin, String property, String timeOut, Path fzn)
      throws IOException {
    List<String> command =
        new ArrayList<>(
            List.of(
                javaBin.toString(),
                property,
                "-cp",
                System.getProperty("java.class.path"),
                "org.jacop.fz.Fz2jacop",
                "--lcg",
                "off"));
    if (!timeOut.startsWith("-")) {
      command.addAll(List.of("-t", timeOut));
    }
    command.add(fzn.toString());
    ProcessBuilder pb = new ProcessBuilder(command);
    pb.redirectError(tmp.resolve("killed.err").toFile());
    // a file, not a pipe: destroy() closes the pipe before the hook has written to it
    pb.redirectOutput(tmp.resolve("killed.out").toFile());
    return pb.start();
  }

  // --gap and --proof went to every subproblem: a subproblem stopped by the gap printed no
  // ==========, so a run without a time-out ended with a dominated solution and TIME-OUT, and the
  // proof files left were those of the last temporary subproblem, not of the model
  @Test
  void gapAndProofAreNotPassedToTheSubproblems() throws IOException {
    String model =
        """
        var 0..10: x :: output_var;
        var 0..10: y :: output_var;
        var 0..30: z :: output_var;
        constraint int_lin_le([1,1],[x,y],10);
        constraint int_lin_eq([1,2,-1],[x,y,z],0);
        solve :: int_search([x,y],input_order,indomain_min,complete) \
        :: goal_hierarchy([max_goal(z), max_goal(x)]) satisfy;
        """;
    String optimum = "x = 0;\ny = 10;\nz = 20;\n----------\n==========\n";
    assertEquals(optimum, run(model));
    String gap = run(model, "--gap", "50");
    assertTrue(gap.endsWith(optimum), gap);
    assertTrue(gap.contains("%% --gap ignored"), gap);
    assertTrue(run(model, "--gap=50").endsWith(optimum));
    Path proof = tmp.resolve("goals-proof");
    String proved = run(model, "--proof", proof.toString());
    assertTrue(proved.endsWith(optimum), proved);
    assertTrue(proved.contains("%% --proof ignored"), proved);
    assertFalse(Files.exists(tmp.resolve("goals-proof.opb")));
  }

  // the copies of the goals were declared as var int and narrowed to JaCoP's range, so a model
  // that fails while it is read answered =====UNKNOWN===== and a time-out instead of
  // =====UNSATISFIABLE=====; a failure that may come from the narrowing of a goal of the model
  // itself still proves nothing
  @Test
  void modelFailingWhileReadIsUnsatisfiableUnderGoals() throws IOException {
    String body =
        """
        var bool: b :: output_var;
        var {-2,2}: x :: output_var;
        var 0..3: y :: output_var;
        constraint bool2int(b,x);
        """;
    String unsat = "=====UNSATISFIABLE=====\n";
    // bool2int fails when it is posted, with the comment of a constraint that fails while read;
    // the goal runs leave that comment out
    assertEquals("%% problem detected for bool2int\n" + unsat, run(body + "solve satisfy;\n"));
    assertEquals(
        unsat, run(body + "solve :: goal_hierarchy([max_goal(y),min_goal(x)]) satisfy;\n"));
    assertEquals(unsat, run(body + "solve :: pareto([max_goal(y),min_goal(x)]) satisfy;\n"));
    assertEquals(
        unsat, run(body + "solve :: goal_hierarchy([max_goal(y)]) satisfy;\n", "--lcg", "off"));
    String narrowed =
        """
        var int: y :: output_var;
        var bool: b :: output_var;
        constraint int_le(1000000000,y);
        solve :: goal_hierarchy([max_goal(y),max_goal(b)]) satisfy;
        """;
    String answer = run(narrowed);
    assertTrue(answer.startsWith("=====UNKNOWN=====\n"), answer);
  }

  // a Boolean variable as an integer goal has a copy declared var int equal to it, narrowed to
  // JaCoP's range, and the narrowing was not shown harmless for a Boolean: the search printed one
  // solution without a proof and a time-out, and the later goals were never optimised (x = 2)
  @Test
  void booleanVariableAsIntegerGoalIsProved() throws IOException {
    String body =
        """
        var bool: b :: output_var;
        var 0..3: x :: output_var;
        constraint int_le_reif(x,1,b);
        """;
    assertEquals(
        "b = false;\nx = 3;\n----------\n==========\n",
        run(body + "solve :: goal_hierarchy([min_goal(b),max_goal(x)]) satisfy;\n"));
    assertEquals(
        "b = true;\nx = 1;\n----------\n==========\n",
        run(body + "solve :: goal_hierarchy([max_goal(b),max_goal(x)]) satisfy;\n"));
    String front =
        run(
            """
            array[1..2] of var bool: a :: output_array([1..2]);
            var 0..3: x :: output_var;
            constraint int_le_reif(x,1,a[1]);
            constraint bool_not(a[1],a[2]);
            solve :: pareto([max_goal(a[2]),sat_goal(a[1]),max_goal(x)]) satisfy;
            """);
    assertTrue(front.endsWith("----------\n==========\n"), front);
    assertTrue(front.contains("x = 3;\na = array1d(1..2, [false, true]);\n"), front);
    assertTrue(front.contains("x = 1;\na = array1d(1..2, [true, false]);\n"), front);
    // the same without goals: the copy as the objective
    String plain =
        run(
            """
            var bool: b :: output_var;
            var 0..3: x :: output_var;
            var int: g :: output_var = b;
            constraint int_le_reif(x,1,b);
            solve minimize g;
            """);
    assertTrue(plain.endsWith("g = 0;\n----------\n==========\n"), plain);
  }
}
