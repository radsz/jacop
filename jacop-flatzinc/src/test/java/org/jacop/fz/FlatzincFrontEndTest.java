/*
 * FlatzincFrontEndTest.java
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
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.OutputStream;
import java.io.PrintStream;
import java.io.UncheckedIOException;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.math.BigDecimal;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Duration;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.StringJoiner;
import java.util.TreeSet;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import org.jacop.constraints.regular.Regular;
import org.jacop.constraints.table.HybridTable;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.Var;
import org.jacop.floats.core.FloatDomain;
import org.jacop.fz.constraints.AlldifferentDetector;
import org.jacop.fz.constraints.ClausalCompiler;
import org.jacop.fz.constraints.CommonSubexpressions;
import org.jacop.fz.constraints.LinearOverlapDetector;
import org.jacop.fz.constraints.PartialCopyDetector;
import org.jacop.fz.constraints.Support;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.restart.RestartHook;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Regression tests for the translation of FlatZinc constraints to JaCoP constraints.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class FlatzincFrontEndTest {

  @TempDir Path tmp;

  /** The exit status of the last {@link #run} call. */
  private int lastStatus;

  @Test
  void boolEqReifWithConstantNextToChanneledIntEqReif() throws IOException {
    // x has two int_eq_reif with constants on its 0/1 view, which are collected into one
    // channeling constraint. bool_eq_reif(x, false, r) was skipped as if it had been collected
    // too, which left r unconstrained.
    String fzn =
        """
        var bool: x:: output_var;
        var 0..1: xi;
        var bool: a;
        var bool: c;
        var bool: r:: output_var;
        constraint bool2int(x,xi);
        constraint int_eq_reif(xi,1,a);
        constraint int_eq_reif(xi,0,c);
        constraint bool_eq_reif(x,false,r);
        solve satisfy;
        """;

    assertEquals(Set.of("r = false; x = true;", "r = true; x = false;"), solveAll(fzn));
  }

  @Test
  void argumentsParseWithTokenKindLookahead() throws IOException {
    // the parser picks set literals, array accesses and packed int array elements by token kinds,
    // which replaced syntactic lookaheads; each form of argument still reads as before
    String fzn =
        """
        var 1..5: x:: output_var;
        var 1..5: y:: output_var;
        array [1..2] of var 1..5: a = [x, y];
        var bool: b;
        constraint set_in(x, {1, 3, 5});
        constraint set_in(y, 2..4);
        constraint int_lt(a[1], a[2]);
        constraint int_lin_le([1, -1], [x, 4], 0);
        constraint int_lin_le([1, 1, 1], [x, y, 0], 9);
        constraint bool_clause([b], []);
        solve satisfy;
        """;

    assertEquals(
        Set.of("x = 1; y = 2;", "x = 1; y = 3;", "x = 1; y = 4;", "x = 3; y = 4;"), solveAll(fzn));
  }

  @Test
  void valueChoiceIndomainIsAscendingOrderWithoutWarning() throws IOException {
    // indomain is the MiniZinc value choice "assign values in ascending order"; it was searched as
    // indomain_min but reported on stderr as a not implemented value choice
    String fzn =
        """
        array [1..2] of var 1..3: x:: output_array([1..2]);
        constraint int_ne(x[1],x[2]);
        solve :: int_search(x,input_order,indomain,complete) satisfy;
        """;
    ByteArrayOutputStream errors = new ByteArrayOutputStream();
    PrintStream originalErr = System.err;
    List<String> solutions;
    try (PrintStream capture = new PrintStream(errors, true, StandardCharsets.UTF_8)) {
      System.setErr(capture);
      solutions = solveAllInOrder(fzn);
    } finally {
      System.setErr(originalErr);
    }
    assertEquals("x = array1d(1..2, [1, 2]);", solutions.get(0));
    assertEquals(6, solutions.size());
    assertFalse(errors.toString(StandardCharsets.UTF_8).contains("indomain"), errors::toString);
  }

  @Test
  void secondBool2IntOfAnIntegerJoinsTheTwoBooleans() throws IOException {
    // x is the alias of a after the first bool2int; the second one, which makes b equal to a, was
    // dropped with "Double int var alias for bool var", so a != b was accepted
    String fzn =
        """
        var bool: a:: output_var;
        var bool: b:: output_var;
        var 0..1: x:: output_var;
        constraint bool2int(a,x);
        constraint bool2int(b,x);
        solve satisfy;
        """;

    assertEquals(
        Set.of("a = false; b = false; x = 0;", "a = true; b = true; x = 1;"), solveAll(fzn));
  }

  /**
   * Four variables in 1..3 that must differ pairwise, after eight free variables, all left out of
   * the search annotation. int_ne finds no conflict until three of them are fixed.
   */
  private static String pigeonsAfterFreeVariables(int lastMax) {
    StringBuilder fzn = new StringBuilder("var 1..2: s:: output_var;\n");
    for (int i = 1; i <= 8; i++) {
      fzn.append("var 1..2: a").append(i).append(":: output_var;\n");
    }
    for (int i = 1; i <= 4; i++) {
      fzn.append("var 1..").append(i == 4 ? lastMax : 3).append(": z").append(i);
      fzn.append(":: output_var;\n");
    }
    for (int i = 1; i <= 4; i++) {
      for (int j = i + 1; j <= 4; j++) {
        fzn.append("constraint int_ne(z").append(i).append(",z").append(j).append(");\n");
      }
    }
    return fzn.append("solve :: int_search([s],input_order,indomain_min,complete) satisfy;\n")
        .toString();
  }

  /** Five tasks using 500,000,000 each: their sum wrapped below the capacity in int. */
  @Test
  void aCumulativeWhoseResourceSumPassesIntIsStillPosted() throws IOException {
    String model =
        """
        var 0..7: s0 :: output_var;
        var 0..7: s1 :: output_var;
        var 0..7: s2 :: output_var;
        var 0..7: s3 :: output_var;
        var 0..7: s4 :: output_var;
        constraint jacop_cumulative([s0,s1,s2,s3,s4],[2,2,2,2,2],
          [500000000,500000000,500000000,500000000,500000000],500000000);
        solve satisfy;
        """;
    String out = run(model)[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  /** The empty word is accepted only when the start state is final. */
  @Test
  void aRegularOverNoVariableFailsWhenTheStartStateIsNotFinal() throws IOException {
    String head = "var 0..1: y :: output_var;\n";
    String tail = "solve satisfy;\n";
    for (String call :
        new String[] {
          "jacop_regular([],2,2,[1,2,2,2],1,%s,1)", "jacop_regular_set([],2,3..4,[1,2,2,2],1,%s,3)"
        }) {
      String rejected = head + "constraint " + String.format(call, "{2}") + ";\n" + tail;
      assertTrue(run(rejected, "-a")[0].contains("=====UNSATISFIABLE====="), rejected);
      String accepted = head + "constraint " + String.format(call, "{1}") + ";\n" + tail;
      assertEquals(Set.of("y = 0;", "y = 1;"), solveAll(accepted), accepted);
    }
  }

  /** x repeated three times with weights of 1,500,000,000 each: the merged item passed an int. */
  @Test
  void aKnapsackWhoseRepeatedItemPassesIntIsPostedAsSums() throws IOException {
    String model =
        """
        var 0..1: x :: output_var;
        var 0..536870000: W :: output_var;
        var 0..10: P :: output_var;
        constraint jacop_knapsack([1500000000,1500000000,1500000000],[1,1,1],W,P,[x,x,x]);
        solve satisfy;
        """;
    assertEquals(Set.of("P = 0; W = 0; x = 0;"), solveAll(model));
  }

  /** Five elements of weight 500,000,000: the sum of the possible elements wrapped in int. */
  @Test
  void aSetSumWhoseWeightsPassIntKeepsItsSolutions() throws IOException {
    String model =
        """
        var set of 1..5: s :: output_var;
        var 0..536870000: t :: output_var;
        constraint jacop_sum_set([1,2,3,4,5],
          [500000000,500000000,500000000,500000000,500000000], s, t);
        solve satisfy;
        """;
    assertEquals(6, solveAll(model).size());
  }

  @Test
  void completionSearchBacktracksToTheLastConflict() throws IOException {
    // The variables the annotation leaves out are labelled by a search JaCoP adds. Without last
    // conflict it tried every assignment of a1..a8 before finding that z1..z4 never fit (3072
    // failures); with it z is branched on first again after each failure (kidney-exchange,
    // MiniZinc Challenge 2023: 4.7 million nodes against Choco's 22 thousand).
    String out = run(pigeonsAfterFreeVariables(3), "-s")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    Matcher fm = Pattern.compile("%%%mzn-stat: failures=(\\d+)").matcher(out);
    assertTrue(fm.find(), out);
    int failures = Integer.parseInt(fm.group(1));
    assertTrue(failures < 200, out);
  }

  @Test
  void completionSearchWithLastConflictFindsAllSolutions() throws IOException {
    // z4 = 4 and z1..z3 a permutation of 1..3: 6 solutions for each of the 2^9 values of s and a.
    assertEquals(512 * 6, solveAll(pigeonsAfterFreeVariables(4)).size());
  }

  @Test
  void floatSettingsOfAnEarlierRunDoNotCarryOver() throws IOException {
    // FloatDomain keeps precision and print format in static fields. The FlatZinc tests run many
    // models in one JVM, and a float_search precision or --format of one model changed the output
    // of the next (upTo5min/arbitrage_loops5 printed other digits after a float_search model).
    String first =
        """
        var 0.0..10.0: y:: output_var;
        constraint float_lin_eq([3.0],[y],1.0);
        solve :: float_search([y],0.5,input_order,indomain_split,complete) satisfy;
        """;
    String second =
        """
        var 0.0..2.0: x:: output_var;
        constraint float_times(x,x,2.0);
        solve satisfy;
        """;

    assertTrue(run(first, "--format", "0.01")[0].contains("y = 0.33;"));
    String out = run(second)[0];
    // the solution is one of the two doubles around sqrt(2), not an interval of precision 0.5
    assertTrue(
        out.contains("x = 1.4142135623730951;") || out.contains("x = 1.414213562373095;"), out);
    assertEquals(FloatDomain.DEFAULT_PRECISION, FloatDomain.precision());
  }

  @Test
  void valuePrecedeChainIsDomainConsistentForTheWholeChain() throws IOException {
    // Walsh's example with values 5, 3, 8, 9: each pair of consecutive values is consistent but
    // the chain forbids x2 = 5. Pairwise ValuePrecede needed a failed decision to find it.
    String fzn =
        """
        var 5..5: x1;
        var {3,5}: x2:: output_var;
        var {5,8}: x3;
        var {8,9}: x4;
        constraint jacop_value_precede_chain_int([5,3,8,9],[x1,x2,x3,x4,x2]);
        solve :: int_search([x2],input_order,indomain_max,complete) satisfy;
        """;

    String out = run(fzn, "-s")[0];
    assertTrue(out.contains("x2 = 3;"), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
  }

  @Test
  void productOfZeroOneVariableAndConstantHasOnlyTwoValues() throws IOException {
    // y2 = 7 * b2 cannot be 5, so only y1 = 5 * b1 can give the 5 the count needs and b1 = 1.
    // XmulCeqZ is bounds consistent and left y2 in 0..7, which needed a failed decision b1 = 0
    // (vaccine, fixed search).
    String fzn =
        """
        var 0..1: b1:: output_var;
        var 0..1: b2:: output_var;
        var 0..5: y1;
        var 0..7: y2;
        constraint int_lin_eq([5,-1],[b1,y1],0);
        constraint int_lin_eq([7,-1],[b2,y2],0);
        constraint jacop_count_values_bounds([y1,y2],[5],[1],[2]);
        solve :: int_search([b1,b2],input_order,indomain_min,complete) satisfy;
        """;

    String out = run(fzn, "-s")[0];
    assertTrue(out.contains("b1 = 1;"), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
  }

  @Test
  void allDifferentOverSmallDenseDomainsIsDomainConsistent() throws IOException {
    // a and b take 1 and 3, so c = 2. A dense all_different was bounds consistent, which does not
    // see the hole in a and b and needed a failed decision c = 1 (sudoku_opt, fixed search).
    String fzn =
        """
        var {1,3}: a;
        var {1,3}: b;
        var 1..3: c:: output_var;
        constraint jacop_alldiff([a,b,c]);
        solve :: int_search([c],input_order,indomain_min,complete) satisfy;
        """;

    String out = run(fzn, "-s")[0];
    assertTrue(out.contains("c = 2;"), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
  }

  @Test
  void reifiedAllEqualOfThreeFindsNoCommonValueWithoutSearch() throws IOException {
    // x1 and x3 have no common value, so b must be false before any search. Three variables
    // were posted as b <-> (x1 = x2 /\ x2 = x3), which only looks at neighbouring pairs and
    // needed a failed decision b = true.
    String fzn =
        """
        var 1..1: x1;
        var 1..2: x2;
        var 2..2: x3;
        var bool: b:: output_var;
        constraint jacop_all_equal_int_reif([x1,x2,x3],b);
        solve :: bool_search([b],input_order,indomain_max,complete) satisfy;
        """;

    String out = run(fzn, "-s")[0];
    assertTrue(out.contains("b = false;"), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
  }

  @Test
  void searchAnnotationsAcceptConstants() throws IOException {
    // MiniZinc's -O3 and above fix variables before writing the FlatZinc, so a search annotation
    // can list Boolean constants; they were rejected with "Wrong parameter"
    String fzn =
        """
        var bool: b:: output_var;
        var 0..1: x:: output_var;
        constraint bool2int(b, x);
        solve :: seq_search([bool_search([true, b, false], input_order, indomain_min, complete),\
         int_search([3, x], input_order, indomain_min, complete)]) satisfy;
        """;

    String[] out = run(fzn);
    assertTrue(out[0].contains("b = false;") && out[0].contains("x = 0;"), out[0] + out[1]);
  }

  @Test
  void intSearchAcceptsBool2intOfBooleans() throws IOException {
    // MiniZinc 2.8 writes the Booleans of an int_search as bool2int(b) (rel2onto); the annotation
    // was rejected with a ClassCastException
    String fzn =
        """
        var bool: a:: output_var;
        var bool: b:: output_var;
        var 0..2: x:: output_var;
        constraint bool_clause([a, b], []);
        solve :: seq_search([int_search([bool2int(b), bool2int(a)], input_order, indomain_min,\
         complete), int_search([x], input_order, indomain_max, complete)]) satisfy;
        """;

    for (String[] options : new String[][] {{}, {"--lcg"}}) {
      String[] out = run(fzn, options);
      assertTrue(
          out[0].contains("a = true;")
              && out[0].contains("b = false;")
              && out[0].contains("x = 2;"),
          out[0] + out[1]);
    }
  }

  @Test
  void strictlyIncreasingOfARepeatedVariableIsUnsatisfiable() throws IOException {
    // strictly_increasing([x, x]) was posted as XltY(x, x), which throws, so the model was
    // reported as an error instead of unsatisfiable
    String fzn =
        """
        var 1..3: x:: output_var;
        constraint jacop_strictly_increasing([x,x]);
        solve satisfy;
        """;

    String[] out = run(fzn);
    assertTrue(out[0].contains("=====UNSATISFIABLE====="), out[0] + out[1]);

    String nonStrict =
        """
        var 1..3: x:: output_var;
        constraint jacop_decreasing([x,x]);
        solve satisfy;
        """;
    assertEquals(Set.of("x = 1;", "x = 2;", "x = 3;"), solveAll(nonStrict));
  }

  @Test
  void searchOnOutputVariablesAssignsTheOtherVariablesToo() throws IOException {
    // The annotated search labels only x and then the output variables, also only x. For x = 1
    // y, z and w must be pairwise different values in 1..2, which propagation of int_ne does not
    // detect, so x = 1 was reported as a solution without y, z and w having values.
    String fzn =
        """
        var 1..2: x:: output_var;
        var 2..3: x1;
        var 1..3: y;
        var 1..3: z;
        var 1..3: w;
        constraint int_lin_eq([1,-1],[x1,x],1);
        constraint int_le(y,x1);
        constraint int_le(z,x1);
        constraint int_le(w,x1);
        constraint int_ne(y,z);
        constraint int_ne(y,w);
        constraint int_ne(z,w);
        solve :: int_search([x], input_order, indomain_min, complete) satisfy;
        """;

    assertEquals(Set.of("x = 2;"), solveAll(fzn));
  }

  @Test
  void mddWithRepeatedVariableAndNonDeterministicEdges() throws IOException {
    // jacop_mdd is the native mdd and mdd_nondet. The diagram over [x1, x2, x1] has two edges
    // leaving the root with the value 1, labels given as sets and ranges, and x1 twice, which the
    // front end replaces by a copy. Allowed words: (0,0,0..1), (1,0,0..1), (1,2,0..1), so with the
    // repeated x1 the solutions are x1 = 0, x2 = 0; x1 = 1, x2 = 0 and x1 = 1, x2 = 2.
    String fzn =
        """
        var 0..2: x1:: output_var;
        var 0..2: x2:: output_var;
        constraint jacop_mdd([x1,x2,x1],[1,2,2,3],[1,1,2,3,4],[0..1,{1},{0},{2},0..1],[2,3,4,4,0]);
        solve satisfy;
        """;

    assertEquals(Set.of("x1 = 0; x2 = 0;", "x1 = 1; x2 = 0;", "x1 = 1; x2 = 2;"), solveAll(fzn));
  }

  @Test
  void equalLongSetArraysAreKeptOnceAndDifferentOnesApart() throws IOException {
    // Set arrays of 1024 or more sets are kept once for each content (MiniZinc repeats the label
    // sets of an MDD for every constraint). S1 and S2 are equal, S3 differs in its last set only:
    // x and y may take 0..2 and z 0..3.
    int n = 1024;
    StringBuilder sets = new StringBuilder();
    StringBuilder other = new StringBuilder();
    StringBuilder from = new StringBuilder();
    StringBuilder to = new StringBuilder();
    for (int i = 0; i < n; i++) {
      String sep = i == 0 ? "" : ",";
      sets.append(sep).append('{').append(i % 3).append('}');
      other.append(sep).append('{').append(i == n - 1 ? 3 : i % 3).append('}');
      from.append(sep).append(1);
      to.append(sep).append(0);
    }
    String fzn =
        "array [1..%d] of set of int: S1 = [%s];%n".formatted(n, sets)
            + "array [1..%d] of set of int: S2 = [%s];%n".formatted(n, sets)
            + "array [1..%d] of set of int: S3 = [%s];%n".formatted(n, other)
            + "array [1..%d] of int: F = [%s];%n".formatted(n, from)
            + "array [1..%d] of int: T = [%s];%n".formatted(n, to)
            + """
            var 0..5: x:: output_var;
            var 0..5: y:: output_var;
            var 0..5: z:: output_var;
            constraint jacop_mdd([x],[1],F,S1,T);
            constraint jacop_mdd([y],[1],F,S2,T);
            constraint jacop_mdd([z],[1],F,S3,T);
            solve satisfy;
            """;
    Set<String> expected = new HashSet<>();
    for (int x = 0; x <= 2; x++) {
      for (int y = 0; y <= 2; y++) {
        for (int z = 0; z <= 3; z++) {
          expected.add("x = " + x + "; y = " + y + "; z = " + z + ";");
        }
      }
    }
    assertEquals(expected, solveAll(fzn));
  }

  @Test
  void equalSetsOfLongSetArraysAreKeptOnce(@TempDir Path dir) throws IOException {
    // The label sets of an MDD repeat a few sets millions of times (31 million sets, 4.2 GB while
    // MagicSquare-mdd-16 of XCSP 2023 was read). Sets of arrays of 1024 or more sets are kept once
    // for each content; shorter arrays keep their own sets. z may take 0..3, x and y 0..2.
    int n = 1024;
    StringBuilder sets = new StringBuilder();
    StringBuilder other = new StringBuilder();
    StringBuilder from = new StringBuilder();
    StringBuilder to = new StringBuilder();
    for (int i = 0; i < n; i++) {
      String sep = i == 0 ? "" : ",";
      sets.append(sep).append('{').append(i % 3).append('}');
      other.append(sep).append(i == n - 1 ? "1..3" : "{" + i % 3 + "}");
      from.append(sep).append(1);
      to.append(sep).append(0);
    }
    String model =
        "array [1..%d] of set of int: S1 = [%s];%n".formatted(n, sets)
            + "array [1..%d] of set of int: S2 = [%s];%n".formatted(n, other)
            + "array [1..3] of set of int: S3 = [{0},{1},{0}];\n"
            + "array [1..%d] of int: F = [%s];%n".formatted(n, from)
            + "array [1..%d] of int: T = [%s];%n".formatted(n, to)
            + """
            var 0..5: x:: output_var;
            var 0..5: y:: output_var;
            var 0..5: z:: output_var;
            constraint jacop_mdd([x],[1],F,S1,T);
            constraint jacop_mdd([y],[1],[1,1,1],S3,[0,0,0]);
            constraint jacop_mdd([z],[1],F,S2,T);
            solve satisfy;
            """;
    Path fzn = dir.resolve("sets.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    PrintStream out = System.out;
    Tables tables;
    try (PrintStream quiet = new PrintStream(OutputStream.nullOutputStream())) {
      System.setOut(quiet);
      FlatzincLoader loader = new FlatzincLoader(new String[] {fzn.toString()});
      loader.load();
      tables = loader.getTables();
    } finally {
      System.setOut(out);
    }
    IntDomain[] s1 = tables.getSetArray("S1");
    IntDomain[] s2 = tables.getSetArray("S2");
    IntDomain[] s3 = tables.getSetArray("S3");
    assertSame(s1[0], s1[3]);
    assertSame(s1[1], s2[1]);
    assertNotSame(s1[0], s1[1]);
    assertNotSame(s2[n - 2], s2[n - 1]);
    assertTrue(new IntervalDomain(1, 3).eq(s2[n - 1]));
    assertNotSame(s3[0], s3[2]);

    Set<String> expected = new HashSet<>();
    for (int x = 0; x <= 2; x++) {
      for (int y = 0; y <= 1; y++) {
        for (int z = 0; z <= 3; z++) {
          expected.add("x = " + x + "; y = " + y + "; z = " + z + ";");
        }
      }
    }
    assertEquals(expected, solveAll(model));
  }

  @Test
  void mddLibraryPassesTheDiagramArraysAsTheyAre() throws IOException {
    // array1d makes a new array at each call and MiniZinc keeps only a few for reuse: with it,
    // WordDesign2-words-mdd-025 (XCSP 2023) got 31 copies of its diagram of 1.8 million edges in
    // the FlatZinc (1.1 GB, 7 GB to flatten) and the larger sizes did not flatten at all.
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file : List.of("fzn_mdd.mzn", "fzn_mdd_nondet.mzn", "fzn_cost_mdd.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      for (String array : List.of("level", "from", "label", "cost", "to")) {
        assertFalse(text.contains("array1d(" + array + ")"), file + " copies " + array);
      }
    }
  }

  @Test
  void outputFileGetsEverySolutionWhenAllAreRequested() throws IOException {
    // With -a the output file kept only the last solution, so golden files of the MiniZinc
    // based tests could not record all solutions.
    Path fzn = tmp.resolve("all.fzn");
    Path out = tmp.resolve("all.out");
    Files.writeString(fzn, "var 1..3: x:: output_var;\nsolve satisfy;\n", StandardCharsets.UTF_8);
    new Fz2jacop().callMain(new String[] {"-a", "--outputfile", out.toString(), fzn.toString()});

    assertEquals(
        "x = 1;\n----------\nx = 2;\n----------\nx = 3;\n----------\n",
        Files.readString(out, StandardCharsets.UTF_8));
  }

  @Test
  void allSolutionsAreReportedOncePerAssignmentOfOutputVariables() throws IOException {
    // The default search labelled every variable, so with -a x = 0 was reported twice: once for
    // each value of b, which x = 0 leaves free and which is not an output variable.
    String fzn =
        """
        var 0..1: x:: output_var;
        var bool: b;
        constraint int_eq_imp(x,0,b);
        solve satisfy;
        """;

    assertEquals(List.of("x = 0;", "x = 1;"), solveAllInOrder(fzn));
  }

  @Test
  void allSolutionsAreReportedOnceWhenProbingFixesTheOutputVariables() throws IOException {
    // Root probing of presolve fixes x (x = 1 forces y = 2 > x). With every output variable fixed
    // the front end labelled every variable instead, so x = 2 was reported once for each
    // assignment of z, b1 and b2, which are not output variables (hakank_kaprekars_constant2).
    String fzn =
        """
        var 1..2: x:: output_var;
        var 1..2: y;
        var 1..3: z;
        var bool: b1;
        var bool: b2;
        constraint int_ne(x,y);
        constraint int_le(y,x);
        constraint int_le_imp(z,1,b1);
        constraint int_ge_imp(z,3,b2);
        constraint bool_clause([b1,b2],[]);
        solve :: int_search([x], input_order, indomain_min, complete) satisfy;
        """;

    assertEquals(List.of("x = 2;"), solveAllInOrder(fzn, "--presolve", "on"));
    assertEquals(List.of("x = 2;"), solveAllInOrder(fzn, "--presolve", "off"));
  }

  @Test
  void presolveDoesNotEliminateABooleanDefinedBySetMembership() throws IOException {
    // b occurs only in set_in_reif(1,s,b), so variable elimination took the reification as its
    // definition; the postsolve copies only integer variables and failed on s with a
    // ClassCastException (submultisetsum, superset_package_deps)
    String fzn =
        """
        var set of 1..2: s:: output_var;
        var bool: b;
        constraint set_in_reif(1,s,b);
        solve satisfy;
        """;

    List<String> all = List.of("s = 1..1;", "s = 1..2;", "s = 2..2;", "s = {};");
    assertEquals(new TreeSet<>(all), new TreeSet<>(solveAllInOrder(fzn, "--presolve", "on")));
    assertEquals(new TreeSet<>(all), new TreeSet<>(solveAllInOrder(fzn, "--presolve", "off")));
  }

  @Test
  void linearDisequalityOfTwoVariablesWithOppositeUnitWeightsKeepsItsSign() throws IOException {
    // int_lin_ne_reif/_imp([-1,1],[x,y],c,b) was posted as x - y != c, the sign of c lost when the
    // variables were reordered by coefficient (fuzz model 700463: 170 solutions instead of 180)
    for (String kind : List.of("reif", "imp")) {
      for (int[] w : new int[][] {{-1, 1}, {1, -1}}) {
        String fzn =
            """
            var 0..3: x:: output_var;
            var 0..3: y:: output_var;
            var bool: b:: output_var;
            constraint int_lin_ne_%s([%d,%d],[x,y],2,b);
            solve satisfy;
            """
                .formatted(kind, w[0], w[1]);
        Set<String> expected = new TreeSet<>();
        for (int x = 0; x <= 3; x++) {
          for (int y = 0; y <= 3; y++) {
            boolean ne = w[0] * x + w[1] * y != 2;
            for (boolean b : new boolean[] {false, true}) {
              if (kind.equals("reif") ? b == ne : !b || ne) {
                expected.add("b = " + b + "; x = " + x + "; y = " + y + ";");
              }
            }
          }
        }
        assertEquals(
            expected, new TreeSet<>(solveAllInOrder(fzn)), kind + " " + Arrays.toString(w));
      }
    }
  }

  // The front end maps each builtin to one of many special cases (by weights, constants, aliasing
  // and annotations); a slip in one of them, such as the sign of int_lin_ne_imp([-1,1],...), only
  // shows on the inputs that reach it. Random small calls of each builtin, under several option
  // sets, must give exactly the solutions of enumeration.
  @Test
  void builtinsAgreeWithEnumeration() throws IOException {
    int trials = Integer.getInteger("builtins.trials", 300);
    String[][] options = {{}, {"--presolve", "on"}, {"--lcg"}, {"-sat"}};
    Random rnd = new Random(20261030);
    List<Builtin> calls = new ArrayList<>();
    // every comparison of one or two unit-weight terms, the shapes with their own special cases
    int[][] unitWeights = {{1}, {-1}, {1, 1}, {1, -1}, {-1, 1}, {-1, -1}};
    for (String op : new String[] {"eq", "ne", "le", "lt"}) {
      for (String kind : new String[] {"", "_reif", "_imp"}) {
        for (int[] w : unitWeights) {
          calls.add(randomBuiltin(rnd, "int_lin_" + op + kind, w));
        }
      }
    }
    for (int t = 0; t < trials; t++) {
      calls.add(randomBuiltin(rnd, null, null));
    }
    for (int t = 0; t < calls.size(); t++) {
      Builtin b = calls.get(t);
      String[] opts = options[t % options.length];
      Set<String> found = new TreeSet<>(solveAllInOrder(b.fzn, opts));
      found.remove("=====UNSATISFIABLE=====");
      assertEquals(b.expected, found, b.fzn + String.join(" ", opts));
    }
  }

  private record Builtin(String fzn, Set<String> expected) {}

  /**
   * A random call of a random builtin, or of the given int_lin_* builtin with the given weights.
   */
  private static Builtin randomBuiltin(Random rnd, String linear, int[] weights) {
    String[] cmp = {"eq", "ne", "le", "lt"};
    String[] kinds = {"", "_reif", "_imp"};
    String op = cmp[rnd.nextInt(cmp.length)];
    String kind = kinds[rnd.nextInt(kinds.length)];
    int k;
    int[] w;
    String name;
    boolean bools = false;
    switch (linear != null ? -1 : rnd.nextInt(4)) {
      case -1 -> {
        k = weights.length;
        w = weights;
        name = linear;
        op = linear.split("_")[2];
        kind = linear.substring(("int_lin_" + op).length());
      }
      case 0 -> {
        // int_lin_*: weights of both unit signs and larger, with a repeated variable at times
        k = 1 + rnd.nextInt(4);
        w = new int[k];
        for (int i = 0; i < k; i++) {
          w[i] = rnd.nextBoolean() ? (rnd.nextBoolean() ? 1 : -1) : rnd.nextInt(7) - 3;
          w[i] = w[i] == 0 ? 2 : w[i];
        }
        name = "int_lin_" + op + kind;
      }
      case 1 -> {
        k = 2;
        w = new int[] {1, -1};
        name = "int_" + op + kind;
      }
      case 2 -> {
        k = 2;
        w = new int[] {1, -1};
        bools = true;
        name = "bool_" + op + kind;
      }
      default -> {
        String[] ar = {"int_plus", "int_times", "int_div", "int_mod", "int_min", "int_max"};
        name = ar[rnd.nextInt(ar.length)];
        k = 3;
        w = null;
        kind = "";
      }
    }
    int c = rnd.nextInt(9) - 4;
    int[] lo = new int[k];
    int[] hi = new int[k];
    int[] aVar = new int[k];
    for (int i = 0; i < k; i++) {
      lo[i] = bools ? 0 : rnd.nextInt(7) - 3;
      hi[i] = bools ? 1 : lo[i] + rnd.nextInt(4);
      aVar[i] = i > 0 && rnd.nextInt(5) == 0 ? aVar[rnd.nextInt(i)] : i;
    }
    StringBuilder fzn = new StringBuilder();
    StringJoiner args = new StringJoiner(",");
    for (int i = 0; i < k; i++) {
      if (aVar[i] == i) {
        fzn.append(bools ? "var bool" : "var " + lo[i] + ".." + hi[i]).append(": x").append(i);
        fzn.append(":: output_var;\n");
      }
      args.add("x" + aVar[i]);
    }
    boolean reif = !kind.isEmpty();
    if (reif) {
      fzn.append("var bool: b:: output_var;\n");
    }
    String call;
    if (name.startsWith("int_lin_")) {
      StringJoiner ws = new StringJoiner(",");
      for (int x : w) {
        ws.add(Integer.toString(x));
      }
      call = name + "([" + ws + "],[" + args + "]," + c + (reif ? ",b" : "") + ")";
    } else {
      call = name + "(" + args + (reif ? ",b" : "") + ")";
    }
    fzn.append("constraint ").append(call).append(";\nsolve satisfy;\n");

    Set<String> expected = new TreeSet<>();
    int[] v = new int[k];
    int[] value = new int[k];
    String fName = name;
    String fKind = kind;
    String fOp = op;
    boolean fBools = bools;
    enumerateBuiltin(
        0,
        v,
        lo,
        hi,
        aVar,
        () -> {
          for (int i = 0; i < k; i++) {
            value[i] = v[aVar[i]];
          }
          Boolean holds;
          if (fName.startsWith("int_lin_") || w != null) {
            int s = 0;
            for (int i = 0; i < k; i++) {
              s += w[i] * value[i];
            }
            int rhs = fName.startsWith("int_lin_") ? c : 0;
            holds =
                switch (fOp) {
                  case "eq" -> s == rhs;
                  case "ne" -> s != rhs;
                  case "le" -> s <= rhs;
                  default -> s < rhs;
                };
          } else {
            int x = value[0];
            int y = value[1];
            int z = value[2];
            holds =
                switch (fName) {
                  case "int_plus" -> x + y == z;
                  case "int_times" -> x * y == z;
                  case "int_div" -> y != 0 && x / y == z;
                  case "int_mod" -> y != 0 && x % y == z;
                  case "int_min" -> Math.min(x, y) == z;
                  default -> Math.max(x, y) == z;
                };
          }
          StringJoiner sol = new StringJoiner(" ");
          for (int i = 0; i < k; i++) {
            if (aVar[i] == i) {
              sol.add(
                  "x"
                      + i
                      + " = "
                      + (fBools ? Boolean.toString(v[i] == 1) : Integer.toString(v[i]))
                      + ";");
            }
          }
          if (fKind.isEmpty()) {
            if (holds) {
              expected.add(sol.toString());
            }
          } else {
            for (boolean b : new boolean[] {false, true}) {
              if (fKind.equals("_reif") ? b == holds : !b || holds) {
                expected.add("b = " + b + "; " + sol);
              }
            }
          }
        });
    return new Builtin(fzn.toString(), expected);
  }

  private static void enumerateBuiltin(
      int i, int[] v, int[] lo, int[] hi, int[] aVar, Runnable check) {
    if (i == v.length) {
      check.run();
      return;
    }
    if (aVar[i] != i) {
      enumerateBuiltin(i + 1, v, lo, hi, aVar, check);
      return;
    }
    for (v[i] = lo[i]; v[i] <= hi[i]; v[i]++) {
      enumerateBuiltin(i + 1, v, lo, hi, aVar, check);
    }
  }

  @Test
  void twoImplicationsOfTheSameEqualityKeepTheirBooleansIndependent() throws IOException {
    // int_eq_imp(x,0,a) and int_eq_imp(x,0,b) were collected as one channel and a = b was posted,
    // as for reifications; with a false and the clause a \/ b the 2021 Challenge model
    // flowshop-workers failed at the root on all its instances
    String fzn =
        """
        var bool: a:: output_var;
        var bool: b:: output_var;
        var 0..2: x:: output_var;
        constraint int_eq_imp(x,0,a);
        constraint int_eq_imp(x,0,b);
        solve satisfy;
        """;

    assertEquals(
        List.of(
            "a = false; b = false; x = 0;",
            "a = false; b = false; x = 1;",
            "a = false; b = false; x = 2;",
            "a = false; b = true; x = 0;",
            "a = true; b = false; x = 0;",
            "a = true; b = true; x = 0;"),
        solveAllInOrder(fzn).stream().sorted().toList());
  }

  @Test
  void seqSearchOfIgnoredAnnotationsFallsBackToDefaultSearch() throws IOException {
    // A seq_search whose annotations were all ignored had no search, which ended in a
    // NullPointerException, both nested (MiniZinc regression test_bug53) and at the top level.
    String nested =
        """
        var 1..2: x:: output_var;
        solve :: seq_search([seq_search([simpleann,simpleann]),seq_search([simpleann])]) satisfy;
        """;
    String top =
        """
        var 1..2: x:: output_var;
        solve :: seq_search([simpleann]) satisfy;
        """;

    assertEquals(List.of("x = 1;", "x = 2;"), solveAllInOrder(nested));
    assertEquals(List.of("x = 1;", "x = 2;"), solveAllInOrder(top));
  }

  @Test
  void modelWithoutSearchAnnotationIsSolvedAsWithFreeSearch() throws IOException {
    // Without annotation the variables were labelled in input order with domain splitting, which
    // found no solution of queens n = 50 in 60 s; free search (-f) finds one in under a second.
    String model = queens(12, "");
    String free = searchStatistics(run(model, "-s", "-f")[0]);

    assertEquals(free, searchStatistics(run(model, "-s")[0]));
    assertNotEquals(free, searchStatistics(run(model, "-s", "--default-search", "input")[0]));
    // an annotation is still followed
    String annotated = queens(12, ":: int_search(q,input_order,indomain_min,complete)");
    assertEquals(
        searchStatistics(run(annotated, "-s", "--default-search", "input")[0]),
        searchStatistics(run(annotated, "-s")[0]));
  }

  /** FlatZinc of n queens on q, with the given search annotation. */
  private static String queens(int n, String annotation) {
    StringBuilder fzn = new StringBuilder();
    for (int i = 1; i <= n; i++) {
      fzn.append("var 1..%d: q%d;%n".formatted(n, i));
    }
    fzn.append("array [1..%d] of var int: q:: output_array([1..%d]) = [".formatted(n, n));
    for (int i = 1; i <= n; i++) {
      fzn.append(i > 1 ? "," : "").append('q').append(i);
    }
    fzn.append("];\n");
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        fzn.append("constraint int_ne(q%d,q%d);%n".formatted(i, j));
        fzn.append("constraint int_lin_ne([1,-1],[q%d,q%d],%d);%n".formatted(i, j, j - i));
        fzn.append("constraint int_lin_ne([1,-1],[q%d,q%d],%d);%n".formatted(i, j, i - j));
      }
    }
    fzn.append("solve %s satisfy;%n".formatted(annotation));
    return fzn.toString();
  }

  /**
   * The detectors that skip a model without the constraint kinds they rewrite leave the model and
   * the search as they are: a weighted clause model (the shape of the MaxSAT models, whose 2
   * million clauses each detector pass read for seconds) and a model with a cyclic distance, whose
   * detector still runs, give the same model and optimum with the gates on and off.
   */
  @Test
  void detectorGatesKeepTheModelAndTheSearch() throws IOException {
    StringBuilder clauses = new StringBuilder();
    for (int i = 1; i <= 12; i++) {
      clauses.append("var bool: x").append(i).append(";\n");
    }
    StringBuilder body = new StringBuilder();
    Random random = new Random(7);
    for (int c = 0; c < 30; c++) {
      int a = 1 + random.nextInt(12);
      int b = 1 + random.nextInt(12);
      int d = 1 + random.nextInt(12);
      body.append("constraint bool_clause([x").append(a).append(",x").append(b);
      body.append("],[x").append(d).append("]);\n");
    }
    StringBuilder terms = new StringBuilder();
    StringBuilder weights = new StringBuilder();
    for (int i = 1; i <= 12; i++) {
      clauses.append("var 0..1: b").append(i).append(":: is_defined_var;\n");
      body.append("constraint bool2int(x").append(i).append(",b").append(i);
      body.append("):: defines_var(b").append(i).append(");\n");
      terms.append(i > 1 ? "," : "").append("b").append(i);
      weights.append(i > 1 ? "," : "").append(1 + i % 4);
    }
    String clauseModel =
        clauses
            + "var 0..100: objective:: output_var:: is_defined_var;\n"
            + body
            + "constraint int_lin_eq(["
            + weights
            + ",-1],["
            + terms
            + ",objective],0):: defines_var(objective);\n"
            + "solve minimize objective;\n";
    String cyclic =
        """
        array [1..3] of var 0..9: x:: output_array([1..3]);
        var -9..9: e1;
        var -9..9: e2;
        var 0..9: a1;
        var 0..9: a2;
        var 0..9: c1;
        var 0..9: c2;
        var 0..9: m1;
        var 0..9: m2;
        var 0..18: objective:: output_var;
        constraint int_lin_eq([1,-1,-1],[x[1],x[2],e1],0);
        constraint int_lin_eq([1,-1,-1],[x[2],x[3],e2],0);
        constraint int_abs(e1,a1);
        constraint int_abs(e2,a2);
        constraint int_lin_eq([1,1],[a1,c1],10);
        constraint int_lin_eq([1,1],[a2,c2],10);
        constraint int_min(a1,c1,m1);
        constraint int_min(a2,c2,m2);
        constraint int_lin_eq([1,1,-1],[m1,m2,objective],0);
        constraint int_ne(x[1],x[3]);
        solve maximize objective;
        """;
    String gates = System.getProperty("org.jacop.fz.detectorGates");
    try {
      for (String model : List.of(clauseModel, cyclic)) {
        System.clearProperty("org.jacop.fz.detectorGates");
        String[] on = run(model, "-s", "-a");
        System.setProperty("org.jacop.fz.detectorGates", "false");
        String[] off = run(model, "-s", "-a");
        // the search of a second run in one JVM may differ (static random, clocks): the model and
        // the optimum are compared
        assertEquals(modelStatistics(off[0]), modelStatistics(on[0]), model);
        assertEquals(optimum(off[0]), optimum(on[0]), model);
      }
    } finally {
      restoreProperty("org.jacop.fz.detectorGates", gates);
    }
  }

  /** The last objective line of a run. */
  private static String optimum(String out) {
    int at = out.lastIndexOf("objective = ");
    assertTrue(at >= 0, out);
    return out.substring(at, out.indexOf(';', at));
  }

  /** The variables and propagators of the model of a run with -s. */
  private static String modelStatistics(String out) {
    return out.lines()
        .filter(
            l ->
                l.startsWith("%%%mzn-stat: variables=")
                    || l.startsWith("%%%mzn-stat: propagators="))
        .collect(Collectors.joining("\n"));
  }

  /** The search statistics of a run with -s, without the times and the memory. */
  private static String searchStatistics(String out) {
    return out.lines()
        .filter(
            l ->
                l.startsWith("%%%mzn-stat: ")
                    && !l.contains("Time=")
                    && !l.contains("time=")
                    && !l.contains("peakMem="))
        .collect(Collectors.joining("\n"));
  }

  @Test
  void defaultSearchReachesValuesOfUnboundedVariables() throws IOException {
    // MiniZinc test tuple_if_then_else: x and y are unbounded and only x = 3 has a support. The
    // default search tried x = min, x != min one value after another, nesting one choice per
    // value, which overflowed the stack.
    String fzn =
        """
        var bool: b:: output_var;
        var int: x:: output_var;
        var int: y:: output_var;
        var bool: e3;
        var bool: e4;
        var bool: c4;
        var bool: e5;
        var bool: c5;
        constraint jacop_if_then_else_bool([b,true],[c4,c5],true);
        constraint int_eq_reif(x,3,e3);
        constraint int_eq_reif(y,4,e4);
        constraint array_bool_and([e3,e4],c4);
        constraint int_eq_reif(y,5,e5);
        constraint array_bool_and([e3,e5],c5);
        solve satisfy;
        """;

    assertEquals(Set.of("b = true; x = 3; y = 4;", "b = false; x = 3; y = 5;"), solveAll(fzn));
  }

  @Test
  void listDomainsKeepExactlyTheListedValues() throws IOException {
    // Value lists spanning at most 64 values become small dense domains, wider ones stay
    // interval domains; both must hold exactly the listed values, also at the 64 value boundary.
    String fzn =
        """
        var {-3,0,1,2,60}: x:: output_var;
        var {5,68}: y:: output_var;
        var {7,71}: z:: output_var;
        array [1..2] of var {1,5,9}: a:: output_array([1..2]);
        solve satisfy;
        """;

    Set<String> expected = new TreeSet<>();
    for (int x : new int[] {-3, 0, 1, 2, 60}) {
      for (int y : new int[] {5, 68}) {
        for (int z : new int[] {7, 71}) {
          for (int a1 : new int[] {1, 5, 9}) {
            for (int a2 : new int[] {1, 5, 9}) {
              expected.add(
                  String.join(
                      " ",
                      new TreeSet<>(
                          Set.of(
                              "x = " + x + ";",
                              "y = " + y + ";",
                              "z = " + z + ";",
                              "a = array1d(1..2, [" + a1 + ", " + a2 + "]);"))));
            }
          }
        }
      }
    }
    assertEquals(expected, solveAll(fzn));
  }

  @Test
  void strictFloatLinearRejectsASumEqualToTheBound() throws IOException {
    // -0.5 * x < 1 accepted x = -2: the product was rounded outward to [prev(1), next(1)], which
    // the strict check min >= 1 never rejects.
    String fzn =
        """
        var -2..2: i:: output_var;
        var -2.0..2.0: x;
        constraint int2float(i,x);
        constraint float_lin_lt([-0.5],[x],1.0);
        solve satisfy;
        """;
    String reified =
        """
        var -2..2: i:: output_var;
        var bool: b:: output_var;
        var -2.0..2.0: x;
        constraint int2float(i,x);
        constraint float_lin_lt_reif([-0.5],[x],1.0,b);
        solve satisfy;
        """;

    assertEquals(Set.of("i = -1;", "i = 0;", "i = 1;", "i = 2;"), solveAll(fzn));
    assertEquals(
        Set.of(
            "b = false; i = -2;",
            "b = true; i = -1;",
            "b = true; i = 0;",
            "b = true; i = 1;",
            "b = true; i = 2;"),
        solveAll(reified));
  }

  @Test
  void boolClauseWithConstantLiterals() throws IOException {
    // MiniZinc conformance test fcts/builtins/bool/bool_clause.fzn: the clause with true on both
    // sides was taken for a reified one and its missing third argument was read, which ended in an
    // ArrayIndexOutOfBoundsException.
    String fzn =
        """
        var bool: x1 :: output_var;
        var bool: x2 :: output_var;
        constraint bool_clause([true], []);
        constraint bool_clause([], [false]);
        constraint bool_clause([true], [true]);
        constraint bool_clause([true], [false]);
        constraint bool_clause([false], [false]);
        constraint bool_clause([x1], [x2]);
        solve satisfy;
        """;

    assertEquals(
        Set.of("x1 = false; x2 = false;", "x1 = true; x2 = false;", "x1 = true; x2 = true;"),
        solveAll(fzn));
  }

  @Test
  void boolClauseReifiedAndImpliedConstantClauses() throws IOException {
    // An empty clause is false, so its reification and implication variables are false; they
    // were set to true. A clause that always holds leaves the implication variable free; it was
    // set to true. A bool_clause after a bool_clause_imp was treated as an implication too.
    String fzn =
        """
        var bool: r1 :: output_var;
        var bool: r2 :: output_var;
        var bool: r3 :: output_var;
        var bool: r4 :: output_var;
        var bool: x :: output_var;
        constraint bool_clause_reif([], [], r1);
        constraint bool_clause_imp([], [], r2);
        constraint bool_clause_imp([true], [], r3);
        constraint bool_clause_imp([x], [x], r4);
        constraint bool_clause([x], []);
        solve satisfy;
        """;

    assertEquals(
        Set.of(
            "r1 = false; r2 = false; r3 = false; r4 = false; x = true;",
            "r1 = false; r2 = false; r3 = false; r4 = true; x = true;",
            "r1 = false; r2 = false; r3 = true; r4 = false; x = true;",
            "r1 = false; r2 = false; r3 = true; r4 = true; x = true;"),
        solveAll(fzn));
  }

  @Test
  void invalidModelReportsErrorOnStderrOnly() throws IOException {
    // MiniZinc's *-bad tests expect no output and an error message; the message of the Java
    // exception, with its class name, was printed to stdout.
    String fzn =
        """
        array [1..3] of int: a = [1,2,3,4];
        var 1..3: x :: output_var;
        solve satisfy;
        """;

    String[] out = run(fzn);
    assertEquals("", out[0]);
    assertEquals(
        "%% Error: Different size declaration and initialization of int array;"
            + " compilation aborted.",
        out[1].strip());
    assertEquals(1, lastStatus, "a rejected model must not exit with status 0");
  }

  @Test
  void integerLiteralBeyond32BitsIsRejectedWithErrorStatus() throws IOException {
    // hakank's hardy_1729 and others: the bare NumberFormatException message was printed and
    // Fz2jacop exited with status 0, so scripts took the run for a success.
    String fzn =
        """
        var 1..10: x :: output_var;
        constraint int_le(x, 10000000000);
        solve satisfy;
        """;

    String[] out = run(fzn);
    assertEquals("", out[0]);
    assertTrue(out[1].contains("integer literal 10000000000 at line 2"), out[1]);
    assertTrue(out[1].contains("outside the 32-bit integer range"), out[1]);
    assertEquals(1, lastStatus);

    run("var 1..10: x :: output_var;\nconstraint int_le(x, 1000000);\nsolve satisfy;\n");
    assertEquals(0, lastStatus);
  }

  @Test
  void domainBeyondIntegerRangeIsNarrowedWithoutClaimingCompleteness() throws IOException {
    // MiniZinc writes computed bounds such as 0..4722438400 for a product (2022
    // arithmetic-target); they were rejected as 32-bit overflows, and 0..1687566400 was taken
    // silently beyond IntDomain.MAX_INT. The domain is narrowed to JaCoP's range, so a completed
    // search proves nothing about the values cut off, unless the model's linear rows bound them
    // (here x <= 3)
    String fzn =
        """
        var 0..4722438400: x :: output_var;
        constraint int_le(x, 3);
        solve maximize x;
        """;
    String[] out = run(fzn);
    assertEquals(0, lastStatus, out[1]);
    assertEquals("x = 3;\n----------\n==========\n", out[0]);
    assertTrue(out[1].contains("1 variable domain reaches beyond"), out[1]);
    assertTrue(out[1].contains("(first: x 0..4722438400)"), out[1]);
    // bounded through a function of a bounded variable: still optimal
    out =
        run(
            """
            var 0..4722438400: x :: output_var;
            var 0..3: y;
            constraint int_abs(y, x);
            solve maximize x;
            """);
    assertTrue(out[0].endsWith("x = 3;\n----------\n==========\n"), out[0]);
    // bounded only through a constraint the bounds of the rows do not read: no claim
    out =
        run(
            """
            var 0..4722438400: x :: output_var;
            var 0..3: y;
            constraint set_in(x, {0, 1, 4, 9});
            constraint int_le(y, x);
            solve maximize x;
            """);
    assertTrue(out[0].endsWith("x = 9;\n----------\n"), out[0]);

    // the row x <= -11 keeps x within the range, so the failure while the model is translated cuts
    // off no solution: unsatisfiable, as a search that completes without one
    out =
        run("var -10..1687566400: x :: output_var;\nconstraint int_le(x, -11);\nsolve satisfy;\n");
    assertTrue(out[0].endsWith("=====UNSATISFIABLE=====\n"), out[0]);
    // no claim of unsatisfiability: the solutions lie in the values cut off
    out =
        run(
            """
            var 0..1687566400: x :: output_var;
            var 0..9: y :: output_var;
            constraint int_lin_eq([1, -1], [x, y], 600000000);
            solve satisfy;
            """);
    assertTrue(out[0].endsWith("=====UNKNOWN=====\n"), out[0]);

    // the same model without the narrowing: a domain within the range is taken as declared
    out = run("var 0..536870909: x :: output_var;\nconstraint int_le(x, 3);\nsolve maximize x;\n");
    assertEquals("x = 3;\n----------\n==========\n", out[0]);
    assertEquals("", out[1]);
  }

  @Test
  void objectiveNarrowedOnItsWorseSideKeepsOptimality() throws IOException {
    // 2020 code-generator: "var 0..2014326920: objective" is minimised; the values cut off are
    // worse than any solution found, so the optimum is still proved
    String[] out =
        run(
            """
            var 0..2014326920: c :: output_var;
            var 1..5: y :: output_var;
            constraint int_lin_eq([1, -2], [c, y], 0);
            solve minimize c;
            """);
    assertEquals("c = 2;\ny = 1;\n----------\n==========\n", out[0]);
    // maximised, the values cut off are the better ones, but c = 2 * y <= 10 bounds them
    out =
        run(
            """
            var 0..2014326920: c :: output_var;
            var 1..5: y :: output_var;
            constraint int_lin_eq([1, -2], [c, y], 0);
            solve maximize c;
            """);
    assertEquals("c = 10;\ny = 5;\n----------\n==========\n", out[0]);
    // without a row or a function the bounds read: no claim
    out =
        run(
            """
            var 0..2014326920: c :: output_var;
            var 1..5: y :: output_var;
            constraint set_in(c, {1, 4, 9, 16, 25});
            constraint int_le(y, c);
            solve maximize c;
            """);
    assertTrue(out[0].endsWith("c = 25;\ny = 1;\n----------\n"), out[0]);
    // an array element of the objective's array narrowed too; a[2] <= 4 bounds it
    out =
        run(
            """
            array [1..2] of var 0..2014326920: a :: output_array([1..2]);
            constraint int_le(a[2], 4);
            solve minimize a[1];
            """);
    assertTrue(out[0].endsWith("----------\n==========\n"), out[0]);
  }

  @Test
  void costCapWithWeightsBeyondIntFixesTheHeavyVariables() throws IOException {
    // PB competition wcsp instances (spot5-28, satellite02cc, zenotravel04ac): the cost cap
    // sum w * x <= top - 1 weighs each hard violation top, more than the cap, and the weights add
    // up beyond an int; LinearBool rejected the cap and then the objective row ("problem detected")
    String cap =
        "constraint int_lin_le([1000000000, 1000000000, 1000000000, 3, 4], [a, b, c, d, e], 5);\n";
    String objective =
        "constraint int_lin_eq([1000000000, 1000000000, 1000000000, 3, 4, -1], [a, b, c, d, e, cost], 0);\n";
    String head =
        """
        var 0..1: a :: output_var;
        var 0..1: b :: output_var;
        var 0..1: c :: output_var;
        var 0..1: d :: output_var;
        var 0..1: e :: output_var;
        var 0..3000000007: cost :: output_var;
        constraint int_lin_le([-1, -1], [d, e], -1);
        """;
    String expected = "a = 0;\nb = 0;\nc = 0;\nd = 1;\ne = 0;\ncost = 3;\n----------\n==========\n";
    for (String rows : new String[] {cap + objective, objective + cap}) {
      String[] out = run(head + rows + "solve minimize cost;\n");
      assertEquals(0, lastStatus, out[1]);
      assertEquals(expected, tail(out[0]), out[1]);
    }
    // without the cap the heavy variables stay free, the objective row still posts
    String[] out = run(head + objective + "solve minimize cost;\n");
    assertEquals(0, lastStatus, out[1]);
    assertEquals(expected, tail(out[0]), out[1]);
  }

  @Test
  void objectiveBeyondTheRangeDividedByItsDivisor() throws IOException {
    // 2023 unit-commitment: obj 0..2147483646 is a sum of costs that are multiples of 5, and the
    // solutions of the fixed search all lie beyond 536870909; narrowed, L12 and L15 got no
    // solution in 1200 s. Here obj = 1000000 * x >= 600000000: narrowed, no solution at all
    String model =
        """
        var 0..2147483646: obj :: is_defined_var;
        var 0..2147483646: _objective :: output_var = obj;
        var 600..2000: x :: output_var;
        array [1..2] of int: c = [1000000, -1];
        constraint int_lin_eq(c, [x, obj], 0) :: defines_var(obj);
        constraint int_lin_le([1, 1], [x, obj], 2100000000);
        solve :: int_search([obj], input_order, indomain_max, complete) minimize obj;
        """;
    String[] out = run(model, "-a");
    assertEquals(0, lastStatus, out[1]);
    assertTrue(out[0].startsWith("_objective = 2000000000;\nx = 2000;\n----------\n"), out[0]);
    assertTrue(
        out[0].endsWith("_objective = 600000000;\nx = 600;\n----------\n==========\n"), out[0]);
    assertFalse(out[1].contains("narrowed"), out[1]);
    // the threads of a portfolio share the model tree, whose rows are rewritten once
    out = run(model, "-p", "2");
    assertTrue(
        out[0].endsWith("_objective = 600000000;\nx = 600;\n----------\n==========\n"), out[0]);
    // maximised, with the objective's coefficient -2: c * obj is a multiple of 2000000, so obj of
    // 1000000
    out =
        run(
            """
            var -2147483646..0: obj :: output_var;
            var 300..1000: x :: output_var;
            constraint int_lin_eq([-2000000, -2], [x, obj], 0);
            solve maximize obj;
            """);
    assertEquals("obj = -300000000;\nx = 300;\n----------\n==========\n", tail(out[0]));
    // the objective in a constraint other than a linear row keeps its narrowed domain
    out =
        run(
            """
            var 0..2147483646: obj :: output_var;
            var 600..2000: x :: output_var;
            var 0..2147483646: y;
            constraint int_lin_eq([1000000, -1], [x, obj], 0);
            constraint int_abs(obj, y);
            solve minimize obj;
            """);
    assertTrue(out[0].contains("=====UNKNOWN====="), out[0]);
    // without a divisor that brings the domain into the range
    out =
        run(
            """
            var 0..2147483646: obj :: output_var;
            var 0..2000: x :: output_var;
            constraint int_lin_eq([3, -1], [x, obj], 1);
            solve minimize obj;
            """);
    assertTrue(out[0].endsWith("obj = 2;\nx = 1;\n----------\n==========\n"), out[0]);
    assertTrue(out[1].contains("narrowed"), out[1]);
  }

  @Test
  void narrowingShownHarmlessByTheModelsRows() throws IOException {
    // 2021 connect 0086_02: 325 domains 0..1000000000, bounded through the linear rows with the
    // objective below the best solution, unused, or only bounded from below as s >= -y / 1000. The
    // search completed in 15 s at the optimum and could not claim it
    String[] out =
        run(
            """
            var 0..1000000000: f :: output_var;
            var 0..1000000000: unused;
            var 0..1000000000: s;
            var 0..20: y :: output_var;
            var 0..1000000000: cost :: output_var;
            constraint int_le(3, y);
            constraint int_lin_le([-1, -1000], [y, s], 0);
            constraint int_lin_le([1, -1], [y, f], 0);
            constraint int_lin_eq([1, -2, -1], [cost, f, y], 0);
            solve minimize cost;
            """);
    assertEquals("f = 3;\ny = 3;\ncost = 9;\n----------\n==========\n", tail(out[0]));
    // y = 0 needs s >= 600000000, beyond the narrowed domain: no claim of the optimum 0 cut off
    out =
        run(
            """
            var 0..2000000000: s :: output_var;
            var 0..1: y :: output_var;
            constraint int_lin_le([-1, -600000000], [s, y], -600000000);
            solve minimize y;
            """);
    assertTrue(out[0].endsWith("y = 1;\n----------\n"), out[0]);
    // four pigeons in three holes, which the search proves, and the narrowed variable unused
    out =
        run(
            """
            var 0..2000000000: s :: output_var;
            array [1..4] of var 1..3: p :: output_array([1..4]);
            constraint int_ne(p[1], p[2]);
            constraint int_ne(p[1], p[3]);
            constraint int_ne(p[1], p[4]);
            constraint int_ne(p[2], p[3]);
            constraint int_ne(p[2], p[4]);
            constraint int_ne(p[3], p[4]);
            solve satisfy;
            """);
    assertTrue(out[0].endsWith("=====UNSATISFIABLE=====\n"), out[0]);
  }

  @Test
  void narrowedProductComparedInsideTheRangeIsSaturated() throws IOException {
    // 2022 arithmetic-target: tree_vals[i] = tree_vals[l] * tree_vals[r] only for a Mul node, a
    // product declared 0..4722438400 and used only in int_eq_imp. Narrowed, int_times removed the
    // pairs whose product does not fit, also at nodes that are no products, and the completed
    // search claimed nothing. Saturated at the end of the range it keeps them: here the optimum
    // x = y = 30000 has x * y = 900000000
    String product =
        """
        var 1..30000: x :: output_var;
        var 1..30000: y :: output_var;
        var 0..60000: s :: output_var;
        var 0..900000000: p;
        var 0..10: v;
        var bool: b;
        constraint int_times(x, y, p);
        constraint int_eq_imp(v, p, b);
        constraint int_lin_eq([1, 1, -1], [x, y, s], 0);
        """;
    String[] out = run(product + "solve maximize s;\n");
    assertEquals("x = 30000;\ny = 30000;\ns = 60000;\n----------\n==========\n", tail(out[0]));
    // the comparison holds: b forces the product into 0..10
    out = run(product + "constraint bool_eq(b, true);\nsolve maximize s;\n");
    assertTrue(tail(out[0]).endsWith("s = 11;\n----------\n==========\n"), out[0]);
    // compared with a variable that reaches the end of the range: narrowed as before, no claim
    out = run(product.replace("var 0..10: v;", "var 0..536870909: v;") + "solve maximize s;\n");
    assertFalse(out[0].endsWith("==========\n"), out[0]);
    // printed: narrowed as before, no claim
    out =
        run(
            product.replace("var 0..900000000: p;", "var 0..900000000: p :: output_var;")
                + "solve maximize s;\n");
    assertFalse(out[0].endsWith("==========\n"), out[0]);
  }

  // the last solution and the status lines
  private static String tail(String out) {
    int end = out.lastIndexOf("----------");
    int start = out.lastIndexOf("----------", end - 1);
    return out.substring(start < 0 ? 0 : start + "----------\n".length());
  }

  @Test
  void domainWhollyOutsideIntegerRangeIsRejected() throws IOException {
    String[] out = run("var 600000000..700000000: x :: output_var;\nsolve satisfy;\n");
    assertEquals("", out[0]);
    assertTrue(out[1].contains("domain 600000000..700000000 at line 1"), out[1]);
    assertTrue(out[1].contains("lies outside the integer range"), out[1]);
    assertEquals(1, lastStatus);
  }

  /**
   * A linear row over fixed variables is decided when it is posted; its sum was taken in int, so
   * 2147483647 * 1 - 2147483647 * 3 wrapped to 2 and the row failed.
   */
  @Test
  void linearRowOverFixedVariablesIsSummedWithoutOverflow() throws IOException {
    String row = "[2147483647, -2147483647], [x, y], -2147483647";
    String fixed = "var 1..1: x :: output_var;\nvar 3..3: y :: output_var;\n";
    String[] out = run(fixed + "constraint int_lin_le(" + row + ");\nsolve satisfy;\n");
    assertEquals("x = 1;\ny = 3;\n----------\n", out[0]);
    out = run(fixed + "constraint int_lin_eq(" + row + ");\nsolve satisfy;\n");
    assertTrue(out[0].endsWith("=====UNSATISFIABLE=====\n"), out[0]);
    for (String[] reified :
        new String[][] {{"eq", "false"}, {"ne", "true"}, {"lt", "true"}, {"le", "true"}}) {
      out =
          run(
              fixed
                  + "var bool: b :: output_var;\nconstraint int_lin_"
                  + reified[0]
                  + "_reif("
                  + row
                  + ", b);\nsolve satisfy;\n");
      assertEquals("x = 1;\ny = 3;\nb = " + reified[1] + ";\n----------\n", out[0], reified[0]);
    }
  }

  /**
   * A variable named twice in a linear row, as merged aliases leave it, has its coefficients added;
   * a sum beyond int wrapped around: 2^31 * i <= 2^30 accepted i = 1.
   */
  @Test
  void repeatedVariableWithCoefficientsSummingBeyondIntKeepsTheRow() throws IOException {
    String[] out =
        run(
            """
            var 0..1: i :: output_var;
            constraint int_lin_le([1073741824, 1073741824], [i, i], 1073741824);
            solve satisfy;
            """,
            "-a");
    assertEquals("i = 0;\n----------\n==========\n", out[0]);
    // the same row reached through equal subexpressions: x = y makes b1 and b2 one variable
    assertEquals(
        12,
        solveAll(
                """
                var 0..3: x :: output_var;
                var 0..3: y :: output_var;
                var bool: b1;
                var bool: b2;
                var 0..1: i1;
                var 0..1: i2;
                constraint int_eq_reif(x, y, b1);
                constraint int_eq_reif(y, x, b2);
                constraint bool2int(b1, i1);
                constraint bool2int(b2, i2);
                constraint int_lin_le([2147483647, 2147483647], [i1, i2], 2147483647);
                solve satisfy;
                """)
            .size());
  }

  /**
   * A variable declared without bounds (var int) is created over JaCoP's integer range, so a value
   * beyond the range, which MiniZinc's 64-bit integers allow, is cut off as for a narrowed domain:
   * no unsatisfiability or optimality is claimed unless the rows of the model keep the variable
   * within the range.
   */
  @Test
  void unboundedVariableBeyondTheRangeClaimsNothing() throws IOException {
    // m = 1000000000 * x is a solution of the model; JaCoP's range cuts it off
    String[] out =
        run(
            """
            var int: m :: output_var;
            var 1..2: x :: output_var;
            constraint int_lin_eq([1, -1000000000], [m, x], 0);
            solve satisfy;
            """);
    assertTrue(out[0].endsWith("=====UNKNOWN=====\n"), out[0]);
    out =
        run(
            """
            var int: m;
            var 0..2000: x :: output_var;
            constraint int_lin_eq([1, -1000000], [m, x], 0);
            constraint int_le(600, x);
            solve maximize x;
            """);
    assertTrue(out[0].contains("=====UNKNOWN====="), out[0]);
    // an array declared without bounds
    out =
        run(
            """
            array [1..2] of var int: a;
            var 1..2: x :: output_var;
            constraint int_lin_eq([1, -1000000000], [a[1], x], 0);
            solve satisfy;
            """);
    assertTrue(out[0].endsWith("=====UNKNOWN=====\n"), out[0]);

    // kept within the range by the rows and the functions of the model: the claims stand
    out =
        run(
            """
            var int: m :: output_var;
            var 0..5: x :: output_var;
            constraint int_lin_eq([1, -1], [m, x], 10);
            constraint int_le(m, 3);
            solve satisfy;
            """);
    assertEquals("=====UNSATISFIABLE=====\n", out[0]);
    out =
        run(
            """
            var int: m :: output_var;
            var 0..2: x :: output_var;
            constraint int_lin_eq([1, -1], [m, x], 10);
            solve satisfy;
            """,
            "-a");
    assertTrue(out[0].endsWith("----------\n==========\n"), out[0]);
    out =
        run(
            """
            array [1..3] of int: c = [4, 9, 2];
            var int: m :: output_var;
            var int: e;
            var int: p;
            var 1..3: i;
            var 0..5: x;
            constraint array_int_element(i, c, e);
            constraint int_times(x, x, p);
            constraint jacop_maximum(m, [e, p]);
            solve maximize m;
            """);
    assertTrue(out[0].endsWith("m = 25;\n----------\n==========\n"), out[0]);
    // a table bounds each variable by its column: -a ends with ==========
    out =
        run(
            """
            var 1..3: k :: output_var;
            var int: c :: output_var;
            constraint jacop_table_int([k, c], [1, 12000, 2, 8000, 3, 10000]);
            solve satisfy;
            """,
            "-a");
    assertEquals(3, out[0].split("----------", -1).length - 1, out[0]);
    assertTrue(out[0].endsWith("----------\n==========\n"), out[0]);
  }

  /**
   * An unbounded variable that an if-then-else makes equal to one of several values (MZNC 2025
   * work-task-variation: jacop_if_then_else_bool over int_eq_reif) lies in their hull, so the
   * optimality claim stands.
   */
  @Test
  void unboundedVariableChosenByAnIfThenElseIsBoundedByItsValues() throws IOException {
    String model =
        """
        var int: m;
        var int: cost :: output_var;
        var 0..7: y;
        var bool: c;
        var bool: b1;
        var bool: b2;
        constraint int_eq_reif(m, 0, b1);
        constraint int_eq_reif(m, y, b2);
        constraint jacop_if_then_else_bool([c, %s], [b1, b2], true);
        constraint int_lin_eq([1, -1], [cost, m], 0);
        solve maximize cost;
        """;
    String[] out = run(model.formatted("true"));
    assertTrue(out[0].endsWith("cost = 7;\n----------\n==========\n"), out[0]);
    // no condition is fixed true: when none holds, m is free, and nothing is claimed
    out = run(model.formatted("c"));
    assertTrue(out[0].contains("----------\n") && !out[0].contains("=========="), out[0]);
  }

  @Test
  void timeOutOfTheCompletionSearchIsNotReportedUnsatisfiable() throws IOException {
    // hakank's farmer_and_cows: the annotated search labels x, and the search that completes the
    // assignment of the other variables timed out below its only node. The annotated search had no
    // node left to see the time-out, so =====UNSATISFIABLE===== was printed.
    StringBuilder fzn = new StringBuilder();
    StringBuilder ys = new StringBuilder();
    StringBuilder weights = new StringBuilder();
    for (int i = 0; i < 24; i++) {
      fzn.append("var 0..1: y").append(i).append(";\n");
      ys.append("y").append(i).append(',');
      weights.append("2,");
    }
    fzn.append("var 0..0: x :: output_var;\n")
        .append("constraint int_lin_eq([")
        .append(weights)
        .append("2],[")
        .append(ys)
        .append("x],25);\n")
        .append("solve :: int_search([x],input_order,indomain_min,complete) satisfy;\n");

    // the GCD of the equality's coefficients (2) does not divide 25, which the linear system
    // detector and the parity of the equation (XorSystemDetector) prove at the root: switch both
    // off to keep the search that times out
    String out;
    System.setProperty("org.jacop.fz.lattice", "false");
    System.setProperty("org.jacop.fz.xorSystem", "false");
    try {
      out = run(fzn.toString(), "-t", "300")[0];
    } finally {
      System.clearProperty("org.jacop.fz.lattice");
      System.clearProperty("org.jacop.fz.xorSystem");
    }
    assertTrue(!out.contains("=====UNSATISFIABLE====="), out);
    assertTrue(out.contains("=====UNKNOWN====="), out);
    assertTrue(run(fzn.toString(), "-t", "300")[0].contains("=====UNSATISFIABLE====="));
  }

  @Test
  void timeOutCountsFromTheStartOfTheRun() throws InterruptedException {
    // find_missing_number_1000_380 spent minutes building the model; the time-out counted from the
    // start of the search only, so -t did not stop it.
    Options opt = new Options(new String[] {"-t", "50", "model.fzn"});
    assertTrue(!opt.timeOutPassed());
    Thread.sleep(100);
    assertTrue(opt.timeOutPassed());
    assertEquals(1, opt.getRemainingTimeOut());
    assertEquals(0, new Options(new String[] {"-s", "model.fzn"}).getRemainingTimeOut());
  }

  @Test
  void lcgSearchStopsAtTheTimeOutOfTheRun() throws IOException, ParseException {
    // LCG's deadline was the whole -t counted from the start of LCG search, so a run whose model
    // took long to read and set up overran -t by that long (nside, rcpsp-wet-diverse, the
    // ma-path-finding instances, by 1 to 3 s at 60 s); with -p every LCG thread did, and the
    // portfolio answered at -t + 2 s. Random 3-SAT just above the threshold (ratio 4.6,
    // unsatisfiable
    // with high probability) keeps LCG busy for more than 60 s. At ratio 4.3 the formula is
    // satisfiable: found after 25 s on one machine, but in under 2 s on the CI runners (and 400
    // variables were solved in 2 s once activity bumped every analysed variable).
    Random r = new Random(1);
    int n = 600;
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var bool: x").append(i).append(";\n");
    }
    for (int c = 0; c < 2760; c++) {
      StringJoiner pos = new StringJoiner(",");
      StringJoiner neg = new StringJoiner(",");
      Set<Integer> vars = new TreeSet<>();
      while (vars.size() < 3) {
        vars.add(r.nextInt(n));
      }
      for (int v : vars) {
        (r.nextBoolean() ? pos : neg).add("x" + v);
      }
      model.append("constraint bool_clause([%s],[%s]);\n".formatted(pos, neg));
    }
    model.append("solve satisfy;\n");
    Path fzn = tmp.resolve("sat3.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    // reading the model took 6 s of the 8 s
    Options opt = new Options(new String[] {"--lcg", "-f", "-t", "8000", fzn.toString()});
    opt.startedEarlier(6000);
    long start = System.nanoTime();
    String out = runInThisJvm(opt, fzn);
    long millis = (System.nanoTime() - start) / 1_000_000;
    assertTrue(out.contains("=====UNKNOWN====="), out);
    assertTrue(millis < 5000, "the run took " + millis + " ms with 2 s left");
  }

  @Test
  void portfolioAnswersByTheTimeOutOfTheRun() {
    Options opt = new Options(new String[] {"-p", "4", "-t", "8000", "model.fzn"});
    opt.startedEarlier(6000);
    long now = System.currentTimeMillis();
    long at = Portfolio.timeOutAt(opt, now);
    assertTrue(at > now && at <= now + 2000, "time-out in " + (at - now) + " ms");
    assertEquals(0, Portfolio.timeOutAt(new Options(new String[] {"-p", "4", "model.fzn"}), now));
  }

  @Test
  void freeSearchDoesNotTakeOverFromLcgAtTheEndOfTheTimeOut() throws IOException, ParseException {
    // free search without learning took over from slow LCG free search even after the time-out:
    // the check was that some time was left, which always held. nside MEDIUM_1000_100 gave way
    // 0.5 s before -t 20 s and ended 2.9 s after it, setting up free search on 169,000 variables
    StringBuilder model = new StringBuilder();
    model.append("array[1..10] of var 1..10: x :: output_array([1..10]);\n");
    model.append("var 0..1000: o :: output_var;\n");
    for (int i = 1; i <= 10; i++) {
      for (int j = i + 1; j <= 10; j++) {
        model.append("constraint int_ne(x[%d],x[%d]);\n".formatted(i, j));
      }
    }
    model.append(
        "constraint int_lin_eq([1,2,3,4,5,6,7,8,9,10,-1],[x[1],x[2],x[3],x[4],x[5],x[6],x[7],"
            + "x[8],x[9],x[10],o],0);\nsolve minimize o;\n");
    Path fzn = tmp.resolve("late.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    String[] args = {
      "--lcg",
      "-f",
      "-debug",
      "--free-config",
      "lcg-slow-at=0,fixed-first=0",
      "-t",
      "20000",
      fzn.toString()
    };
    // lcg-slow-at=0 gives way at once, after LCG's root propagation
    assertTrue(runInThisJvm(new Options(args), fzn).contains("free search without learning"));
    // with 5 % of the time-out left it is too late
    Options late = new Options(args);
    late.startedEarlier(19_000);
    String out = runInThisJvm(late, fzn);
    assertFalse(out.contains("free search without learning"), out);
  }

  @Test
  void theParseTreeIsReleasedBeforeTheSearch() throws IOException, ParseException {
    // the parser keeps the root of the parse tree on its stack while the search runs, so the
    // variable and constraint items stayed live: 29 % of the heap of nside EASY_200_50
    Path fzn = tmp.resolve("release.fzn");
    Files.writeString(
        fzn,
        "var 0..9: x :: output_var;\nvar 0..9: y;\nconstraint int_lt(x, y);\nsolve minimize y;\n",
        StandardCharsets.UTF_8);
    Options opt = new Options(new String[] {"-t", "3000", fzn.toString()});
    PrintStream originalOut = System.out;
    try (PrintStream capture =
            new PrintStream(new ByteArrayOutputStream(), true, StandardCharsets.UTF_8);
        java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
      System.setOut(capture);
      Parser parser = new Parser(input);
      parser.setOptions(opt);
      parser.model();
      SimpleNode root = (SimpleNode) parser.jjtree.rootNode();
      int kept = 0;
      for (int i = 0; i < root.jjtGetNumChildren(); i++) {
        SimpleNode item = (SimpleNode) root.jjtGetChild(i);
        if (item != null) {
          assertEquals(ParserTreeConstants.JJTMODELEND, item.getId());
          kept++;
        } else {
          assertNull(item);
        }
      }
      assertEquals(1, kept, "only the solve item is kept");
      assertNotNull(parser.getStore());
    } finally {
      System.setOut(originalOut);
    }
  }

  @Test
  void aDeclarationKeepsItsPartsOnlyWhenItIsAnAlias() throws ParseException {
    // a declaration is read once, when its variable is made; only var int: y = x is read again,
    // by symmetry breaking. The others held their annotations and array literals while the model
    // was posted: a sixth of the heap of rcpsp-wet-diverse j90_48_4
    Parser parser =
        new Parser(
            new java.io.StringReader(
                """
                var 0..9: x :: output_var;
                var 0..9: y = x;
                array [1..2] of var int: a :: output_array([1..2]) = [x, y];
                """));
    Options opt = new Options(new String[] {"model.fzn"});
    parser.setOptions(opt);
    parser.cc.setOptions(opt);
    parser.cg.setOptions(opt);
    parser.var_decl_items();
    SimpleNode items = (SimpleNode) parser.jjtree.popNode();
    assertEquals(3, items.jjtGetNumChildren());
    assertEquals(0, items.jjtGetChild(0).jjtGetNumChildren(), "x");
    assertTrue(items.jjtGetChild(1).jjtGetNumChildren() >= 2, "y = x");
    assertEquals(0, items.jjtGetChild(2).jjtGetNumChildren(), "a");
    assertNotNull(parser.dict.getVariableArray("a"));
  }

  @Test
  void aReleasedItemKeptElsewhereDoesNotReachTheOtherItems() {
    // the linear overlap rewrites kept constraint nodes by identity during the search; through
    // their parent they reached every constraint item: 21 % of the heap of ma-path-finding
    // ins_g24_p20_a10 and nside HARD_2000_500
    SimpleNode root = new SimpleNode(ParserTreeConstants.JJTMODEL);
    SimpleNode items = new SimpleNode(ParserTreeConstants.JJTCONSTRAINTITEMS);
    SimpleNode end = new SimpleNode(ParserTreeConstants.JJTMODELEND);
    SimpleNode solve = new SimpleNode(ParserTreeConstants.JJTSOLVEITEM);
    SimpleNode kept = new SimpleNode(ParserTreeConstants.JJTCONSTRAINT);
    SimpleNode other = new SimpleNode(ParserTreeConstants.JJTCONSTRAINT);
    link(root, items, 0);
    link(root, end, 1);
    link(end, solve, 0);
    link(items, kept, 0);
    link(items, other, 1);

    Solve.releaseAllBut(root, solve);

    assertNull(root.jjtGetChild(0));
    assertSame(end, root.jjtGetChild(1));
    assertSame(solve, end.jjtGetChild(0));
    // the list no longer holds the items, and a kept item does not reach its list
    assertThrows(UnsupportedOperationException.class, kept::jjtGetParent);
    for (int i = 0; i < items.jjtGetNumChildren(); i++) {
      assertNull(items.jjtGetChild(i));
    }
  }

  private static void link(SimpleNode parent, SimpleNode child, int i) {
    parent.jjtAddChild(child, i);
    child.jjtSetParent(parent);
  }

  @Test
  void aNameReadTwiceIsOneString() {
    // one String per occurrence of a name made a third of the parse tree of ma-path-finding
    // ins_g32_p20_a10 (950 MB of strings for 12 million name uses), which died at 4 GB while
    // posting
    Parser parser = new Parser(new java.io.StringReader(""));
    Token first = new Token();
    first.image = new String("X_INTRODUCED_7_".toCharArray());
    Token second = new Token();
    second.image = new String("X_INTRODUCED_7_".toCharArray());
    assertSame(parser.name(first), parser.name(second));
  }

  @Test
  void aLookaheadDoesNotKeepTheLaterTokens() throws ReflectiveOperationException, ParseException {
    // a syntactic lookahead (here the annotation of x0) left jj_scanpos on its first token, which
    // through Token.next kept every later token alive: all 7 million tokens of slow_convergence
    // 1000 (340 MB) stayed reachable through the parse and the translation
    StringBuilder model = new StringBuilder("var 0..9: x0 :: output_var;\n");
    for (int i = 1; i < 2000; i++) {
      model.append("var 0..9: x").append(i).append(";\n");
    }
    for (int i = 1; i < 2000; i++) {
      model.append("constraint int_le(x").append(i - 1).append(", x").append(i).append(");\n");
    }
    model.append("solve satisfy;\n");
    Parser parser = new Parser(new java.io.StringReader(model.toString()));
    parser.setOptions(new Options(new String[] {"model.fzn"}));
    parser.parseModel();
    int reachable = 0;
    for (String field : new String[] {"jj_scanpos", "jj_lastpos"}) {
      Field f = Parser.class.getDeclaredField(field);
      f.setAccessible(true);
      for (Token t = (Token) f.get(parser); t != null; t = t.next) {
        reachable++;
      }
    }
    assertTrue(reachable < 100, reachable + " tokens reachable from the lookahead");
  }

  @Test
  void readingTheModelStopsAtTheTimeOut() throws IOException, ParseException {
    // the time-out was checked only while the constraints were posted, after the whole file was
    // read: rcpsp-wet-diverse j90_48_4 (470 MB) read for a minute and ended 18 s after -t 60 s
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 3000; i++) {
      model.append("var 0..9: x").append(i).append(";\n");
    }
    model.append("constraint int_le(x0, x1);\nsolve satisfy;\n");
    Path fzn = tmp.resolve("long.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    Options opt = new Options(new String[] {"-t", "1000", fzn.toString()});
    opt.startedEarlier(2000);
    try (java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
      Parser parser = new Parser(input);
      parser.setOptions(opt);
      assertThrows(ModelTimeOut.class, parser::model);
      assertTrue(parser.getStore().size() < 10, parser.getStore().size() + " variables read");
    }
  }

  @Test
  void modelDetectorsStopAtTheTimeOut() throws IOException, ParseException {
    // the detectors scan every constraint of the model before any is posted, without looking at
    // the clock: on rcpsp-wet-diverse j90_48_4 the scans alone took 10 s past the time-out
    Path fzn = tmp.resolve("detect.fzn");
    Files.writeString(
        fzn,
        "var 0..9: x;\nvar 0..9: y;\nconstraint int_le(x, y);\nsolve satisfy;\n",
        StandardCharsets.UTF_8);
    Options opt = new Options(new String[] {"-t", "60000", fzn.toString()});
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8);
        java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
      System.setOut(capture);
      Parser parser = new Parser(input);
      parser.setOptions(opt);
      parser.cc.setOptions(opt);
      // the items only: model() releases them before the search
      parser.pred_decl_items();
      parser.var_decl_items();
      parser.constraint_items();
      SimpleNode tree = new SimpleNode(ParserTreeConstants.JJTMODEL);
      Node constraints = parser.jjtree.popNode();
      tree.jjtAddChild(parser.jjtree.popNode(), 0);
      tree.jjtAddChild(constraints, 1);
      opt.startedEarlier(120_000);
      Support support = parser.cc.support;
      assertThrows(ModelTimeOut.class, () -> new PartialCopyDetector(support).detect(tree));
      assertThrows(ModelTimeOut.class, () -> new AlldifferentDetector(support).detect(tree));
    } finally {
      System.setOut(originalOut);
    }
  }

  // the number of solutions of a model with -a and no symmetry breaking
  private int allSolutions(String model) throws IOException, ParseException {
    Path fzn = tmp.resolve("declared.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    // as Fz2jacop does at the start of a run: a float_search of an earlier test leaves its
    // precision
    FloatDomain.setPrecision(FloatDomain.DEFAULT_PRECISION);
    String out;
    try {
      out =
          runInThisJvm(new Options(new String[] {"-a", "--symmetry", "off", fzn.toString()}), fzn);
    } catch (FailException _) {
      // failed while the model was read, which Fz2jacop prints as unsatisfiable
      return 0;
    }
    return out.split("----------", -1).length - 1;
  }

  // var i = w posts i = w on the two variables before the constraint items are read; bool2int then
  // made i an alias of b, which left w free (FlatZinc mutation harness, declared-equality mutants)
  @Test
  void aVariableOfADeclaredEqualityIsNoAliasOfABoolean() throws IOException, ParseException {
    assertEquals(
        2,
        allSolutions(
            """
            var bool: b :: output_var;
            var 0..1: w :: output_var;
            var 0..1: i = w;
            constraint bool2int(b, i);
            solve satisfy;
            """));
    assertEquals(
        2,
        allSolutions(
            """
            var bool: b :: output_var;
            var 0..1: i;
            var 0..1: w :: output_var = i;
            constraint bool2int(b, i);
            solve satisfy;
            """));
  }

  // common subexpressions made s of var s = w an alias of g for int_eq(g, s), which left w free
  @Test
  void aVariableOfADeclaredEqualityIsNoCommonSubexpressionAlias()
      throws IOException, ParseException {
    assertEquals(
        2,
        allSolutions(
            """
            var 0..3: w :: output_var;
            var 0..3: s = w;
            var 0..3: g :: output_var;
            constraint int_eq(g, s);
            constraint int_le(2, s);
            solve satisfy;
            """));
  }

  // affine folding replaced z of var z = w by 2x + 1 in the rows, which left w free
  @Test
  void aVariableOfADeclaredEqualityIsNotFolded() throws IOException, ParseException {
    assertEquals(
        10,
        allSolutions(
            """
            var 0..3: x :: output_var;
            var 0..3: y :: output_var;
            var 0..20: w :: output_var;
            var 0..20: z = w;
            constraint int_lin_eq([1,-2],[z,x],1);
            constraint int_lin_le([1,1],[z,y],6);
            solve satisfy;
            """));
  }

  // ChanceSum rejects a capacity that is also one of its loads; the front end stopped on
  // chance_sum(x, ..., c) with c among x (FlatZinc mutation harness, substituted variables)
  @Test
  void aChanceSumCapacityAmongItsLoadsIsCopied() throws IOException, ParseException {
    String chance =
        "constraint jacop_chance_sum([x1,x2,%s],[1,3,2,2,0,5],[1,3,2,2,3,1],2,4,%s,3);\n";
    String vars =
        """
        var 0..2: x1 :: output_var;
        var 0..2: x2 :: output_var;
        var 0..2: x3 :: output_var;
        var 0..2: c :: output_var;
        constraint int_eq(c, x3);
        """;
    int shared = allSolutions(vars + chance.formatted("c", "c") + "solve satisfy;\n");
    int apart = allSolutions(vars + chance.formatted("x3", "c") + "solve satisfy;\n");
    assertTrue(apart > 0);
    assertEquals(apart, shared);
  }

  // ScenarioChance rejects an indicator that is also in x; bool2int(b, y) makes b and y one
  // variable, so an indicator b whose 0/1 value y is in x stopped the run
  @Test
  void aScenarioChanceIndicatorAmongItsVariablesIsCopied() throws IOException, ParseException {
    String common =
        """
        var 0..1: y :: output_var;
        var -1..2: z :: output_var;
        var bool: b :: output_var;
        var bool: d :: output_var;
        """;
    String chance = "constraint jacop_scenario_chance([y,z],[1,1,1,-1],[1,0],[3,7],10,3,[b,d]);\n";
    int shared =
        allSolutions(common + "constraint bool2int(b, y);\n" + chance + "solve satisfy;\n");
    int apart =
        allSolutions(
            common
                + """
                var 0..1: w;
                constraint bool2int(b, w);
                constraint int_le(w, y);
                constraint int_le(y, w);
                """
                + chance
                + "solve satisfy;\n");
    assertTrue(apart > 0);
    assertEquals(apart, shared);
  }

  // SubcircuitCost rejects a cost that is also a successor; jacop_subcircuit_cost(x, d, x2) stopped
  @Test
  void aSubcircuitCostThatIsASuccessorIsCopied() throws IOException, ParseException {
    String vars =
        """
        var 1..3: x1 :: output_var;
        var 1..3: x2 :: output_var;
        var 1..3: x3 :: output_var;
        var 1..3: c :: output_var;
        constraint int_eq(c, x2);
        """;
    String sub = "constraint jacop_subcircuit_cost([x1,x2,x3],[0,1,2,0,0,1,2,1,0],%s);\n";
    int shared = allSolutions(vars + sub.formatted("x2") + "solve satisfy;\n");
    int apart = allSolutions(vars + sub.formatted("c") + "solve satisfy;\n");
    assertTrue(apart > 0);
    assertEquals(apart, shared);
  }

  // bool2int(b, i) made i an alias of b without the declared domain of i, so b took 0 and 1 for
  // an i declared 1..20 or 2..20 (FlatZinc mutation harness, substituted variables)
  @Test
  void aBooleanAliasKeepsTheDomainOfItsInteger() throws IOException, ParseException {
    String model =
        """
        var %s: i;
        var bool: b :: output_var;
        constraint bool2int(b, i);
        solve satisfy;
        """;
    assertEquals(2, allSolutions(model.formatted("0..20")));
    assertEquals(1, allSolutions(model.formatted("1..20")));
    assertEquals(0, allSolutions(model.formatted("2..20")));
  }

  // the output of a run of the model with the given options, in this JVM (no watchdog)
  private static String runInThisJvm(Options opt, Path fzn) throws IOException, ParseException {
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8);
        java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
      System.setOut(capture);
      Parser parser = new Parser(input);
      parser.setOptions(opt);
      parser.model();
    } finally {
      System.setOut(originalOut);
    }
    return out.toString(StandardCharsets.UTF_8);
  }

  @Test
  void proofTurnsOffSymmetryBreakingAndComponents() {
    // lex-leader constraints are not in the model a proof is checked against, and a component
    // solved before search fixes values the proof does not derive: wide-set proofs used both
    Options opt = new Options(new String[] {"--proof", "p", "--symmetry", "on", "model.fzn"});
    assertTrue(!opt.symmetry());
    assertTrue(!opt.components());
    Options plain = new Options(new String[] {"--symmetry", "on", "model.fzn"});
    assertTrue(plain.symmetry());
    assertTrue(plain.components());
  }

  @Test
  void optionValueMayFollowAnEqualsSign() {
    // --lp=off was taken for an unknown option and ignored, so the relaxation stayed on
    Options opt = new Options(new String[] {"--lp=off", "-t", "50", "--restart=luby", "model.fzn"});
    assertTrue(!opt.lp());
    assertEquals("model.fzn", opt.getFileName());
    assertTrue(new Options(new String[] {"--lp", "on", "model.fzn"}).lp());
  }

  @Test
  void allSolutionsOptionPrintsImprovingSolutionsOfRestartSearch() throws IOException {
    // For optimization -a asks for the intermediate solutions; it was rejected together with
    // restart search, where it is only meaningless for satisfaction problems.
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_ne(x, y);
        solve :: int_search([x,y],input_order,indomain_min,complete) :: restart_constant(10) %s;
        """;

    assertEquals(
        List.of("x = 1; y = 2;", "x = 2; y = 1;", "x = 3; y = 1;"),
        solveAllInOrder(model.formatted("maximize x")));

    String[] out = run(model.formatted("satisfy"), "-a");
    assertEquals("", out[0]);
    assertTrue(out[1].contains("cannot be used in restart search of a satisfaction problem"));
  }

  @Test
  void allSolutionsSearchStoppedByTimeOutIsNotReportedComplete() throws IOException {
    // An all-solutions satisfaction search that hit the time limit after finding solutions
    // printed ========== as if all 13! circuits had been enumerated.
    String model =
        """
        array [1..14] of var 1..14: x :: output_array([1..14]);
        constraint jacop_circuit(x);
        solve :: int_search(x,input_order,indomain_min,complete) satisfy;
        """;
    String out = run(model, "-a", "-t", "100")[0];
    assertTrue(out.contains("----------"), out.lines().limit(5).toList().toString());
    assertTrue(!out.contains("=========="), "search reported complete after a time-out");
    assertTrue(out.contains("=====TIME-OUT====="), "no time-out reported");
  }

  @Test
  void complementarySearchPrintsEachOutputSolutionOnce() throws IOException {
    // -cs labelled every variable, also under -a, so the output solutions with x < y, where the
    // half-reified b may take both values, were printed twice (9 solutions instead of 6).
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        var bool: b;
        constraint int_ne(x, y);
        constraint int_lt_imp(x, y, b);
        solve satisfy;
        """;
    for (String[] options : new String[][] {{"-a"}, {"-a", "-cs"}, {"-a", "-cs", "--lcg", "off"}}) {
      String out = run(model, options)[0];
      List<String> solutions =
          Arrays.stream(out.split("----------\n"))
              .map(String::strip)
              .filter(s -> s.startsWith("x ="))
              .toList();
      assertEquals(6, solutions.size(), Arrays.toString(options) + "\n" + out);
      assertEquals(6, new HashSet<>(solutions).size(), Arrays.toString(options) + "\n" + out);
      assertTrue(out.contains("=========="), Arrays.toString(options) + "\n" + out);
    }
  }

  @Test
  void circuitPostsAlldistinctUnderDomainAnnotation() throws IOException {
    // x1 and x2 take 3 and 4 between them (a Hall set), so x5 cannot be 3 or 4. Circuit alone
    // propagates all-different on fixed values only and needs two failed decisions on x5; the
    // Alldistinct posted with it under ::domain removes them at the root.
    String fzn =
        """
        var {3,4}: x1:: output_var;
        var {3,4}: x2:: output_var;
        var {1,2,4,5}: x3:: output_var;
        var {1,2,3,5}: x4:: output_var;
        var {1,2,3,4}: x5:: output_var;
        array [1..5] of var int: x = [x1,x2,x3,x4,x5];
        constraint jacop_circuit(x)%s;
        solve :: int_search([x5,x4,x3,x2,x1],input_order,indomain_max,complete) satisfy;
        """;

    String domain = run(fzn.formatted(" :: domain"), "-s")[0];
    assertTrue(domain.contains("x5 = 2;"), domain);
    assertTrue(domain.contains("%%%mzn-stat: failures=0"), domain);
    // a circuit of 5 nodes gets no Alldistinct by default
    String plain = run(fzn.formatted(""), "-s")[0];
    assertTrue(plain.contains("x5 = 2;"), plain);
    assertTrue(plain.contains("%%%mzn-stat: failures=2"), plain);
  }

  @Test
  void circuitPostsAlldistinctByDefaultFromThirtyNodes() throws IOException {
    // The Hall set {x1, x2} on {3, 4} in a circuit of 30 nodes, 30 -> 2 -> 4 -> 5 -> ... -> 29
    // -> 1 -> 3 -> 30: the Alldistinct posted by default removes 3 and 4 from x30 at the root.
    // Option -b leaves it out.
    String fzn = hallSetSuccessors(30) + "constraint jacop_circuit(x);\n" + hallSetSearch(30);

    String out = run(fzn, "-s")[0];
    assertTrue(out.contains("x30 = 2;"), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
    String bounds = run(fzn, "-s", "-b")[0];
    assertTrue(bounds.contains("x30 = 2;"), bounds);
    assertTrue(bounds.contains("%%%mzn-stat: failures=2"), bounds);
  }

  @Test
  void subcircuitUnderProofKeepsSuccessorsDifferent() throws IOException {
    // Nodes 1 and 2 both have successor 3. Under --proof the subcircuit was a decomposition by
    // positions without the all-different, which accepted 1 -> 3 -> 1 with 2 -> 3, so wide-set
    // tpp and mario proved optima better than the true ones.
    String fzn =
        """
        var {3}: x1:: output_var;
        var {3}: x2:: output_var;
        var 1..3: x3:: output_var;
        array [1..3] of var int: x = [x1,x2,x3];
        constraint jacop_subcircuit(x);
        solve satisfy;
        """;
    String prefix = tmp.resolve("subcircuit").toString();
    String out = run(fzn, "--proof", prefix)[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    assertTrue(run(fzn)[0].contains("=====UNSATISFIABLE====="));
  }

  @Test
  void subcircuitUnderProofLabelsPositions() throws IOException {
    // Two cycles, 1 -> 2 -> 1 and 3 -> 4 -> 3. The --proof decomposition rules out the second cycle
    // only once the positions are fixed, and the successors leave them open. -a ignores --proof but
    // keeps its decomposition, and its search labelled the successors alone, so it printed the two
    // cycles (as the hand-over after a slow LCG did on mario_t_hard_5, which proved 4482).
    String fzn =
        """
        var {2}: x1:: output_var;
        var {1}: x2:: output_var;
        var {4}: x3:: output_var;
        var {3}: x4:: output_var;
        array [1..4] of var int: x = [x1,x2,x3,x4];
        constraint jacop_subcircuit(x);
        solve satisfy;
        """;
    String prefix = tmp.resolve("subcircuitcycles").toString();
    String all = run(fzn, "-a", "--proof", prefix)[0];
    assertTrue(all.contains("=====UNSATISFIABLE====="), all);
    String proof = run(fzn, "--proof", prefix)[0];
    assertTrue(proof.contains("=====UNSATISFIABLE====="), proof);
  }

  @Test
  void networkFlowUnderProofIsProved() throws IOException {
    // Two units from node 1 to node 3, directly at cost 5 or through node 2 at cost 1 + 1. Under
    // --proof NetworkFlow had no OPB encoding and the proof stopped; with fixed weights it is now
    // posted as its rows, which the proof derives from.
    String fzn =
        """
        var 0..2: f1:: output_var;
        var 0..2: f2:: output_var;
        var 0..2: f3:: output_var;
        var 0..20: cost:: output_var;
        array [1..3] of var int: f = [f1,f2,f3];
        array [1..3] of var int: w = [5,1,1];
        constraint jacop_networkflow([1,3,1,2,2,3],f,w,[2,0,-2],cost);
        solve minimize cost;
        """;
    String prefix = tmp.resolve("networkflow").toString();
    String out = run(fzn, "--proof", prefix)[0];
    assertTrue(out.contains("cost = 4;"), out);
    assertTrue(!out.contains("does not support"), out);
    String proof = Files.readString(Path.of(prefix + ".pbp"), StandardCharsets.UTF_8);
    assertTrue(proof.contains("conclusion BOUNDS 4 4"), proof);
  }

  @Test
  void fixedTasteUnderProofKeepsLcg() throws IOException {
    // 24 queens in the annotation's order. Under --proof the fixed-search taste stopped LCG after
    // 1 ms, its search returned and closed the proof, and LCG went on after a taste it did not keep
    // (ratio 10^6): the next proof step threw "Stream closed". Under --proof LCG keeps the search.
    int n = 24;
    StringBuilder fzn = new StringBuilder();
    StringBuilder q = new StringBuilder();
    for (int i = 0; i < n; i++) {
      fzn.append("var 1..").append(n).append(": q").append(i).append(":: output_var;\n");
      q.append(i == 0 ? "" : ",").append('q').append(i);
    }
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        fzn.append("constraint int_ne(q").append(i).append(",q").append(j).append(");\n");
        fzn.append("constraint int_lin_ne([1,-1],[q").append(i).append(",q").append(j);
        fzn.append("],").append(j - i).append(");\n");
        fzn.append("constraint int_lin_ne([1,-1],[q").append(i).append(",q").append(j);
        fzn.append("],").append(i - j).append(");\n");
      }
    }
    fzn.append("solve :: int_search([").append(q).append("],input_order,indomain_min,complete)");
    fzn.append(" satisfy;\n");
    String prefix = tmp.resolve("taste").toString();
    String out =
        run(
            fzn.toString(),
            "--proof",
            prefix,
            "-t",
            "60000",
            "--free-config",
            "lcg-fixed-at=0.00001,lcg-fixed-ratio=1000000,lcg-fixed-share=0.001")[0];
    assertTrue(out.contains("----------"), out);
    String proof = Files.readString(Path.of(prefix + ".pbp"), StandardCharsets.UTF_8);
    assertTrue(proof.contains("conclusion SAT"), proof);
  }

  @Test
  void selfCountingUnderProofIsProved() throws IOException {
    // A magic sequence of length 4: x[i] counts the value i in x, as in nmseq. The cardinality
    // detector's GCC had counters among its counted variables, which the OPB model left out, so
    // the proof stopped; under --proof those counters are now copies linked by equalities.
    StringBuilder fzn = new StringBuilder();
    StringBuilder constraints = new StringBuilder();
    for (int i = 0; i < 4; i++) {
      fzn.append("var 0..3: x").append(i).append(":: output_var;\n");
    }
    int b = 0;
    for (int i = 0; i < 4; i++) {
      StringBuilder ints = new StringBuilder();
      for (int j = 0; j < 4; j++) {
        fzn.append("var bool: b").append(b).append(";\n");
        fzn.append("var 0..1: i").append(b).append(";\n");
        constraints.append("constraint int_eq_reif(x").append(j).append(",").append(i);
        constraints.append(",b").append(b).append(");\n");
        constraints.append("constraint bool2int(b").append(b).append(",i").append(b).append(");\n");
        ints.append(j == 0 ? "" : ",").append("i").append(b);
        b++;
      }
      constraints.append("constraint int_lin_eq([1,1,1,1,-1],[").append(ints).append(",x");
      constraints.append(i).append("],0);\n");
    }
    fzn.append(constraints);
    fzn.append("solve satisfy;\n");
    String prefix = tmp.resolve("selfcounting").toString();
    String out = run(fzn.toString(), "--proof", prefix, "-debug")[0];
    assertTrue(out.contains("redundant GCC"), out);
    assertTrue(out.contains("----------"), out);
    assertTrue(!out.contains("does not support"), out);
    String proof = Files.readString(Path.of(prefix + ".pbp"), StandardCharsets.UTF_8);
    assertTrue(proof.contains("end pseudo-Boolean proof"), proof);
  }

  @Test
  void rootFailureUnderFreeSearchIsProved() throws IOException {
    // s is false (x5 <= x1 cannot hold), so r is true, and the row of r fails over the bounds:
    // the store of the LCG solver fails at the root. Under -f the root probing ran first, saw the
    // failure and reported UNSAT without the proof starting, so the proof files stayed empty
    // (MiniZinc fuzz seed 2012355).
    String fzn =
        """
        var 0..1: x1:: output_var;
        var {0,2,5,6}: x2:: output_var;
        var -5..-4: x3:: output_var;
        var -3..5: x4:: output_var;
        var 2..5: x5:: output_var;
        var -6..10: obj:: output_var;
        var bool: r:: output_var;
        var bool: s:: output_var;
        constraint bool_clause([r,s],[]);
        constraint int_lin_le_reif([-1,1,-3],[x2,x4,x3],1,r);
        constraint int_lin_le_imp([-1,1],[x1,x5],0,s);
        constraint int_lin_eq([2,-1],[x4,obj],0);
        solve maximize obj;
        """;
    String prefix = tmp.resolve("rootfailure").toString();
    String out = run(fzn, "-f", "--lcg", "on", "--proof", prefix)[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    String proof = Files.readString(Path.of(prefix + ".pbp"), StandardCharsets.UTF_8);
    assertTrue(proof.contains("conclusion BOUNDS INF INF"), proof);
    assertTrue(proof.contains("end pseudo-Boolean proof"), proof);
  }

  @Test
  void subcircuitPostsAlldistinctByDefaultFromThirtyNodes() throws IOException {
    // The same Hall set: Subcircuit alone tries x30 = 4 and x30 = 3 first.
    String fzn = hallSetSuccessors(30) + "constraint jacop_subcircuit(x);\n" + hallSetSearch(30);

    String out = run(fzn, "-s")[0];
    assertTrue(out.contains("x30 = 2;"), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
    String bounds = run(fzn, "-s", "-b")[0];
    assertTrue(bounds.contains("x30 = 2;"), bounds);
    assertTrue(!bounds.contains("%%%mzn-stat: failures=0"), bounds);
  }

  @Test
  void largeSparseAlldiffGetsDomainConsistency() throws IOException {
    // An all_different over more than 100 variables got bounds consistency (Alldiff) whatever its
    // domains. x1 and x2 take 3 and 5 between them, a Hall set that is not an interval, so bounds
    // consistency tries x120 = 5 and x120 = 3 first. The domains are sparse, so the constraint is
    // now an Alldistinct, which removes 3 and 5 from x120 at the root (as on the successor
    // arrays of multi-agent-graph-coverage, where only domain consistency finds a solution).
    int n = 120;
    StringBuilder fzn = new StringBuilder();
    fzn.append("var {3,5}: x1:: output_var;\n").append("var {3,5}: x2:: output_var;\n");
    for (int i = 3; i < n; i++) {
      fzn.append("var {")
          .append(10 + i)
          .append(',')
          .append(1000 + i)
          .append("}: x")
          .append(i)
          .append(":: output_var;\n");
    }
    fzn.append("var {1,2,3,5}: x").append(n).append(":: output_var;\n");
    fzn.append("array [1..").append(n).append("] of var int: x = [");
    for (int i = 1; i <= n; i++) {
      fzn.append(i > 1 ? "," : "").append('x').append(i);
    }
    fzn.append("];\nconstraint jacop_alldiff(x);\n").append(hallSetSearch(n));

    // without --lcg, whose conflicts the failures statistic does not count
    String out = run(fzn.toString(), "-s", "--lcg", "off")[0];
    assertTrue(out.contains("x120 = 2;"), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
  }

  @Test
  void channelledAlldiffOverManyValuesGetsDomainConsistency() throws IOException {
    // An all_different over more than 64 dense values gets bounds consistency (Alldiff). Here 60
    // variables share 70 values, and the elements y_i = c[x_i] with y1, y2 = 1 leave x1 and x2 the
    // values 3 and 5, a Hall set that is not an interval, so bounds consistency tries x60 = 3
    // first. Elements channel from every variable and there are few spare values, so the
    // constraint is an Alldistinct, which removes 3 and 5 from x60 at the root (as with cost
    // bounds in a bottleneck assignment).
    int n = 60;
    StringBuilder c = new StringBuilder();
    for (int v = 1; v <= 70; v++) {
      c.append(v > 1 ? "," : "").append(v == 3 || v == 5 ? 1 : 2);
    }
    StringBuilder fzn = new StringBuilder("array [1..70] of int: c = [" + c + "];\n");
    for (int i = 1; i <= n; i++) {
      fzn.append("var ").append(i <= 2 ? "1" : "3").append("..70: x").append(i);
      fzn.append(":: output_var;\n");
      fzn.append("var ").append(i <= 2 ? "1..1" : "1..2").append(": y").append(i).append(";\n");
    }
    fzn.append("array [1..").append(n).append("] of var int: x = [");
    for (int i = 1; i <= n; i++) {
      fzn.append(i > 1 ? "," : "").append('x').append(i);
    }
    fzn.append("];\n");
    for (int i = 1; i <= n; i++) {
      fzn.append("constraint array_int_element(x")
          .append(i)
          .append(",c,y")
          .append(i)
          .append(");\n");
    }
    fzn.append("constraint jacop_alldiff(x);\n");
    String model = fzn + hallSetSearch(n).replace("indomain_max", "indomain_min");

    // without --lcg, whose conflicts the failures statistic does not count
    String out = run(model, "-s", "--lcg", "off")[0];
    assertTrue(out.contains("x60 = 4;"), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
    // the sum of the y_i (at least 118 over 60 distinct indices) also removes 3 and 5 at the root
    System.setProperty("org.jacop.fz.alldiffChannel", "false");
    System.setProperty("org.jacop.fz.permutationElementSums", "false");
    try {
      String bounds = run(model, "-s", "--lcg", "off")[0];
      assertTrue(bounds.contains("x60 = 4;"), bounds);
      assertTrue(!bounds.contains("%%%mzn-stat: failures=0"), bounds);
    } finally {
      System.clearProperty("org.jacop.fz.alldiffChannel");
      System.clearProperty("org.jacop.fz.permutationElementSums");
    }
    System.setProperty("org.jacop.fz.alldiffChannel", "false");
    try {
      String sums = run(model, "-s", "--lcg", "off")[0];
      assertTrue(sums.contains("x60 = 4;"), sums);
      assertTrue(sums.contains("%%%mzn-stat: failures=0"), sums);
    } finally {
      System.clearProperty("org.jacop.fz.alldiffChannel");
    }
  }

  @Test
  void channelledAlldiffWithManySpareValuesKeepsBoundsConsistency() throws IOException {
    // Three variables over 100 values: the elements channel from them, but with that many spare
    // values the rule keeps Alldiff, which tries x3 = 3 first.
    StringBuilder c = new StringBuilder();
    for (int v = 1; v <= 100; v++) {
      c.append(v > 1 ? "," : "").append(v == 3 || v == 5 ? 1 : 9);
    }
    String fzn =
        "array [1..100] of int: c = ["
            + c
            + "];\n"
            + "var 1..100: x1:: output_var;\n"
            + "var 1..100: x2:: output_var;\n"
            + "var 3..100: x3:: output_var;\n"
            + "var 1..2: y1;\n"
            + "var 1..2: y2;\n"
            + "array [1..3] of var int: x = [x1,x2,x3];\n"
            + "constraint array_int_element(x1,c,y1);\n"
            + "constraint array_int_element(x2,c,y2);\n"
            + "constraint jacop_alldiff(x);\n"
            + "solve :: int_search([x3,x2,x1],input_order,indomain_min,complete) satisfy;\n";

    String out = run(fzn, "-s", "--lcg", "off")[0];
    assertTrue(out.contains("x3 = 4;"), out);
    assertTrue(!out.contains("%%%mzn-stat: failures=0"), out);
    System.setProperty("org.jacop.fz.alldiffChannel", "loose");
    try {
      String loose = run(fzn, "-s", "--lcg", "off")[0];
      assertTrue(loose.contains("x3 = 4;"), loose);
      assertTrue(loose.contains("%%%mzn-stat: failures=0"), loose);
    } finally {
      System.clearProperty("org.jacop.fz.alldiffChannel");
    }
  }

  /** Successors of n nodes with the Hall set {x1, x2} on {3, 4} and x_n in 1..4. */
  private static String hallSetSuccessors(int n) {
    StringBuilder fzn = new StringBuilder();
    fzn.append("var {3,4}: x1:: output_var;\n").append("var {3,4}: x2:: output_var;\n");
    fzn.append("var {5,").append(n).append("}: x3:: output_var;\n");
    for (int i = 4; i < n; i++) {
      fzn.append("var {1,").append(i + 1).append("}: x").append(i).append(":: output_var;\n");
    }
    fzn.append("var 1..4: x").append(n).append(":: output_var;\n");
    fzn.append("array [1..").append(n).append("] of var int: x = [");
    for (int i = 1; i <= n; i++) {
      fzn.append(i > 1 ? "," : "").append('x').append(i);
    }
    return fzn.append("];\n").toString();
  }

  /** Search on x_n first, largest value first. */
  private static String hallSetSearch(int n) {
    StringBuilder order = new StringBuilder();
    for (int i = n; i >= 1; i--) {
      order.append(i < n ? "," : "").append('x').append(i);
    }
    return "solve :: int_search([" + order + "],input_order,indomain_max,complete) satisfy;\n";
  }

  @Test
  void sequenceSearchStatisticsCountReportedSolutions() throws IOException {
    // Each search of a seq_search counted the solutions of its own phase and the statistics
    // summed them: 4 solutions were reported as solutions=22.
    String model =
        """
        array [1..2] of var 1..2: x :: output_array([1..2]);
        array [1..2] of var bool: b :: output_array([1..2]);
        constraint int_ne(x[1],x[2]);
        constraint bool_xor(b[1],b[2],true);
        solve :: seq_search([int_search(x,input_order,indomain_min,complete),bool_search(b,input_order,indomain_min,complete)]) satisfy;
        """;
    String out = run(model, "-a", "-s")[0];
    assertEquals(4, out.lines().filter(l -> l.equals("----------")).count(), out);
    assertTrue(out.contains("%%%mzn-stat: solutions=4\n"), out);
  }

  @Test
  void restartSearchFindsTheOptimumAfterRestartsWithoutABetterSolution() throws IOException {
    // Restart search stopped after the first restart that found no better solution and printed
    // ========== for the last solution (c = 1 here) as if it were optimal.
    String model =
        """
        array [1..6] of var 1..6: x :: output_array([1..6]);
        var -100..100: c :: output_var;
        constraint int_ne(x[1], x[2]);
        constraint int_ne(x[1], x[3]);
        constraint int_ne(x[2], x[3]);
        constraint int_ne(x[3], x[4]);
        constraint int_ne(x[4], x[5]);
        constraint int_ne(x[5], x[6]);
        constraint int_ne(x[4], x[6]);
        constraint int_ne(x[1], x[6]);
        constraint int_lin_eq([-3,2,-1,4,-2,1,-1],[x[1],x[2],x[3],x[4],x[5],x[6],c],0);
        solve :: int_search(x,input_order,indomain_min,complete) :: %s minimize c;
        """;

    for (String restart : List.of("restart_luby(1)", "restart_geometric(1.5,1)")) {
      List<String> lines = run(model.formatted(restart))[0].lines().toList();
      assertTrue(lines.contains("c = -27;"), restart + ":\n" + lines);
      assertTrue(lines.contains("=========="), restart + ":\n" + lines);
    }

    // With a limit on the number of restarts the search is not complete.
    String limited = run(model.formatted("restart_luby(1)"), "--restart-limit", "1")[0];
    assertTrue(limited.contains("----------"), limited);
    assertTrue(!limited.contains("=========="), limited);
  }

  @Test
  void relaxAndReconstructPrintsImprovingSolutionsAndAProvedOptimum() throws IOException {
    // Relaxed runs lost the bound on the cost and printed worse solutions, and the end of the
    // search was never reported, even when a run that fixed no variable had explored everything.
    String model =
        """
        array [1..6] of var 1..6: x :: output_array([1..6]);
        var -100..100: c :: output_var;
        constraint int_ne(x[1], x[2]);
        constraint int_ne(x[1], x[3]);
        constraint int_ne(x[2], x[3]);
        constraint int_ne(x[3], x[4]);
        constraint int_ne(x[4], x[5]);
        constraint int_ne(x[5], x[6]);
        constraint int_ne(x[4], x[6]);
        constraint int_ne(x[1], x[6]);
        constraint int_lin_eq([-3,2,-1,4,-2,1,-1],[x[1],x[2],x[3],x[4],x[5],x[6],c],0);
        solve :: int_search(x,input_order,indomain_min,complete)
          :: restart_geometric(1.5,1) :: relax_and_reconstruct(x, 50) minimize c;
        """;

    for (String seed : List.of("1", "2", "3")) {
      List<String> lines = run(model, "-a", "-r", seed)[0].lines().toList();
      List<Integer> costs =
          lines.stream()
              .filter(l -> l.startsWith("c = "))
              .map(l -> Integer.parseInt(l.substring(4, l.length() - 1)))
              .toList();
      for (int i = 1; i < costs.size(); i++) {
        assertTrue(costs.get(i) < costs.get(i - 1), "seed " + seed + ": " + costs);
      }
      assertEquals(-27, costs.getLast(), "seed " + seed + ":\n" + lines);
      assertTrue(lines.contains("=========="), "seed " + seed + ":\n" + lines);
    }
  }

  private static List<Integer> distances(String stdout) {
    return stdout
        .lines()
        .filter(l -> l.startsWith("distance = "))
        .map(l -> Integer.parseInt(l.substring(11, l.length() - 1)))
        .toList();
  }

  private static String annotationModel(String name) throws IOException {
    return Files.readString(Path.of("src/test/fz/annotations", name + ".fzn"));
  }

  @Test
  void relaxAndReconstructTspKeepsImproving() throws IOException {
    // tsp-relax (16 cities, relax_and_reconstruct(d, 60), restart_luby(3000)) improved to 6875 and
    // then printed worse and worse tours, up to 9257, because the bound on the distance was lost
    // after the first relaxed restart. The optimum is 6859 (proved by tsp-restart and by Gecode).
    String model = annotationModel("tsp-relax");
    for (String seed : List.of("1", "4")) {
      String out = run(model, "-a", "-r", seed, "--restart-limit", "1200")[0];
      List<Integer> distances = distances(out);
      for (int i = 1; i < distances.size(); i++) {
        assertTrue(distances.get(i) < distances.get(i - 1), "seed " + seed + ": " + distances);
      }
      assertEquals(6859, distances.getLast(), "seed " + seed + ": " + distances);
    }
  }

  @Test
  void restartAndWarmStartAnnotationModels() throws IOException {
    for (String name : List.of("tsp-restart", "tsp-warm-restart")) {
      String out = run(annotationModel(name), "-a")[0];
      List<Integer> distances = distances(out);
      for (int i = 1; i < distances.size(); i++) {
        assertTrue(distances.get(i) < distances.get(i - 1), name + ": " + distances);
      }
      assertEquals(6859, distances.getLast(), name + ": " + distances);
      assertTrue(out.contains("=========="), name + ":\n" + out);
    }
    // warm_start puts its values first: all six permutations, starting with [3,2,1]
    List<String> warm =
        run(annotationModel("warm"), "-a")[0].lines().filter(l -> l.startsWith("x = ")).toList();
    assertEquals(6, new TreeSet<>(warm).size(), warm.toString());
    assertEquals(6, warm.size(), warm.toString());
    assertTrue(warm.getFirst().contains("[3, 2, 1]"), warm.toString());
  }

  @Test
  void restartSearchReportsUnsatisfiableModels() throws IOException {
    // Restart search printed ========== without any solution for an unsatisfiable optimization
    // model, and nothing at all for an unsatisfiable satisfaction model.
    String model =
        """
        array [1..4] of var 1..3: x :: output_array([1..4]);
        var 0..20: c :: output_var;
        constraint int_ne(x[1], x[2]);
        constraint int_ne(x[1], x[3]);
        constraint int_ne(x[1], x[4]);
        constraint int_ne(x[2], x[3]);
        constraint int_ne(x[2], x[4]);
        constraint int_ne(x[3], x[4]);
        constraint int_lin_eq([1,1,1,1,-1],[x[1],x[2],x[3],x[4],c],0);
        solve :: int_search(x,input_order,indomain_min,complete) :: restart_luby(1) %s;
        """;

    for (String kind : List.of("minimize c", "satisfy")) {
      String stdout = run(model.formatted(kind))[0];
      assertEquals(List.of("=====UNSATISFIABLE====="), stdout.lines().toList(), kind);
    }
  }

  @Test
  void memberOfEmptyBoolArrayIsUnsatisfiable() throws IOException {
    // member on an empty array restricted y to an empty domain. For a 0/1 variable that threw a
    // NullPointerException in BoundDomain.in instead of failing.
    String fzn =
        """
        var bool: y :: output_var;
        var 0..1: yi;
        constraint jacop_member_bool([],yi);
        constraint bool2int(y,yi);
        solve satisfy;
        """;

    String stdout = run(fzn)[0];
    assertTrue(stdout.contains("=====UNSATISFIABLE====="), stdout);
  }

  @Test
  void inverseOfItselfIsSymmetricAlldifferent() throws IOException {
    // inverse(x, x) with x1, x3 in {2, 4} and x2, x4 in {1, 3, 5}: x5 can only be a fixed point,
    // and the other four form an even cycle with two solutions. The domain consistent propagator
    // finds them without a failure.
    String fzn =
        """
        array [1..5] of var 1..5: x :: output_array([1..5]);
        constraint set_in(x[1], {2, 4});
        constraint set_in(x[3], {2, 4});
        constraint set_in(x[2], {1, 3, 5});
        constraint set_in(x[4], {1, 3, 5});
        constraint jacop_assignment(x, x, 1, 1);
        solve satisfy;
        """;
    String out = run(fzn, "-a", "-s")[0];
    assertEquals(2, out.lines().filter(l -> l.startsWith("x = ")).count(), out);
    System.setProperty("org.jacop.fz.symmetricAlldifferent", "domain");
    try {
      out = run(fzn, "-a", "-s")[0];
    } finally {
      System.clearProperty("org.jacop.fz.symmetricAlldifferent");
    }
    assertEquals(2, out.lines().filter(l -> l.startsWith("x = ")).count(), out);
    assertTrue(out.contains("%%%mzn-stat: failures=0"), out);
    // three variables that may each take either of the other two have no perfect matching, which
    // fails before search; channeling x[i] = j with x[j] = i (Assignment) needed a search node
    String odd =
        """
        array [1..3] of var 1..3: x :: output_array([1..3]);
        constraint set_in(x[1], {2, 3});
        constraint set_in(x[2], {1, 3});
        constraint set_in(x[3], {1, 2});
        constraint jacop_assignment(x, x, 1, 1);
        solve satisfy;
        """;
    out = run(odd, "-s")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    assertFalse(out.contains("%%%mzn-stat: nodes="), out);
  }

  @Test
  void inverseWithIndexSetsOfDifferentSizeIsUnsatisfiable() throws IOException {
    // jacop_assignment with arrays of different length threw ArrayIndexOutOfBoundsException when
    // posting (invf shorter) or NullPointerException during propagation (invf longer).
    String model =
        """
        array [1..%d] of var 1..%d: f :: output_array([1..%1$d]);
        array [1..%2$d] of var 1..%1$d: g :: output_array([1..%2$d]);
        constraint jacop_assignment(f,g,1,1);
        solve satisfy;
        """;
    for (int[] size : new int[][] {{2, 3}, {3, 2}}) {
      String[] out = run(model.formatted(size[0], size[1]), "-a");
      List<String> lines = out[0].lines().filter(l -> !l.startsWith("%%")).toList();
      assertEquals(List.of("=====UNSATISFIABLE====="), lines, out[0] + out[1]);
    }
  }

  @Test
  void projectScheduleKeepsTheBooleanClausesOfLcg() throws IOException {
    // under --lcg the Boolean constraints are clauses kept for the SAT solver, not in the store;
    // the project schedule heuristic of -f checked its schedules in the store alone, printed the
    // makespan 4 that breaks the chain s3 -> s2 -> s1 the clauses force, and the search then
    // proved it optimal
    String fzn =
        """
        var 0..20: s1 :: output_var;
        var 0..20: s2 :: output_var;
        var 0..20: s3 :: output_var;
        var 0..30: m :: output_var;
        var bool: b1;
        var bool: b2;
        constraint jacop_cumulative([s1, s2, s3], [3, 2, 2], [1, 1, 1], 2);
        constraint int_lin_le([1, -1], [s1, m], -3);
        constraint int_lin_le([1, -1], [s2, m], -2);
        constraint int_lin_le([1, -1], [s3, m], -2);
        constraint int_lin_le_reif([1, -1], [s2, s1], -2, b1);
        constraint int_lin_le_reif([1, -1], [s3, s2], -2, b2);
        constraint bool_clause([b1], []);
        constraint bool_clause([b2], []);
        solve minimize m;
        """;
    String out = run(fzn, "-f", "--lcg", "on")[0];
    List<Integer> makespans =
        out.lines()
            .filter(l -> l.startsWith("m = "))
            .map(l -> Integer.parseInt(l.substring(4, l.length() - 1)))
            .toList();
    assertEquals(7, makespans.get(makespans.size() - 1), out);
    assertTrue(makespans.stream().allMatch(v -> v >= 7), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void inverseWithAVariableRepeatedInOneArrayIsUnsatisfiable() throws IOException {
    // jacop_assignment with ::domain posts an implied Alldistinct on f, whose constructor threw
    // IllegalArgumentException when a variable is repeated in f; the model has no solution.
    String model =
        """
        var 1..3: a :: output_var;
        var 1..3: b :: output_var;
        array [1..3] of var 1..3: g :: output_array([1..3]);
        constraint jacop_assignment(%s, %s, 1, 1)%s;
        solve satisfy;
        """;
    for (String annotation : new String[] {"", " :: domain"}) {
      for (String[] args : new String[][] {{"[a, b, a]", "g"}, {"g", "[a, b, a]"}}) {
        String[] out = run(model.formatted(args[0], args[1], annotation), "-a");
        List<String> lines = out[0].lines().filter(l -> !l.startsWith("%%")).toList();
        assertEquals(List.of("=====UNSATISFIABLE====="), lines, out[0] + out[1]);
      }
    }
  }

  @Test
  void debugOptionPrintsConstraints() throws IOException {
    // -debug printed the constraints through a logger that has no appender, so only the search
    // was printed.
    String fzn =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_ne(x, y);
        solve satisfy;
        """;

    String stdout = run(fzn, "-debug")[0];
    assertTrue(
        stdout.lines().anyMatch(line -> line.startsWith("% XneqY")),
        "constraints missing from -debug output:\n" + stdout);
  }

  @Test
  void freeSearchIgnoresSeveralSearchAnnotations() throws IOException {
    // With two or more search annotations -f followed them instead of using free search.
    String fzn =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_ne(x, y);
        solve :: int_search([x], input_order, indomain_max, complete)
              :: int_search([y], input_order, indomain_max, complete) satisfy;
        """;

    assertEquals("x = 3;\ny = 2;", solutionLines(run(fzn)[0]));
    assertEquals("x = 1;\ny = 2;", solutionLines(run(fzn, "-f", "--free-engine", "legacy")[0]));
    // the new engine follows the annotations only on the runs it interleaves them on
    assertEquals(
        "x = 1;\ny = 2;", solutionLines(run(fzn, "-f", "--free-config", "interleave=none")[0]));
  }

  @Test
  void freeSearchTakesAnySearchAnnotationCount() throws IOException {
    // -f put the model's int_search annotations in one sequence of selections, which held at most
    // 128: the 2020 code-generator models have 150 and failed with "At most 128 selections".
    int n = 150;
    StringBuilder model = new StringBuilder();
    StringBuilder searches = new StringBuilder();
    StringBuilder sum = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var 1..3: x").append(i).append(";\n");
      searches
          .append(i > 0 ? ", " : "")
          .append("int_search([x")
          .append(i)
          .append("], input_order, indomain_min, complete)");
      sum.append(i > 0 ? ", " : "").append('x').append(i);
    }
    model.append("var 0..1000: total :: output_var;\n");
    for (int i = 0; i + 1 < n; i++) {
      model.append("constraint int_le(x").append(i).append(", x").append(i + 1).append(");\n");
    }
    model.append("constraint int_le(2, x").append(n - 1).append(");\n");
    String ones = String.join(",", Collections.nCopies(n, "1"));
    model.append("constraint int_lin_eq([").append(ones).append(",-1], [").append(sum);
    model.append(", total], 0);\n");
    model.append("solve :: seq_search([").append(searches).append("]) minimize total;\n");

    for (String[] options :
        List.of(new String[0], new String[] {"-f"}, new String[] {"--lcg", "off", "-f"})) {
      String out = run(model.toString(), options)[0];
      // x is 1 but for the last one, which is 2
      assertTrue(
          out.contains("total = 151;") && out.contains("=========="),
          String.join(" ", options) + ": " + out);
    }
  }

  @Test
  void freeSearchReportsAllSolutionsOncePerAssignmentOfOutputVariables() throws IOException {
    // Free search labelled every variable, so with -a x = 0 was reported once for each value of
    // b, which x = 0 leaves free and which is not an output variable, and the set s, which is not
    // an output variable either, gave every solution again for each of its values.
    String fzn =
        """
        var 0..1: x:: output_var;
        var bool: b;
        var set of 1..2: s;
        constraint int_eq_imp(x,0,b);
        solve satisfy;
        """;

    String stdout = run(fzn, "-f", "-a")[0];
    List<String> solutions =
        Arrays.stream(stdout.split("----------\\R"))
            .map(FlatzincFrontEndTest::solutionLines)
            .filter(b -> !b.isBlank())
            .sorted()
            .toList();
    assertEquals(List.of("x = 0;", "x = 1;"), solutions, stdout);
    assertTrue(stdout.contains("=========="), stdout);
  }

  @Test
  void newFreeSearchEngineGivesTheResultsOfTheLegacyOne() throws IOException {
    String[] models = {
      // satisfaction with integers and Booleans
      """
      var 1..4: x :: output_var;
      var 1..4: y :: output_var;
      var bool: b :: output_var;
      constraint int_ne(x, y);
      constraint int_le_reif(x, y, b);
      constraint int_lin_le([1, 1], [x, y], 6);
      solve satisfy;
      """,
      // optimisation
      """
      var 1..4: x :: output_var;
      var 1..4: y :: output_var;
      var bool: b :: output_var;
      var -20..20: c :: output_var;
      constraint int_ne(x, y);
      constraint int_le_reif(x, y, b);
      constraint int_lin_eq([3, -2, 5, -1], [x, y, b, c], 0);
      solve minimize c;
      """,
      """
      var 1..4: x :: output_var;
      var 1..4: y :: output_var;
      constraint int_lin_le([1, 1], [x, y], 6);
      solve maximize x;
      """,
      // no solution
      """
      var 1..2: x :: output_var;
      var 1..2: y :: output_var;
      var 1..2: z :: output_var;
      constraint int_ne(x, y);
      constraint int_ne(y, z);
      constraint int_ne(x, z);
      solve satisfy;
      """,
      // annotated searches, interleaved with free search
      """
      var 1..4: x :: output_var;
      var 1..4: y :: output_var;
      var bool: b :: output_var;
      var -20..20: c :: output_var;
      constraint int_ne(x, y);
      constraint int_le_reif(x, y, b);
      constraint int_lin_eq([3, -2, 5, -1], [x, y, b, c], 0);
      solve :: int_search([y, x], input_order, indomain_max, complete) maximize c;
      """,
      """
      var 1..4: x :: output_var;
      var 1..4: y :: output_var;
      var bool: b :: output_var;
      constraint int_ne(x, y);
      constraint int_le_reif(x, y, b);
      solve :: seq_search([bool_search([b], input_order, indomain_max, complete),
                           int_search([y], input_order, indomain_max, complete)]) satisfy;
      """,
      // sets
      """
      var set of 1..3: s :: output_var;
      var 1..3: x :: output_var;
      constraint set_card(s, 2);
      constraint set_in(x, s);
      solve satisfy;
      """
    };
    String[][] engines = {
      {"--free-engine", "new"},
      {"--free-engine", "new", "--restart", "luby", "--restart-scale", "1"},
      {"--free-engine", "new", "--restart-scale", "1", "--free-config", "interleave=solution"},
      {
        "--free-engine",
        "new",
        "--free-config",
        "heuristic=afc,lc=0,phase=0,restarts=none,interleave=none"
      }
    };
    for (String model : models) {
      boolean optimisation = model.contains("minimize") || model.contains("maximize");
      String legacy =
          normalised(run(model, "-f", "--free-engine", "legacy", "-a")[0], optimisation);
      for (String[] engine : engines) {
        String[] options = Arrays.copyOf(new String[] {"-f", "-a"}, 2 + engine.length);
        System.arraycopy(engine, 0, options, 2, engine.length);
        assertEquals(
            legacy,
            normalised(run(model, options)[0], optimisation),
            model + Arrays.toString(engine));
      }
    }
  }

  /** The solution lines of an output, without comments. */
  private static String solutionLines(String stdout) {
    return stdout
        .lines()
        .filter(line -> !line.startsWith("%") && !line.startsWith("-") && !line.startsWith("="))
        .collect(Collectors.joining("\n"));
  }

  /**
   * An output reduced to what free search engines must agree on: for satisfaction the set of
   * solutions, for optimisation the last one, and the final status lines.
   */
  private static String normalised(String stdout, boolean optimisation) {
    List<String> blocks =
        Arrays.stream(stdout.split("----------\\R"))
            .map(b -> b.lines().filter(l -> !l.startsWith("%")).collect(Collectors.joining(" ")))
            .filter(b -> !b.isBlank())
            .toList();
    List<String> solutions = blocks.stream().filter(b -> !b.startsWith("=")).toList();
    String status = blocks.stream().filter(b -> b.startsWith("=")).collect(Collectors.joining());
    return (optimisation ? solutions.getLast() : new TreeSet<>(solutions).toString())
        + " "
        + status;
  }

  private static final String PRIORITY_WITH_SEQ_SEARCH_ROW =
      """
      var 1..2: a:: output_var;
      var 1..2: b:: output_var;
      var 1..2: c:: output_var;
      solve :: priority_search([c,a],[int_search([c],input_order,indomain_min,complete),\
      seq_search([int_search([a],input_order,indomain_max,complete),\
      int_search([b],input_order,indomain_min,complete)])],input_order,complete) satisfy;
      """;

  @Test
  void seqSearchInPrioritySearchKeepsTheHeuristicsOfItsSearches() throws IOException {
    // The first search of a seq_search under priority_search got the heuristic of the last one, so
    // b was labelled first and a was left to the completion search (indomain_min).
    assertEquals(
        List.of(
            "a = 2; b = 1; c = 1;",
            "a = 2; b = 2; c = 1;",
            "a = 1; b = 1; c = 1;",
            "a = 1; b = 2; c = 1;",
            "a = 2; b = 1; c = 2;",
            "a = 2; b = 2; c = 2;",
            "a = 1; b = 1; c = 2;",
            "a = 1; b = 2; c = 2;"),
        solveAllInOrder(PRIORITY_WITH_SEQ_SEARCH_ROW));
  }

  @Test
  void prioritySearchStopsAtTheRequestedNumberOfSolutions() throws IOException {
    // The priority search stopped at its own count of solutions, taken from the listeners of its
    // child searches, which count each other's solutions: -n 3 stopped after 2 solutions and
    // reported the search complete.
    String out = run(PRIORITY_WITH_SEQ_SEARCH_ROW, "-n", "3")[0];
    assertEquals(3, out.split("----------", -1).length - 1, out);
    assertTrue(!out.contains("=========="), out);
  }

  @Test
  void prioritySearchSkipsASearchWithNoVariables() throws IOException {
    // An empty search was dropped from the list of searches, so the priority variables and the
    // searches no longer matched and the solver stopped with a RuntimeException.
    String fzn =
        """
        var 1..2: a:: output_var;
        var 1..2: b:: output_var;
        solve :: priority_search([a,b],[int_search([],input_order,indomain_min,complete),\
        int_search([b],input_order,indomain_max,complete)],input_order,complete) satisfy;
        """;

    assertEquals(
        List.of("a = 1; b = 2;", "a = 2; b = 2;", "a = 1; b = 1;", "a = 2; b = 1;"),
        solveAllInOrder(fzn));
  }

  @Test
  void prioritySearchBreaksTiesWithTheTieBreakingMetric() throws IOException {
    // most_constrained: smallest domain, ties broken by the larger number of constraints. The tie
    // was decided by comparing the domain size of p1 (2) with the constraint count of p2 (3), so
    // p2 was searched first although p1 has 4 constraints.
    String fzn =
        """
        var 0..1: p1:: output_var;
        var 0..1: p2:: output_var;
        var 0..9: y1;
        var 0..9: y2;
        var 0..9: y3;
        var 0..9: y4;
        constraint int_ne(y1,p1);
        constraint int_ne(y2,p1);
        constraint int_ne(y3,p1);
        constraint int_ne(y4,p1);
        constraint int_ne(y1,p2);
        constraint int_ne(y2,p2);
        constraint int_ne(y3,p2);
        solve :: priority_search([p1,p2],[int_search([p1],input_order,indomain_min,complete),\
        int_search([p2],input_order,indomain_min,complete)],most_constrained,complete) satisfy;
        """;

    assertEquals(
        List.of("p1 = 0; p2 = 0;", "p1 = 0; p2 = 1;", "p1 = 1; p2 = 0;", "p1 = 1; p2 = 1;"),
        solveAllInOrder(fzn));
  }

  @Test
  void maxRegretRanksAFixedPriorityVariableLast() throws IOException {
    // A fixed variable has no second value; its regret was computed against MAX_INT, so the
    // priority search chose the row of the constant 2 before the row of a (regret 2), unlike
    // Chuffed, which gives a fixed variable regret 0.
    String fzn =
        """
        var {1,3}: a:: output_var;
        var 1..2: b:: output_var;
        solve :: priority_search([2,a],[int_search([b],input_order,indomain_min,complete),\
        int_search([a],input_order,indomain_min,complete)],max_regret,complete) satisfy;
        """;

    assertEquals(
        List.of("a = 1; b = 1;", "a = 1; b = 2;", "a = 3; b = 1;", "a = 3; b = 2;"),
        solveAllInOrder(fzn));
  }

  /** Runs the model with the given options and returns its stdout and stderr. */
  @Test
  void warmStartOnFloatAndSetVariablesIsIgnored() throws IOException {
    // a hint is only a preference, but float and set hints aborted the run (float values) or
    // crashed the parser (set values)
    String sets =
        """
        var set of 1..4: s:: output_var;
        var 1..4: y:: output_var;
        array [1..1] of var set of int: hs = [s];
        constraint set_card(s,y);
        constraint set_in(y,s);
        solve %s satisfy;
        """;
    Set<String> noHint = solveAll(sets.formatted(""));
    assertEquals(8, noHint.size());
    assertEquals(noHint, solveAll(sets.formatted(":: warm_start(hs,[{1,3}])")));

    String floats =
        """
        var 0.0..10.0: f:: output_var;
        var 2..5: y:: output_var;
        var 2.0..5.0: yf;
        array [1..1] of var float: hf = [f];
        array [1..1] of var int: hy = [y];
        constraint float_lin_le([-1.0,1.0],[f,yf],-0.5);
        constraint int2float(y,yf);
        solve :: warm_start(hy,[4]) :: warm_start(hf,[3.0]) minimize f;
        """;
    String[] out = run(floats);
    assertTrue(out[0].contains("y = 2;") && out[0].contains("=========="), out[0] + out[1]);
  }

  @Test
  void emptyWarmStartIsIgnored() throws IOException {
    // warm_start(x, [<>, <>, <>]) is flattened to warm_start([], []), which crashed the parser
    String fzn =
        """
        var 1..3: x:: output_var;
        var 1..3: y:: output_var;
        constraint int_ne(x,y);
        solve %s satisfy;
        """;
    assertEquals(solveAll(fzn.formatted("")), solveAll(fzn.formatted(":: warm_start([],[])")));
  }

  @Test
  void warmStartWithMoreValuesThanVariablesUsesTheCommonPart() throws IOException {
    // the values were read up to their own length, past the end of the variables
    String fzn =
        """
        var 1..3: x:: output_var;
        var 1..3: y:: output_var;
        constraint int_ne(x,y);
        solve :: warm_start([x],[2,3]) satisfy;
        """;
    String out = run(fzn)[0];
    assertTrue(out.contains("x = 2;"), out);
    assertEquals(6, solveAll(fzn).size());
  }

  @Test
  void warmStartArrayIsUsed() throws IOException {
    // warm_start_array, which MiniZinc makes for a set hint without set support and which users
    // write to group hints, was ignored
    String fzn =
        """
        var 1..3: x:: output_var;
        var 1..3: y:: output_var;
        var bool: b:: output_var;
        constraint int_ne(x,y);
        constraint int_eq_imp(x,3,b);
        solve %s satisfy;
        """;
    String hint =
        ":: warm_start_array([warm_start([x,y],[3,1]),warm_start_array([warm_start([b],[true])])])";
    String out = run(fzn.formatted(hint))[0];
    assertTrue(out.contains("x = 3;") && out.contains("y = 1;") && out.contains("b = true;"), out);
    assertEquals(solveAll(fzn.formatted("")), solveAll(fzn.formatted(hint)));
  }

  @Test
  void warmStartInSequenceSearchStopsAtTheTimeLimit() {
    // a warm_start inside seq_search (or next to another search annotation) was not in the list of
    // searches that get the time limit, so a long search under it ignored -t; 13 pigeons in 12
    // holes take hours without the limit
    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i < 13; i++) {
      fzn.append("var 1..12: x").append(i).append(";\n");
    }
    StringBuilder vars = new StringBuilder();
    StringBuilder hint = new StringBuilder();
    for (int i = 0; i < 13; i++) {
      vars.append(i == 0 ? "" : ",").append("x").append(i);
      hint.append(i == 0 ? "" : ",").append(i % 12 + 1);
    }
    fzn.append("array [1..13] of var int: x = [").append(vars).append("];\n");
    for (int i = 0; i < 13; i++) {
      for (int j = i + 1; j < 13; j++) {
        fzn.append("constraint int_ne(x").append(i).append(",x").append(j).append(");\n");
      }
    }
    fzn.append("solve :: seq_search([warm_start(x,[")
        .append(hint)
        .append("]),int_search(x,input_order,indomain_min,complete)]) satisfy;\n");

    // the disequalities would become an all-different, which proves at once that the pigeons do
    // not fit
    System.setProperty("org.jacop.fz.alldifferent", "false");
    try {
      String out =
          assertTimeoutPreemptively(Duration.ofSeconds(60), () -> run(fzn.toString(), "-t", "500"))[
              0];
      assertTrue(out.contains("=====UNKNOWN====="), out);
    } finally {
      System.clearProperty("org.jacop.fz.alldifferent");
    }
  }

  /** Pigeons x0..x(n-1) in 1..holes, pairwise different by binary tables (minus one pair). */
  private static String tablePigeons(int n, int holes, boolean dropPair) {
    StringBuilder ne = new StringBuilder();
    for (int a = 1; a <= holes; a++) {
      for (int b = 1; b <= holes; b++) {
        if (a != b && !(dropPair && a == 1 && b == 2)) {
          ne.append(ne.isEmpty() ? "" : ",").append(a).append(',').append(b);
        }
      }
    }
    StringBuilder fzn = new StringBuilder();
    fzn.append("predicate jacop_table_int(array [int] of var int: x,array [int] of int: t);\n");
    fzn.append("array [1..").append(ne.toString().split(",").length).append("] of int: T = [");
    fzn.append(ne).append("];\n");
    for (int i = 0; i < n; i++) {
      fzn.append("var 1..").append(holes).append(": x").append(i).append(" :: output_var;\n");
    }
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        fzn.append("constraint jacop_table_int([x").append(i).append(",x").append(j);
        fzn.append("],T);\n");
      }
    }
    return fzn.append("solve satisfy;\n").toString();
  }

  @Test
  void binaryTablesOfDisequalitiesBecomeAllDifferent() throws IOException {
    // XCSP3 pigeonsPlus writes x_i != x_j as binary tables; read as disequalities they give an
    // all-different over 13 pigeons in 12 holes, which fails at the root; the tables alone search
    // for hours (pigeonsPlus-11-04 took millions of failures)
    String out =
        assertTimeoutPreemptively(
            Duration.ofSeconds(60),
            () -> run(tablePigeons(13, 12, false), "--lcg", "off", "-t", "5000"))[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void binaryTableMissingOnlySomeEqualPairsIsNoDisequality() throws IOException {
    // (1,2) is missing as well, so the table is no disequality: the solutions stay those of the
    // tables (4 pigeons in 4 holes, 1 never at a smaller index than 2: 12 of 24)
    String model = tablePigeons(4, 4, true);
    Set<String> withDetection = solveAll(model);
    System.setProperty("org.jacop.fz.alldifferent", "false");
    try {
      assertEquals(solveAll(model), withDetection);
    } finally {
      System.clearProperty("org.jacop.fz.alldifferent");
    }
    assertEquals(12, withDetection.size(), withDetection.toString());
  }

  /** The n-queens model as MiniZinc flattens abs(q[i] - q[j]) != j - i, with auxiliaries. */
  private static String flattenedQueens(int n) {
    StringBuilder fzn = new StringBuilder();
    fzn.append("array [1..").append(n).append("] of var 1..").append(n);
    fzn.append(": q :: output_array([1..").append(n).append("]);\n");
    StringBuilder cs = new StringBuilder();
    int aux = 0;
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        int c = j - i;
        String t = "t" + aux;
        String a = "a" + aux++;
        fzn.append("var ").append(1 - n).append("..").append(n - 1).append(": ").append(t);
        fzn.append(" :: var_is_introduced :: is_defined_var;\n");
        fzn.append("var ").append(domainWithout(0, n - 1, c)).append(": ").append(a);
        fzn.append(" :: var_is_introduced :: is_defined_var;\n");
        cs.append("constraint int_lin_ne([1,-1],[q[").append(i).append("],q[").append(j);
        cs.append("]],0);\n");
        cs.append("constraint int_lin_eq([1,-1,-1],[q[").append(i).append("],q[").append(j);
        cs.append("],").append(t).append("],0) :: defines_var(").append(t).append(");\n");
        cs.append("constraint int_abs(").append(t).append(',').append(a);
        cs.append(") :: defines_var(").append(a).append(");\n");
      }
    }
    return fzn.append(cs).append("solve satisfy;\n").toString();
  }

  // lo..hi without v, as a FlatZinc set
  private static String domainWithout(int lo, int hi, int v) {
    StringJoiner values = new StringJoiner(",", "{", "}");
    for (int k = lo; k <= hi; k++) {
      if (k != v) {
        values.add(Integer.toString(k));
      }
    }
    return values.toString();
  }

  @Test
  void networkFlowModesKeepTheSolutions() throws IOException {
    // the flow conservation rows, NetworkFlow, or both, with and without free search: the same
    // flows and costs on random networks
    Random rnd = new Random(20261121);
    for (int run = 0; run < 25; run++) {
      String model = randomNetworkFlow(rnd);
      Set<String> reference = null;
      for (String mode : new String[] {"global", "rows", "both", "auto"}) {
        System.setProperty("org.jacop.fz.networkFlow", mode);
        try {
          for (String[] options : new String[][] {{}, {"-f"}}) {
            Set<String> solutions = new TreeSet<>(solveAllInOrder(model, options));
            if (reference == null) {
              reference = solutions;
            }
            assertEquals(
                reference, solutions, mode + " " + Arrays.toString(options) + "\n" + model);
          }
        } finally {
          System.clearProperty("org.jacop.fz.networkFlow");
        }
      }
    }
  }

  // a network of 3 to 5 nodes and up to 7 arcs with flows 0..2 and fixed weights 0..3, balances
  // that add up to 0, as jacop_networkflow (nodes numbered from 1)
  private static String randomNetworkFlow(Random rnd) {
    int nodes = 3 + rnd.nextInt(3);
    int arcs = 3 + rnd.nextInt(5);
    StringBuilder m = new StringBuilder();
    StringJoiner arc = new StringJoiner(",", "[", "]");
    StringJoiner flows = new StringJoiner(",", "[", "]");
    StringJoiner weights = new StringJoiner(",", "[", "]");
    for (int i = 0; i < arcs; i++) {
      int from = 1 + rnd.nextInt(nodes);
      int to = 1 + (from + rnd.nextInt(nodes - 1)) % nodes;
      arc.add(from + "," + to);
      m.append("var 0..2: f").append(i).append(" :: output_var;\n");
      flows.add("f" + i);
      weights.add(Integer.toString(rnd.nextInt(4)));
    }
    int[] balance = new int[nodes];
    for (int k = 0; k < 2; k++) {
      int a = rnd.nextInt(nodes);
      int b = rnd.nextInt(nodes);
      balance[a]++;
      balance[b]--;
    }
    StringJoiner b = new StringJoiner(",", "[", "]");
    for (int v : balance) {
      b.add(Integer.toString(v));
    }
    m.append("var 0..100: cost :: output_var;\n");
    m.append("constraint jacop_networkflow(")
        .append(arc)
        .append(",")
        .append(flows)
        .append(",")
        .append(weights)
        .append(",")
        .append(b)
        .append(",cost);\n");
    m.append("solve satisfy;\n");
    return m.toString();
  }

  @Test
  void absoluteDifferencesOfQueensBecomeDiagonalCliques() throws IOException {
    // t = q[i] - q[j], a = |t| with a hole at j - i: the rewrite drops t and a, and the diagonals
    // become all-different cliques with offsets (CPAI08 queens-100: 34 s and 43,168 nodes under
    // lazy clause generation before, 0.2 s and 88 nodes after)
    String model = flattenedQueens(7);
    String debug = run(model, "-debug", "-s")[0];
    assertTrue(debug.contains("% absolute differences rewritten: 21 of 21,"), debug);
    assertEquals(3, debug.split("% alldifferent on 7 variables", -1).length - 1, debug);
    Set<String> rewritten = solveAll(model);
    System.setProperty("org.jacop.fz.absoluteDifference", "false");
    try {
      assertEquals(solveAll(model), rewritten);
    } finally {
      System.clearProperty("org.jacop.fz.absoluteDifference");
    }
    assertEquals(40, rewritten.size());
  }

  @Test
  void absoluteDifferencesOutsideCliquesStay() throws IOException {
    // three queens: no clique of five, so the two adjacent pairs, whose hole at 1 would become
    // lone disequalities, keep their auxiliaries; the corner pair excludes only the end of its
    // range, which becomes two bounds
    String debug = run(flattenedQueens(3), "-debug", "-s")[0];
    assertTrue(debug.contains("% absolute differences rewritten: 1 of 3, 0 disequalities"), debug);
  }

  @Test
  void absoluteDifferenceRewriteKeepsTheSolutions() throws IOException {
    // every rewrite is made, also one whose disequalities are in no clique
    System.setProperty("org.jacop.fz.absoluteDifference", "all");
    try {
      randomAbsoluteDifferences();
    } finally {
      System.clearProperty("org.jacop.fz.absoluteDifference");
    }
  }

  private void randomAbsoluteDifferences() throws IOException {
    // random x, y with holes, t defined by q * t + p * x - p * y = c in any term order, t and a
    // with
    // holes and narrowed bounds: the solutions over x and y are those without the rewrite
    Random rnd = new Random(20261120);
    int fired = 0;
    for (int run = 0; run < 60; run++) {
      int p = (rnd.nextBoolean() ? 1 : -1) * (1 + rnd.nextInt(2));
      int q = rnd.nextBoolean() ? p : -p;
      int c = q * (rnd.nextInt(5) - 2);
      String[] terms = {"x", "y", "t"};
      int[] coefficients = {p, -p, q};
      int r = rnd.nextInt(3);
      StringBuilder fzn = new StringBuilder();
      fzn.append("var ").append(randomSet(rnd, 0, 6)).append(": x :: output_var;\n");
      fzn.append("var ").append(randomSet(rnd, 0, 6)).append(": y :: output_var;\n");
      fzn.append("var ").append(rnd.nextBoolean() ? "-9..9" : randomSet(rnd, -9, 9));
      fzn.append(": t :: var_is_introduced;\n");
      fzn.append("var ")
          .append(rnd.nextInt(4) == 0 ? "0..9" : randomSet(rnd, 0, 1 + rnd.nextInt(9)));
      fzn.append(": a :: var_is_introduced;\n");
      StringJoiner ws = new StringJoiner(",", "[", "]");
      StringJoiner vs = new StringJoiner(",", "[", "]");
      for (int k = 0; k < 3; k++) {
        ws.add(Integer.toString(coefficients[(k + r) % 3]));
        vs.add(terms[(k + r) % 3]);
      }
      fzn.append("constraint int_lin_eq(").append(ws).append(',').append(vs).append(',');
      fzn.append(c).append(");\n");
      fzn.append("constraint int_abs(t,a);\nsolve satisfy;\n");
      String model = fzn.toString();
      if (run(model, "-debug", "-s")[0].contains("% absolute differences rewritten: 1 of 1,")) {
        fired++;
      }
      Set<String> rewritten = solveAll(model);
      System.setProperty("org.jacop.fz.absoluteDifference", "false");
      try {
        assertEquals(solveAll(model), rewritten, model);
      } finally {
        System.setProperty("org.jacop.fz.absoluteDifference", "all");
      }
    }
    assertTrue(fired >= 20, "rewritten in " + fired + " of 60");
  }

  // a random non-empty subset of lo..hi, as a FlatZinc set
  private static String randomSet(Random rnd, int lo, int hi) {
    StringJoiner values = new StringJoiner(",", "{", "}");
    int added = 0;
    for (int k = lo; k <= hi; k++) {
      if (rnd.nextInt(3) > 0 || k == hi && added == 0) {
        values.add(Integer.toString(k));
        added++;
      }
    }
    return values.toString();
  }

  /** The pigeon-hole problem as XCSP3 writes it: conflict tables over 0/1, n holes. */
  private static String conflictTableHoles(int pigeons, int n) {
    StringBuilder fzn = new StringBuilder();
    fzn.append("predicate jacop_negative_table_int(array [int] of var int: x,");
    fzn.append("array [int] of int: t);\n");
    fzn.append("array [1..").append(n).append("] of int: T1 = [0");
    fzn.append(",0".repeat(n - 1)).append("];\n");
    fzn.append("array [1..2] of int: T2 = [1,1];\n");
    for (int p = 0; p < pigeons; p++) {
      for (int h = 0; h < n; h++) {
        // a Boolean seen through its 0/1 integer, as MiniZinc flattens bool2int arguments
        fzn.append("var bool: b").append(p).append('_').append(h).append(" :: output_var;\n");
        fzn.append("var 0..1: x").append(p).append('_').append(h).append(" :: is_defined_var;\n");
      }
    }
    for (int p = 0; p < pigeons; p++) {
      for (int h = 0; h < n; h++) {
        fzn.append("constraint bool2int(b").append(p).append('_').append(h).append(",x").append(p);
        fzn.append('_').append(h).append(") :: defines_var(x").append(p).append('_').append(h);
        fzn.append(");\n");
      }
    }
    for (int p = 0; p < pigeons; p++) {
      fzn.append("constraint jacop_negative_table_int([");
      for (int h = 0; h < n; h++) {
        fzn.append(h == 0 ? "" : ",").append('x').append(p).append('_').append(h);
      }
      fzn.append("],T1);\n");
    }
    for (int h = 0; h < n; h++) {
      for (int p = 0; p < pigeons; p++) {
        for (int q = p + 1; q < pigeons; q++) {
          fzn.append("constraint jacop_negative_table_int([x").append(p).append('_');
          fzn.append(h).append(",x").append(q).append('_').append(h).append("],T2);\n");
        }
      }
    }
    return fzn.append("solve satisfy;\n").toString();
  }

  @Test
  void negativeTablesOverBooleansAreClausesTheRootRefutationSees() throws IOException {
    // hole-10 (XCSP 2017): the forbidden rows of 0/1 tables are clauses, so the model is a pure
    // clause model; its root clause refutation must run before JaSAT takes it (nothing at the
    // root woke it), and refutes the pigeons at once, where JaSAT does not finish
    String out =
        assertTimeoutPreemptively(
            Duration.ofSeconds(60),
            () ->
                run(
                    conflictTableHoles(11, 10),
                    "--lcg",
                    "on",
                    "--search-statistics",
                    "-t",
                    "5000"))[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    assertTrue(out.contains("lpRefutation=refuted"), out);
    // 3 pigeons in 3 holes, at least one hole each and none shared: 3! = 6 ways, as clauses too
    assertEquals(6, solveAll(conflictTableHoles(3, 3)).size());
    assertTrue(
        run(conflictTableHoles(3, 3), "--search-statistics")[0].contains("negativeTableClauses=1"));
    // with a constraint other than a clause the tables stay tables (StillLife: sums and tables ran
    // 1.4-3x slower with the tables as clauses)
    String mixed =
        conflictTableHoles(3, 3)
            .replace("solve ", "constraint int_lin_le([1,1],[x0_0,x1_1],2);\nsolve ");
    assertFalse(run(mixed, "--search-statistics")[0].contains("negativeTableClauses"));
    assertEquals(6, solveAll(mixed).size());
  }

  /** Courses of credit 1..n over 3 periods, as XCSP3 BACP rows: credit in the period column. */
  private static String tableCourses(int n) {
    StringBuilder par = new StringBuilder();
    StringBuilder var = new StringBuilder();
    StringBuilder con = new StringBuilder();
    par.append("predicate jacop_table_int(array [int] of var int: x,array [int] of int: t);\n");
    par.append("predicate jacop_maximum(var int: m,array [int] of var int: x);\n");
    for (int i = 1; i <= n; i++) {
      par.append("array [1..12] of int: T").append(i).append(" = [").append(i);
      par.append(",0,0,0,0,").append(i).append(",0,1,0,0,").append(i).append(",2];\n");
      for (int j = 0; j < 3; j++) {
        var.append("var 0..").append(i).append(": c").append(i).append('_').append(j);
        var.append(" :: output_var;\n");
      }
      var.append("var 0..2: p").append(i).append(" :: output_var;\n");
      con.append("constraint jacop_table_int([c").append(i).append("_0,c").append(i);
      con.append("_1,c").append(i).append("_2,p").append(i).append("],T").append(i).append(");\n");
    }
    for (int j = 0; j < 3; j++) {
      var.append("var 0..100: l").append(j).append(" :: output_var;\n");
      StringBuilder w = new StringBuilder("-1");
      StringBuilder x = new StringBuilder("l").append(j);
      for (int i = 1; i <= n; i++) {
        w.append(",1");
        x.append(",c").append(i).append('_').append(j);
      }
      con.append("constraint int_lin_eq([").append(w).append("],[").append(x).append("],0);\n");
    }
    var.append("var 0..100: m :: output_var;\n");
    con.append("constraint jacop_maximum(m,[l0,l1,l2]);\n");
    return par.append(var).append(con).append("solve minimize m;\n").toString();
  }

  @Test
  void tableColumnsWithConstantSumPostTheSum() throws IOException {
    // every row of a course table holds its credit in one period column, so the credit columns
    // sum to the credit; the sum is posted (Bacp-m1-08a, XCSP 2018, proved in 0.2 s instead of
    // not in 240 s) and the optimum stays the same
    String model = tableCourses(4);
    String out = run(model, "-s", "--search-statistics")[0];
    assertTrue(out.contains("%%%mzn-stat: impliedTableSums=1"), out);
    // credits 1..4 over 3 periods: the largest load is at least 10 / 3, so 4
    assertTrue(out.contains("m = 4;") && out.contains("=========="), out);
    System.setProperty("org.jacop.fz.tableSums", "false");
    try {
      String off = run(model, "--search-statistics")[0];
      assertFalse(off.contains("impliedTableSums"), off);
      assertTrue(off.contains("m = 4;") && off.contains("=========="), off);
    } finally {
      System.clearProperty("org.jacop.fz.tableSums");
    }
  }

  @Test
  void intComparisonWithConstantAndFixedBooleanKeepsExactlyTheSolutions() throws IOException {
    // int_ne_reif(x, c, false) left x unconstrained instead of fixing it to c, and the half-reified
    // comparisons with the constant first (int_eq_imp(c, x, b), int_lt_imp(c, x, b), ...) set b
    // when the comparison held or removed x = c when b was false, which loses solutions.
    // Every comparison, argument order, Boolean (false, true, free) and domain is checked
    // against enumeration.
    String[] ops = {"eq", "ne", "lt", "le"};
    int c = 2;
    int[][] domains = {{0, 3}, {2, 2}, {0, 1}, {3, 5}, {1, 2}, {2, 3}};
    for (String op : ops) {
      for (String kind : new String[] {"reif", "imp"}) {
        for (boolean constantFirst : new boolean[] {false, true}) {
          for (String b : new String[] {"false", "true", "free"}) {
            for (int[] d : domains) {
              String args = constantFirst ? c + ",x" : "x," + c;
              String fzn =
                  "var "
                      + d[0]
                      + ".."
                      + d[1]
                      + ": x:: output_var;\n"
                      + ("free".equals(b)
                          ? "var bool: b:: output_var;\n"
                          : "var bool: b = " + b + ";\n")
                      + "constraint int_"
                      + op
                      + "_"
                      + kind
                      + "("
                      + args
                      + ",b);\nsolve satisfy;\n";
              Set<String> expected = new TreeSet<>();
              for (int x = d[0]; x <= d[1]; x++) {
                int l = constantFirst ? c : x;
                int r = constantFirst ? x : c;
                boolean holds =
                    switch (op) {
                      case "eq" -> l == r;
                      case "ne" -> l != r;
                      case "lt" -> l < r;
                      default -> l <= r;
                    };
                for (boolean bv : new boolean[] {false, true}) {
                  if (!"free".equals(b) && bv != "true".equals(b)) {
                    continue;
                  }
                  if ("reif".equals(kind) ? holds == bv : !bv || holds) {
                    expected.add(
                        "free".equals(b) ? "b = " + bv + "; x = " + x + ";" : "x = " + x + ";");
                  }
                }
              }
              Set<String> actual = solveAll(fzn);
              actual.remove("=====UNSATISFIABLE=====");
              assertEquals(expected, actual, fzn);
            }
          }
        }
      }
    }
  }

  @Test
  void lcgExplainsEachDeferredRemovalOnce() {
    // a magic sequence over a literal budget of 0, so no value removal is pushed to the solver:
    // a reason expanded each deferred removal at every citation, and the counts cite each other's
    // removals, which took exponential time (over a minute for 80 counts)
    int n = 80;
    StringBuilder model = new StringBuilder();
    model.append("predicate jacop_count(array [int] of var int: x, int: y, var int: c);\n");
    StringJoiner xs = new StringJoiner(",");
    for (int i = 0; i < n; i++) {
      model.append("var 0..").append(n).append(": x").append(i).append(" :: output_var;\n");
      xs.add("x" + i);
    }
    model.append("array [1..").append(n).append("] of var int: xs = [").append(xs).append("];\n");
    for (int i = 0; i < n; i++) {
      model.append("constraint jacop_count(xs, ").append(i).append(", x").append(i).append(");\n");
    }
    model.append("solve satisfy;\n");
    System.setProperty("jacop.lcg.literalBudget", "0");
    try {
      String out =
          assertTimeoutPreemptively(Duration.ofSeconds(30), () -> run(model.toString(), "--lcg"))[
              0];
      int[] x = new int[n];
      Matcher m = Pattern.compile("x(\\d+) = (\\d+);").matcher(out);
      int found = 0;
      while (m.find()) {
        x[Integer.parseInt(m.group(1))] = Integer.parseInt(m.group(2));
        found++;
      }
      assertEquals(n, found, out);
      for (int i = 0; i < n; i++) {
        int value = i;
        assertEquals(x[i], Arrays.stream(x).filter(v -> v == value).count(), out);
      }
    } finally {
      System.clearProperty("jacop.lcg.literalBudget");
    }
  }

  @Test
  void lcgSolvesOptimisationWithClauses() throws IOException {
    // --lcg: bool_clause and array_bool_or go to JaSAT as clauses, the rest propagates as
    // constraints; every improving solution is printed, then the optimum.
    String model =
        """
        var 0..5: x :: output_var;
        var 0..5: y :: output_var;
        var bool: a :: output_var;
        var bool: b :: output_var;
        var bool: c;
        constraint bool_clause([a, b], []);
        constraint array_bool_or([a, c], b);
        constraint int_le_reif(x, 2, a);
        constraint int_le_reif(y, 1, b);
        constraint int_lin_le([1, 1], [x, y], 7);
        constraint int_ne(x, y);
        solve maximize x;
        """;
    String out = run(model, "--lcg", "--search-statistics")[0];
    assertTrue(out.contains("x = 5;"), out);
    assertTrue(out.strip().contains("=========="), out);
    assertTrue(out.contains("lcgExplanations"), out);
    String last = out.substring(out.lastIndexOf("x = "));
    assertTrue(last.startsWith("x = 5;") && last.contains("b = true;"), last);
  }

  @Test
  void engineStatisticsArePrintedOnlyInVerboseMode() throws IOException {
    // -s prints the standard FlatZinc statistics only; the statistics of LCG, LP, presolve,
    // components, ... come with -v (or --search-statistics, or -debug) as well
    String model =
        """
        var 0..5: x :: output_var;
        var 0..5: y :: output_var;
        constraint int_lin_le([1, 1], [x, y], 7);
        constraint int_ne(x, y);
        solve maximize x;
        """;
    String plain = run(model, "-s")[0];
    assertTrue(plain.contains("%%%mzn-stat: nodes="), plain);
    for (String extra : List.of("lcg", "components", "presolve", "lp", "nodesPerSecond")) {
      assertTrue(
          plain.lines().noneMatch(l -> l.startsWith("%%%mzn-stat: " + extra)),
          extra + "\n" + plain);
    }
    for (String[] flags :
        List.of(
            new String[] {"-s", "-v"},
            new String[] {"--search-statistics"},
            new String[] {"-s", "-debug"})) {
      String out = run(model, flags)[0];
      assertTrue(out.contains("%%%mzn-stat: lpRows="), String.join(" ", flags) + "\n" + out);
      assertTrue(out.contains("%%%mzn-stat: components="), String.join(" ", flags) + "\n" + out);
    }
  }

  @Test
  void verboseSolutionStatisticsCountTheNodesOfEveryEngine() throws IOException {
    // -v prints the statistics after each solution: their nodes counted the searches of the
    // annotation alone, 0 under LCG and free search (reported by Krzysztof Kuchcinski for -f) and
    // under the default search with --lcg off; they now count what the final statistics count
    String model =
        """
        var 0..9: a :: output_var;
        var 0..9: b :: output_var;
        var 0..9: c :: output_var;
        var 0..9: d :: output_var;
        var 0..9: e :: output_var;
        var 0..9: f :: output_var;
        var 0..300: obj :: output_var;
        constraint int_lin_le([3, 5, 7, 4, 6, 2], [a, b, c, d, e, f], 40);
        constraint int_lin_eq([4, 7, 9, 5, 8, 3, -1], [a, b, c, d, e, f, obj], 0);
        constraint int_ne(a, b);
        constraint int_ne(c, d);
        constraint int_ne(e, f);
        constraint int_ne(a, f);
        solve maximize obj;
        """;
    Pattern nodes = Pattern.compile("^%%%mzn-stat: nodes=(\\d+)$", Pattern.MULTILINE);
    for (String[] flags :
        List.of(
            new String[] {"-s", "-v", "-f"},
            new String[] {"-s", "-v"},
            new String[] {"-s", "-v", "--lcg", "off", "-f"},
            new String[] {"-s", "-v", "--lcg", "off"})) {
      String out = run(model, flags)[0];
      List<Long> counts = new ArrayList<>();
      Matcher m = nodes.matcher(out);
      while (m.find()) {
        counts.add(Long.parseLong(m.group(1)));
      }
      String what = String.join(" ", flags) + "\n" + out;
      // the block of each solution, then the final statistics
      assertTrue(counts.size() >= 2, what);
      long last = counts.get(counts.size() - 2);
      long total = counts.get(counts.size() - 1);
      assertTrue(last > 0, what);
      assertTrue(last <= total, what);
      assertTrue(out.contains("objective=57"), what);
    }
  }

  @Test
  void lcgSplitsLongLinearConstraintsAndKeepsTheOptimum() throws IOException {
    // --lcg splits a linear constraint of more than 20 terms into sums of blocks of about
    // sqrt(n) terms: the optimum stays that of the flat constraints and of the CP solver, and the
    // linear reasons, about 32 atoms on the flat sums of 60 terms, get below 16; sums of 25 terms
    // are split too, with shorter reasons than flat
    java.util.Random rnd = new java.util.Random(3);
    int shorter25 = 0;
    for (int run = 0; run < 16; run++) {
      int n = run < 12 ? 60 : 25;
      StringBuilder model = new StringBuilder();
      // 60 terms over 6 independent values: each x(i) equals y(i mod 6), so the search is small
      for (int j = 0; j < 6; j++) {
        model.append("var 0..2: y%d;\n".formatted(j));
      }
      for (int i = 0; i < n; i++) {
        model.append("var 0..2: x%d;\n".formatted(i));
      }
      model.append("var -1000..1000: s;\n");
      model.append("var -1000..1000: obj :: output_var;\n");
      for (int i = 0; i < n; i++) {
        model.append("constraint int_le(x%d, y%d);\n".formatted(i, i % 6));
        model.append("constraint int_le(y%d, x%d);\n".formatted(i % 6, i));
      }
      String xs =
          java.util.stream.IntStream.range(0, n)
              .mapToObj(i -> "x" + i)
              .collect(Collectors.joining(","));
      int[][] w = new int[3][n];
      for (int[] row : w) {
        for (int i = 0; i < n; i++) {
          row[i] = rnd.nextInt(9) - 3;
        }
      }
      String[] ws = new String[3];
      for (int k = 0; k < 3; k++) {
        ws[k] = Arrays.stream(w[k]).mapToObj(Integer::toString).collect(Collectors.joining(","));
      }
      model.append("constraint int_lin_le([%s], [%s], %d);\n".formatted(ws[0], xs, 20 + 3 * run));
      model.append("constraint int_lin_le([%s], [%s], %d);\n".formatted(ws[1], xs, 30 - run));
      // the objective is not a term of the long sum, which would then stay whole
      model.append("constraint int_lin_eq([%s,-1], [%s,s], 0);\n".formatted(ws[2], xs));
      model.append("constraint int_lin_eq([1,1,-1], [s,y0,obj], 0);\n");
      model.append(
          "solve :: int_search([y0,y1,y2,y3,y4,y5], input_order, indomain_min, complete) %s obj;\n"
              .formatted(run % 2 == 0 ? "minimize" : "maximize"));
      String[] flatRun =
          run(model.toString(), "--lcg", "--search-statistics", "--free-config", "lcg-split=0");
      String flat = lastObjective(flatRun);
      String cp = lastObjective(run(model.toString()));
      String[] split = run(model.toString(), "--lcg", "--search-statistics");
      assertEquals(cp, flat, model.toString());
      assertEquals(cp, lastObjective(split), model.toString());
      double splitAtoms = linearAtoms(split[0]);
      if (n == 60 && splitAtoms >= 0) {
        assertTrue(splitAtoms < 16, split[0]);
      }
      double flatAtoms = linearAtoms(flatRun[0]);
      if (n == 25 && splitAtoms >= 0 && flatAtoms >= 0) {
        shorter25 += splitAtoms < flatAtoms ? 1 : 0;
      }
    }
    assertTrue(shorter25 > 0, "no sum of 25 terms got shorter linear reasons");
  }

  @Test
  void lcgSplitsSumsOfMoreThan400TermsIntoATree() throws IOException {
    // a sum of 1,700 terms: blocks of sqrt(1700) = 42 terms and a sum of 41 blocks give
    // reasons of about 41 atoms; lcg-split-tree (the default) keeps every sum at 20 terms or
    // fewer, with the same optimum
    java.util.Random rnd = new java.util.Random(5);
    int n = 1700;
    for (int run = 0; run < 2; run++) {
      StringBuilder model = new StringBuilder();
      for (int j = 0; j < 6; j++) {
        model.append("var 0..2: y%d;%n".formatted(j));
      }
      for (int i = 0; i < n; i++) {
        model.append("var 0..2: x%d;%n".formatted(i));
      }
      model.append("var -100000..100000: s;\n");
      model.append("var -100000..100000: obj :: output_var;\n");
      for (int i = 0; i < n; i++) {
        model.append("constraint int_le(x%d, y%d);%n".formatted(i, i % 6));
        model.append("constraint int_le(y%d, x%d);%n".formatted(i % 6, i));
      }
      String xs =
          java.util.stream.IntStream.range(0, n)
              .mapToObj(i -> "x" + i)
              .collect(Collectors.joining(","));
      String ys = "y0,y1,y2,y3,y4,y5";
      String[] ws = new String[2];
      for (int k = 0; k < 2; k++) {
        ws[k] =
            java.util.stream.IntStream.range(0, n)
                .mapToObj(
                    i -> Integer.toString((1 + rnd.nextInt(3)) * (rnd.nextBoolean() ? 1 : -1)))
                .collect(Collectors.joining(","));
      }
      // one long sum: two over the same terms would also be factored (linear overlap)
      model.append(
          "constraint int_lin_le([%s], [%s], %d);%n".formatted("1,1,1,1,1,1", ys, 4 + run));
      model.append("constraint int_lin_eq([%s,-1], [%s,s], 0);%n".formatted(ws[1], xs));
      model.append("constraint int_lin_eq([1,1,-1], [s,y0,obj], 0);\n");
      model.append(
          "solve :: int_search([y0,y1,y2,y3,y4,y5], input_order, indomain_min, complete) %s obj;%n"
              .formatted(run == 0 ? "minimize" : "maximize"));
      String cp = lastObjective(run(model.toString()));
      String[] blocks =
          run(
              model.toString(),
              "--lcg",
              "--search-statistics",
              "--free-config",
              "lcg-split-tree=0");
      // the objective block bound would add six sums of about 280 terms (one per y), which
      // are not split: measure the split sums alone
      String[] tree;
      System.setProperty("org.jacop.fz.blockBound", "false");
      try {
        tree = run(model.toString(), "--lcg", "--search-statistics");
      } finally {
        System.clearProperty("org.jacop.fz.blockBound");
      }
      assertEquals(cp, lastObjective(blocks), model.toString());
      assertEquals(cp, lastObjective(tree), model.toString());
      // 1,701 terms with s: 41 blocks of up to 42 terms; in the tree 86 blocks of up to 20
      // terms, and 9 sums of up to 10 of those
      assertEquals(41, statistic(blocks[0], "lcgSplitSums"), blocks[0]);
      assertEquals(86 + 9, statistic(tree[0], "lcgSplitSums"), tree[0]);
      double treeAtoms = linearAtoms(tree[0]);
      assertTrue(treeAtoms <= 20, tree[0]);
    }
  }

  @Test
  void conditionalEqualitiesBoundTheirVariable() throws IOException {
    // if c then x = a else x = 0 endif, flattened as two reified equalities and an if-then-else
    // of their truths: x is declared var int, and only ConditionalSelect([c, true], [a, 0], x),
    // posted redundantly, keeps it within {0, a}; the optimum stays that of the model without it
    java.util.Random rnd = new java.util.Random(3);
    int n = 12;
    StringBuilder model = new StringBuilder();
    model.append(
        "predicate jacop_if_then_else_bool(array [int] of var bool: c,"
            + "array [int] of var bool: x,var bool: y);\n");
    int[] a = new int[n];
    for (int i = 0; i < n; i++) {
      a[i] = 1 + rnd.nextInt(9);
      model.append(
          "var int: x%d;%nvar bool: c%d;%nvar bool: p%d;%nvar bool: q%d;%n".formatted(i, i, i, i));
    }
    model.append("var -100000..100000: obj :: output_var;\n");
    String xs =
        java.util.stream.IntStream.range(0, n)
            .mapToObj(i -> "x" + i)
            .collect(Collectors.joining(","));
    String cs =
        java.util.stream.IntStream.range(0, n)
            .mapToObj(i -> "c" + i)
            .collect(Collectors.joining(","));
    String ones = String.join(",", java.util.Collections.nCopies(n, "1"));
    model.append("constraint int_lin_eq([%s,-1], [%s,obj], 0);%n".formatted(ones, xs));
    model.append("constraint bool_lin_le([%s], [%s], 4);%n".formatted(ones, cs));
    for (int i = 0; i < n; i++) {
      model.append("constraint int_eq_reif(x%d, %d, p%d);%n".formatted(i, a[i], i));
      model.append("constraint int_eq_reif(x%d, 0, q%d);%n".formatted(i, i));
      model.append(
          "constraint jacop_if_then_else_bool([c%d,true], [p%d,q%d], true);%n".formatted(i, i, i));
    }
    model.append(
        "solve :: bool_search([%s], input_order, indomain_max, complete) maximize obj;%n"
            .formatted(cs));
    int best =
        java.util.Arrays.stream(a)
            .boxed()
            .sorted(java.util.Comparator.reverseOrder())
            .limit(4)
            .mapToInt(Integer::intValue)
            .sum();
    String[] cp = run(model.toString());
    String[] lcg = run(model.toString(), "--lcg");
    String[] debug = run(model.toString(), "-debug");
    String[] off;
    System.setProperty("org.jacop.fz.conditionalEquality", "false");
    try {
      off = run(model.toString(), "--lcg");
    } finally {
      System.clearProperty("org.jacop.fz.conditionalEquality");
    }
    for (String[] out : List.of(cp, lcg, off)) {
      assertEquals("obj = " + best, lastObjective(out[0]), out[0]);
      assertEquals("==========", lastObjective(out), out[0]);
    }
    // one selection per if-then-else, each keeping its x at 0 or a
    String all = debug[0] + debug[1];
    assertEquals(n, all.lines().filter(l -> l.contains("ConditionalSelect")).count(), all);
    assertTrue(all.contains("x0::{0.." + a[0] + "}") || all.contains("x0::{0, " + a[0] + "}"), all);
  }

  // the average atoms of the LinearInt reasons in the -s statistics, or -1 without such reasons
  @Test
  void lcgSplitsLongCountsIntoBlockCounts() throws IOException {
    // a count over 43 variables: blocks of sqrt(43) = 7 variables, the last variable joining the
    // block before it, so 6 block counts; the count with a fixed counter is split the same way.
    // The optimum stays that of plain CP and of whole counts (lcg-split-count=0)
    java.util.Random rnd = new java.util.Random(11);
    int n = 43;
    for (int run = 0; run < 4; run++) {
      StringBuilder model = new StringBuilder();
      for (int j = 0; j < 6; j++) {
        model.append("var 0..2: y%d;%n".formatted(j));
      }
      for (int i = 0; i < n; i++) {
        model.append("var 0..2: x%d;%n".formatted(i));
      }
      model.append("var 0..%d: obj :: output_var;%n".formatted(n));
      // x(i) equals y(i mod 6) or y((i + 1) mod 6), so the search is small
      for (int i = 0; i < n; i++) {
        model.append("constraint int_le(x%d, y%d);%n".formatted(i, i % 6));
        model.append("constraint int_le(y%d, x%d);%n".formatted((i + run) % 6, i));
      }
      String xs =
          java.util.stream.IntStream.range(0, n)
              .mapToObj(i -> "x" + i)
              .collect(Collectors.joining(","));
      String reversed =
          java.util.stream.IntStream.range(0, n)
              .mapToObj(i -> "x" + (n - 1 - i))
              .collect(Collectors.joining(","));
      String ws =
          java.util.stream.IntStream.range(0, n)
              .mapToObj(i -> Integer.toString(rnd.nextInt(5) - 1))
              .collect(Collectors.joining(","));
      model.append("constraint int_lin_le([%s], [%s], %d);%n".formatted(ws, xs, 20 + 5 * run));
      model.append("constraint jacop_count([%s], 1, obj);%n".formatted(xs));
      // over the list in another order, so it is not merged with the first into CountValues
      model.append("constraint jacop_count([%s], 2, %d);%n".formatted(reversed, 7 + run));
      model.append(
          "solve :: int_search([y0,y1,y2,y3,y4,y5], input_order, indomain_min, complete) %s obj;%n"
              .formatted(run % 2 == 0 ? "maximize" : "minimize"));
      String cp = lastObjective(run(model.toString()));
      String[] whole =
          run(
              model.toString(),
              "--lcg",
              "--search-statistics",
              "--free-config",
              "lcg-split-count=0");
      String[] split = run(model.toString(), "--lcg", "--search-statistics");
      assertEquals(cp, lastObjective(whole), model.toString());
      assertEquals(cp, lastObjective(split), model.toString());
      if (!cp.startsWith("=====UNSAT")) {
        assertEquals(0, statistic(whole[0], "lcgSplitCounts"), whole[0]);
        assertEquals(12, statistic(split[0], "lcgSplitCounts"), split[0]);
      }
    }
  }

  @Test
  void lcgSplitsLongCountValuesIntoBlockCountValues() throws IOException {
    // CountValues over 43 variables: 6 blocks, as for one count, with a counter per block and
    // value (24 for 4 values); with 8 values the 48 block counters would outnumber the 43
    // variables, so the constraint stays whole. The optimum stays that of plain CP and of the
    // whole constraint (lcg-split-count-values=0)
    java.util.Random rnd = new java.util.Random(13);
    int n = 43;
    int checked = 0;
    for (int run = 0; run < 4; run++) {
      int values = run < 3 ? 4 : 8;
      StringBuilder model = new StringBuilder();
      for (int j = 0; j < 6; j++) {
        model.append("var 0..3: y%d;%n".formatted(j));
      }
      for (int i = 0; i < n; i++) {
        model.append("var 0..3: x%d;%n".formatted(i));
      }
      for (int v = 0; v < values; v++) {
        model.append("var 0..%d: c%d;%n".formatted(n, v));
      }
      model.append("var 0..%d: obj :: output_var;%n".formatted(n));
      for (int i = 0; i < n; i++) {
        model.append("constraint int_le(x%d, y%d);%n".formatted(i, i % 6));
        model.append("constraint int_le(y%d, x%d);%n".formatted((i + run) % 6, i));
      }
      String xs =
          java.util.stream.IntStream.range(0, n)
              .mapToObj(i -> "x" + i)
              .collect(Collectors.joining(","));
      String ws =
          java.util.stream.IntStream.range(0, n)
              .mapToObj(i -> Integer.toString(rnd.nextInt(5) - 1))
              .collect(Collectors.joining(","));
      String vs =
          java.util.stream.IntStream.range(0, values)
              .mapToObj(Integer::toString)
              .collect(Collectors.joining(","));
      String cs =
          java.util.stream.IntStream.range(0, values)
              .mapToObj(v -> "c" + v)
              .collect(Collectors.joining(","));
      model.append("constraint int_lin_le([%s], [%s], %d);%n".formatted(ws, xs, 60 + 10 * run));
      model.append("constraint jacop_count_values([%s], [%s], [%s]);%n".formatted(xs, vs, cs));
      model.append("constraint int_le(c2, %d);%n".formatted(10 + 3 * run));
      model.append("constraint int_le(c0, %d);%n".formatted(20 + run));
      model.append("constraint int_le(c1, %d);%n".formatted(15 + run));
      model.append("constraint int_lin_eq([1,-2,-1], [obj,c1,c0], 0);\n");
      model.append(
          "solve :: int_search([y0,y1,y2,y3,y4,y5], input_order, indomain_min, complete) %s obj;%n"
              .formatted(run % 2 == 0 ? "maximize" : "minimize"));
      String cp = lastObjective(run(model.toString()));
      String[] whole =
          run(
              model.toString(),
              "--lcg",
              "--search-statistics",
              "--verbose",
              "--free-config",
              "lcg-split-count-values=0");
      String[] split = run(model.toString(), "--lcg", "--search-statistics", "--verbose");
      assertEquals(cp, lastObjective(whole), model.toString());
      assertEquals(cp, lastObjective(split), model.toString());
      if (!cp.startsWith("=====UNSAT")) {
        assertEquals(0, statistic(whole[0], "lcgSplitCounts"), whole[0]);
        assertEquals(values == 4 ? 24 : 0, statistic(split[0], "lcgSplitCounts"), split[0]);
        checked++;
      }
    }
    assertTrue(checked >= 3, "models with a solution: " + checked);
  }

  @Test
  void lcgSplitCountValuesKeepsTheTotalOfItsCounters() throws IOException {
    // 43 variables over {0, 1} need counters summing to 43, more than 20 + 20: the whole
    // CountValues refutes it at the root; split into blocks, the sums of the block counters lost
    // that and the search took 7,604 nodes (XCSP 2025 RoadefPlaning2-2022-10: refuted in 3 s
    // whole, open after 240 s split)
    int n = 43;
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var 0..1: x%d;%n".formatted(i));
    }
    model.append("var 0..20: c0 :: output_var;\nvar 0..20: c1 :: output_var;\n");
    String xs =
        java.util.stream.IntStream.range(0, n)
            .mapToObj(i -> "x" + i)
            .collect(Collectors.joining(","));
    model.append("constraint jacop_count_values([%s], [0,1], [c0,c1]);%n".formatted(xs));
    model.append("solve satisfy;\n");
    String[] out = run(model.toString(), "--lcg", "--search-statistics", "-s");
    assertTrue(out[0].contains("=====UNSATISFIABLE====="), out[0]);
    assertFalse(out[0].contains("%%%mzn-stat: nodes="), out[0]);
  }

  private static double linearAtoms(String out) {
    java.util.regex.Matcher m =
        java.util.regex.Pattern.compile("%% lcg LinearInt: reasons=(\\d+) .*?avgAtoms=([0-9.]+)")
            .matcher(out);
    return m.find() && Long.parseLong(m.group(1)) > 0 ? Double.parseDouble(m.group(2)) : -1;
  }

  // the last obj = value or status line printed
  private static String lastObjective(String[] out) {
    List<String> lines =
        out[0]
            .lines()
            .filter(line -> line.startsWith("obj = ") || line.startsWith("====="))
            .toList();
    return lines.isEmpty() ? "" : lines.get(lines.size() - 1);
  }

  @Test
  void lcgStatisticsAfterTheShutdownHookStopsASearchBetweenRuns() throws Exception {
    // MiniZinc stops a run at its time limit with SIGTERM, and the shutdown hook prints the
    // statistics while LcgSolver may be between two runs of its search, holding no solution;
    // LcgSolver.value then threw IllegalStateException: no solution. The clauses on p need more
    // than 1024 decisions, so a run started past its deadline stops before it finds a solution.
    StringBuilder model = new StringBuilder("array [1..4000] of var bool: p;\n");
    model.append("var 0..1: i;\nvar 3..4: o :: output_var;\n");
    for (int i = 1; i < 4000; i++) {
      model.append("constraint bool_clause([p[%d], p[%d]], []);\n".formatted(i, i + 1));
    }
    model.append(
        "constraint bool2int(p[1], i);\nconstraint int_plus(i, 3, o);\nsolve minimize o;\n");
    Path fzn = tmp.resolve("hook.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8);
        java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
      System.setOut(capture);
      Parser parser = new Parser(input);
      parser.setOptions(new Options(new String[] {"--lcg", "-s", fzn.toString()}));
      parser.model();
      // a new run drops the solution, as each run of the search does; past its deadline it stops
      // at once without finding another
      parser.solver.lcg.sat().setDeadline(System.nanoTime());
      parser.solver.lcg.solve();
      parser.solver.printStatisticsIterrupt();
    } finally {
      System.setOut(originalOut);
    }
    String text = out.toString(StandardCharsets.UTF_8);
    assertTrue(text.contains("%%%mzn-stat: objective=3"), text);
  }

  @Test
  void lcgFreeSearchBranchesOnDefinedVariablesLast() throws IOException {
    // with -f, the activity of the variables chose the defined sum s and the objective as often as
    // the others; they follow from x, so the search now branches on x first and never needs them
    StringBuilder model =
        new StringBuilder("array [1..8] of var 0..3: x :: output_array([1..8]);\n");
    model.append("var 0..24: s :: output_var;\nvar 0..24: obj;\n");
    for (int i = 1; i < 8; i++) {
      model.append("constraint int_lin_le([-1, -1], [x[%d], x[%d]], -3);\n".formatted(i, i + 1));
      model.append("constraint int_ne(x[%d], x[%d]);\n".formatted(i, i + 1));
    }
    model.append(
        """
        constraint int_lin_eq([1, 1, 1, 1, 1, 1, 1, 1, -1], [x[1], x[2], x[3], x[4], x[5], x[6], \
        x[7], x[8], s], 0) :: defines_var(s);
        constraint int_lin_eq([2, -1, 1], [s, obj, x[1]], 0) :: defines_var(obj);
        solve minimize obj;
        """);
    String out =
        run(
            model.toString(),
            "--lcg",
            "-f",
            "--search-statistics",
            "--free-config",
            "lcg-branching=activity")[0];
    assertTrue(out.strip().contains("=========="), out);
    assertTrue(out.contains("%%%mzn-stat: lcgLateDecisions=0\n"), out);
    assertTrue(out.contains("%%%mzn-stat: objective="), out);
  }

  @Test
  void lcgFreeSearchReturnsToClausesAfterEachPruningOnSatisfactionModels() throws IOException {
    // lazy clause generation is under test: the model is not compiled to clauses
    ClausalOff.run(this::lcgFreeSearchReturnsToClausesAfterEachPruningOnSatisfactionModelsBody);
  }

  private void lcgFreeSearchReturnsToClausesAfterEachPruningOnSatisfactionModelsBody()
      throws IOException {
    // the full fixpoint of the store (#317) paid on optimisation models but not on satisfaction
    // models: nonogram non_fast_3 took 39 to 57 s instead of 4 to 6 s
    String model =
        """
        var 1..4: x :: output_var;
        var 1..4: y :: output_var;
        constraint int_lin_le([1,1], [x,y], 4);
        constraint int_ne(x, y);
        %s;
        """;
    String sat = run(model.formatted("solve satisfy"), "--lcg", "-f", "--search-statistics")[0];
    assertTrue(sat.contains("%%%mzn-stat: lcgFullFixpoint=false\n"), sat);
    String opt = run(model.formatted("solve maximize x"), "--lcg", "-f", "--search-statistics")[0];
    assertTrue(opt.contains("%%%mzn-stat: lcgFullFixpoint=true\n"), opt);
    assertTrue(opt.contains("x = 3;"), opt);
    // the annotation, followed without -f, keeps the full fixpoint
    String fixed =
        run(
            model.formatted("solve :: int_search([x,y],input_order,indomain_min,complete) satisfy"),
            "--lcg",
            "--search-statistics")[0];
    assertTrue(fixed.contains("%%%mzn-stat: lcgFullFixpoint=true\n"), fixed);
  }

  @Test
  void lcgFreeSearchBranchesOnBlockSumsLast() throws IOException {
    // --lcg splits a sum of 60 terms into block sums of about 8 terms: they follow from the terms,
    // as defined variables do, so free search branches on them last (develop-5.0 branched on them
    // like on the terms, celar SUB2 6x worse)
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 60; i++) {
      model.append("var 0..1: x%d;\n".formatted(i));
    }
    model.append("var 0..200: obj :: output_var;\n");
    String xs =
        java.util.stream.IntStream.range(0, 60)
            .mapToObj(i -> "x" + i)
            .collect(Collectors.joining(","));
    String ws =
        java.util.stream.IntStream.range(0, 60)
            .mapToObj(i -> Integer.toString(1 + i % 5))
            .collect(Collectors.joining(","));
    model.append(
        "constraint int_lin_eq([%s,-1], [%s,obj], 0) :: defines_var(obj);\n".formatted(ws, xs));
    model.append(
        "constraint int_lin_le([%s], [%s], -30);\n".formatted(ws.replaceAll("(\\d)", "-$1"), xs));
    model.append("solve minimize obj;\n");
    // without linear overlap factoring, which would make the two long sums one
    String out =
        withoutLinearOverlap(
            () ->
                run(
                    model.toString(),
                    "--lcg",
                    "-f",
                    "--search-statistics",
                    "--free-config",
                    "lcg-branching=activity")[0]);
    assertTrue(out.strip().contains("=========="), out);
    String late = out.substring(out.indexOf("lcgLateVariables=") + 17);
    // obj, the objective, and the block sums of the two long constraints
    assertTrue(Integer.parseInt(late.substring(0, late.indexOf('\n')).strip()) > 10, out);
  }

  private interface Run {
    String get() throws IOException;
  }

  private static String withoutLinearOverlap(Run run) throws IOException {
    System.setProperty("org.jacop.fz.linearOverlap", "false");
    try {
      return run.get();
    } finally {
      System.clearProperty("org.jacop.fz.linearOverlap");
    }
  }

  @Test
  void lcgSplitsTheObjectivesSum() throws IOException {
    // --lcg splits linear constraints of more than 40 terms into block sums, the objective's
    // definition too: kept whole, on-call-rostering 20s-200d took 25 to 54 s instead of 2 to 4 s
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 60; i++) {
      model.append("var 0..1: x%d;\n".formatted(i));
    }
    model.append("var 0..200: obj :: output_var;\n");
    String xs =
        java.util.stream.IntStream.range(0, 60)
            .mapToObj(i -> "x" + i)
            .collect(Collectors.joining(","));
    String ws =
        java.util.stream.IntStream.range(0, 60)
            .mapToObj(i -> Integer.toString(1 + i % 5))
            .collect(Collectors.joining(","));
    model.append(
        "constraint int_lin_eq([%s,-1], [%s,obj], 0) :: defines_var(obj);\n".formatted(ws, xs));
    model.append(
        "constraint int_lin_le([%s], [%s], -30);\n".formatted(ws.replaceAll("(\\d)", "-$1"), xs));
    model.append("solve minimize obj;\n");
    // without linear overlap factoring, which would make the two long sums one
    String out = withoutLinearOverlap(() -> run(model.toString(), "--lcg", "-f", "-debug")[0]);
    // two sums of block sums, the inequality's and the objective's equation
    long sumsOfBlocks =
        out.lines().filter(l -> l.matches("% LinearInt\\d+ : LinearInt\\( \\[ _.*")).count();
    assertEquals(2, sumsOfBlocks, out);
    assertTrue(out.contains("obj = 30;"), out);
  }

  @Test
  void lcgFreeSearchWithoutAnnotationStartsTasksBySetTimes() throws IOException {
    // a job shop without a search annotation: LCG free search branches on the task starts with set
    // times (dom/wdeg found a first makespan of 3803 against the optimum 784 on jobshop la17, and
    // branch and bound needed 273 solutions). The optimum must be the one depth-first search proves
    Random random = new Random(7);
    for (int trial = 0; trial < 5; trial++) {
      int jobs = 4;
      int machines = 3;
      int[][] duration = new int[jobs][machines];
      int[][] machine = new int[jobs][machines];
      int horizon = 0;
      for (int j = 0; j < jobs; j++) {
        List<Integer> order = new ArrayList<>(List.of(0, 1, 2));
        Collections.shuffle(order, random);
        for (int k = 0; k < machines; k++) {
          duration[j][k] = 1 + random.nextInt(6);
          machine[j][k] = order.get(k);
          horizon += duration[j][k];
        }
      }
      StringBuilder model = new StringBuilder();
      for (int j = 0; j < jobs; j++) {
        for (int k = 0; k < machines; k++) {
          model.append("var 0..%d: s%d_%d;\n".formatted(horizon, j, k));
        }
      }
      model.append("var 0..%d: obj :: output_var;\n".formatted(horizon));
      for (int j = 0; j < jobs; j++) {
        for (int k = 0; k < machines; k++) {
          String next = k + 1 < machines ? "s%d_%d".formatted(j, k + 1) : "obj";
          model.append(
              "constraint int_lin_le([1,-1], [s%d_%d,%s], %d);\n"
                  .formatted(j, k, next, -duration[j][k]));
        }
      }
      for (int m = 0; m < machines; m++) {
        List<String> starts = new ArrayList<>();
        List<String> durations = new ArrayList<>();
        for (int j = 0; j < jobs; j++) {
          for (int k = 0; k < machines; k++) {
            if (machine[j][k] == m) {
              starts.add("s%d_%d".formatted(j, k));
              durations.add(Integer.toString(duration[j][k]));
            }
          }
        }
        model.append(
            "constraint jacop_cumulative([%s], [%s], [%s], 1);\n"
                .formatted(
                    String.join(",", starts),
                    String.join(",", durations),
                    String.join(",", Collections.nCopies(starts.size(), "1"))));
      }
      model.append("solve minimize obj;\n");
      String lcg = run(model.toString(), "--lcg", "-f", "--search-statistics")[0];
      String dfs = run(model.toString(), "--search-statistics", "--default-search", "input")[0];
      assertTrue(lcg.contains("=========="), lcg);
      assertTrue(dfs.contains("=========="), dfs);
      assertEquals(lastObjective(dfs), lastObjective(lcg), lcg);
      assertEquals(jobs * machines, statistic(lcg, "lcgSetTimesStarts"), lcg);
    }
  }

  /**
   * Without a search annotation, the default search under --lcg branches in input order on a model
   * with more than 50,000 search variables: dom/wdeg scans all of them at every decision (XCSP3
   * AztecDiamond-200, 160,000 cells, had no solution in 60 s and has one in about a second).
   */
  @Test
  void lcgDefaultSearchOnManyVariablesIsInInputOrder() throws Exception {
    int n = 50_001;
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var bool: b").append(i).append(" :: output_var;\n");
    }
    for (int i = 0; i + 1 < n; i++) {
      model
          .append("constraint bool_clause([b")
          .append(i)
          .append(", b")
          .append(i + 1)
          .append("], []);\n");
    }
    model.append("solve satisfy;\n");
    // clauses alone would go to JaSAT without lazy clause generation (PureClauseModel)
    System.setProperty("org.jacop.fz.pureClauses", "false");
    String out;
    try {
      out = run(model.toString(), "--lcg", "--search-statistics")[0];
    } finally {
      System.clearProperty("org.jacop.fz.pureClauses");
    }
    assertTrue(out.contains("----------"), out.substring(Math.max(0, out.length() - 2000)));
    assertEquals(n, statistic(out, "lcgInputOrder"));
  }

  private static String lastObjective(String out) {
    int at = out.lastIndexOf("obj = ");
    assertTrue(at >= 0, out);
    return out.substring(at, out.indexOf(';', at));
  }

  private static long statistic(String out, String name) {
    String key = "%%%mzn-stat: " + name + "=";
    int at = out.indexOf(key);
    assertTrue(at >= 0, out);
    String rest = out.substring(at + key.length());
    return Long.parseLong(rest.substring(0, rest.indexOf('\n')).strip());
  }

  @Test
  void lcgFreeSearchKeepsDefinedBooleansOutOfTheLateTier() throws IOException {
    // a defined 0/1 variable is the truth of a reified constraint, a literal to branch on: on
    // skill-allocation 5d_1, where all but 126 of 12,851 variables are such reifications, the late
    // tier left activity the 126 alone and found no proof in 30 s instead of 5 s. Here b1, b2, c
    // and y are defined 0/1 variables; obj alone is late
    String model =
        """
        array [1..4] of var 1..4: x :: output_array([1..4]);
        var bool: b1;
        var bool: b2;
        var bool: b3;
        var bool: c;
        var 0..1: y;
        var 0..4: obj :: output_var;
        constraint int_eq_reif(x[1], 1, b1) :: defines_var(b1);
        constraint int_le_reif(x[2], 2, b2) :: defines_var(b2);
        constraint int_eq_reif(x[3], 3, b3) :: defines_var(b3);
        constraint array_bool_and([b1, b2], c) :: defines_var(c);
        constraint bool2int(b3, y) :: defines_var(y);
        constraint jacop_alldiff(x);
        constraint int_lin_eq([1, 1, 1, -1], [x[1], x[2], y, obj], 0) :: defines_var(obj);
        constraint bool_clause([c], []);
        solve minimize obj;
        """;
    String out =
        run(model, "--lcg", "-f", "--search-statistics", "--free-config", "lcg-branching=activity")[
            0];
    assertTrue(out.strip().contains("=========="), out);
    assertTrue(out.contains("%%%mzn-stat: objective=3\n"), out);
    assertTrue(out.contains("%%%mzn-stat: lcgLateVariables=1\n"), out);
  }

  @Test
  void lcgImpliedEqualityKeepsTheBoundsOfALargeDomain() throws IOException {
    // liner-sf-repositioning fm3_5: int_eq_imp between a variable of a million values and one of
    // four copied the holes of the small domain into the large one once b held, a != atom with its
    // own literals for each of a million values, until the heap ran out
    String model =
        """
        var 1..1000000: x :: output_var;
        var {250000, 500000, 750000, 1000000}: y;
        var bool: b;
        var 0..3000000: cost :: output_var;
        constraint int_eq_imp(x, y, b);
        constraint int_lin_eq([1, -1000000, -1], [x, b, cost], -1000000);
        solve minimize cost;
        """;
    String out = run(model, "--lcg", "--search-statistics")[0];
    String last = out.substring(out.lastIndexOf("x = "));
    assertTrue(last.startsWith("x = 250000;"), out);
    // literals created only to push a bound are released on backtrack: count the live ones
    assertTrue(stat(out, "lcgAtomLiterals") - stat(out, "lcgLiteralsReleased") < 1000, out);
  }

  private static long stat(String out, String name) {
    String from = out.substring(out.indexOf("%%%mzn-stat: " + name + "=") + name.length() + 14);
    return Long.parseLong(from.substring(0, from.indexOf('\n')).strip());
  }

  @Test
  void lcgFreeSearchWithoutAnnotationAlternatesWithDomWdeg() throws IOException {
    // cutstock without a search annotation: --lcg -f branched on activity alone and found no
    // solution in 60 s on type04_TEST9, where dom/wdeg finds one; its runs now alternate with
    // dom/wdeg on the default search variables, as they alternate with an annotation (under
    // lcg-branching=activity, the branching this test is about)
    int[] length = {45, 36, 31, 14};
    int[] demand = {3, 4, 5, 6};
    int pieces = 12;
    StringBuilder model = new StringBuilder();
    StringBuilder used = new StringBuilder();
    for (int k = 1; k <= pieces; k++) {
      model.append("var 0..1: p%d;\n".formatted(k));
      used.append("p%d, ".formatted(k));
      for (int i = 1; i <= length.length; i++) {
        model.append("var 0..6: q%d_%d;\n".formatted(k, i));
      }
    }
    model.append("var 0..%d: used :: output_var;\n".formatted(pieces));
    for (int k = 1; k <= pieces; k++) {
      StringBuilder vars = new StringBuilder();
      StringBuilder weights = new StringBuilder();
      for (int i = 1; i <= length.length; i++) {
        vars.append("q%d_%d, ".formatted(k, i));
        weights.append(length[i - 1]).append(", ");
      }
      model.append("constraint int_lin_le([%s-100], [%sp%d], 0);\n".formatted(weights, vars, k));
    }
    for (int i = 1; i <= length.length; i++) {
      StringBuilder vars = new StringBuilder();
      for (int k = 1; k <= pieces; k++) {
        vars.append(k == 1 ? "" : ", ").append("q%d_%d".formatted(k, i));
      }
      model.append(
          "constraint int_lin_le([%s], [%s], %d);\n"
              .formatted("-1, ".repeat(pieces - 1) + "-1", vars, -demand[i - 1]));
    }
    model.append(
        "constraint int_lin_eq([%s-1], [%sused], 0);\n".formatted("1, ".repeat(pieces), used));
    model.append("solve minimize used;\n");
    // proving that six pieces are optimal takes long among the symmetric pieces
    String out =
        run(
            model.toString(),
            "--lcg",
            "-f",
            "--search-statistics",
            "-t",
            "1000",
            "--free-config",
            "lcg-branching=activity,fixed-first=0")[0];
    Matcher u = Pattern.compile("used = (\\d+);").matcher(out);
    assertTrue(u.find() && Integer.parseInt(u.group(1)) >= 6, out);
    Matcher m = Pattern.compile("lcgAnnotationDecisions=(\\d+)").matcher(out);
    assertTrue(m.find() && Long.parseLong(m.group(1)) > 0, out);
  }

  @Test
  void lcgReportsUnsatisfiable() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        var bool: a;
        constraint bool_clause([a], []);
        constraint int_eq_reif(x, y, a);
        constraint int_ne(x, y);
        solve satisfy;
        """;
    String out = run(model, "--lcg")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void lcgTimeOutIsNotReportedComplete() throws IOException {
    // 13 pigeons in 12 holes, as clauses, is far beyond 100 ms of LCG: resolution proofs of the
    // pigeonhole principle are exponential, and no global constraint is detected in clauses (the
    // disequalities of the first version became an alldifferent, whose Hall set explanations
    // prove it at once); an interrupted LCG search printed ========== or =====UNSATISFIABLE=====
    // on the sequence-search path.
    StringBuilder model =
        new StringBuilder("array [1..156] of var bool: p :: output_array([1..13, 1..12]);\n");
    for (int i = 0; i < 13; i++) {
      StringBuilder holes = new StringBuilder();
      for (int k = 0; k < 12; k++) {
        holes.append(k == 0 ? "" : ", ").append("p[%d]".formatted(i * 12 + k + 1));
      }
      model.append("constraint bool_clause([%s], []);\n".formatted(holes));
    }
    for (int k = 0; k < 12; k++) {
      for (int i = 0; i < 13; i++) {
        for (int j = i + 1; j < 13; j++) {
          model.append(
              "constraint bool_clause([], [p[%d], p[%d]]);\n"
                  .formatted(i * 12 + k + 1, j * 12 + k + 1));
        }
      }
    }
    model.append("solve satisfy;\n");
    // the disequalities would become an all-different, with which LCG may prove at once that the
    // pigeons do not fit
    System.setProperty("org.jacop.fz.alldifferent", "false");
    try {
      // without the linear relaxation: the root clause refutation refutes it at once from the
      // cliques of the pair clauses
      String out = run(model.toString(), "--lcg", "--lp", "off", "-t", "100")[0];
      assertTrue(!out.contains("==========") && !out.contains("UNSATISFIABLE"), out);
      assertTrue(out.contains("=====UNKNOWN=====") || out.contains("TIME-OUT"), out);
    } finally {
      System.clearProperty("org.jacop.fz.alldifferent");
    }
  }

  @Test
  void lcgFallsBackToSearchForFloatModels() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 0.0..3.0: f :: output_var;
        constraint int_le(2, x);
        constraint float_le(1.5, f);
        solve satisfy;
        """;
    String out = run(model, "--lcg")[0];
    assertTrue(out.contains("--lcg ignored"), out);
    assertTrue(out.contains("x = 2;"), out);
  }

  @Test
  void lcgAskedForBuildsFloatModelsAsWithoutIt() throws IOException {
    // --lcg turned the Boolean constraints into clauses and then solved the float model by search,
    // so it was a different model from the one solved without --lcg: 2 propagators instead of 3
    String model =
        """
        var 0.0..2.0: f:: output_var;
        var bool: a:: output_var;
        var bool: b:: output_var;
        var bool: c:: output_var;
        constraint bool_xor(a,b,true);
        constraint bool_clause([a,c],[b]);
        constraint float_lin_le([1.0],[f],1.5);
        solve maximize f;
        """;
    String lcg = System.clearProperty("jacop.lcg");
    try {
      String with = run(model, "--lcg", "-s", "--precision", "0.5")[0];
      String without = run(model, "--lcg", "off", "-s", "--precision", "0.5")[0];
      assertTrue(with.contains("%% --lcg ignored: the model has float variables"), with);
      for (String stat : new String[] {"propagators=", "nodes=", "propagations="}) {
        assertEquals(statLine(without, stat), statLine(with, stat), with);
      }
    } finally {
      restoreProperty("jacop.lcg", lcg);
    }
  }

  @Test
  void freeSearchKeepsThePrecisionOfFloatSearch() throws IOException {
    // golden_search: -f dropped the annotation's precision 0.001, so each better solution was a
    // few ulps better than the last; after 15 s it was at z = -17.08, far from the optimum -1
    String model =
        """
        array [1..3] of float: c = [1.0,-1.0,1.0];
        var -1.0..3.0: x:: output_var;
        var float: z:: output_var:: is_defined_var;
        var float: e ::var_is_introduced ;
        constraint float_exp(x,e);
        constraint float_lin_eq(c,[z,x,e],0.0):: defines_var(z);
        solve :: float_search([x],0.001,input_order,indomain_split,complete) maximize z;
        """;
    String out =
        assertTimeoutPreemptively(Duration.ofSeconds(60), () -> run(model, "-f", "-t", "15000")[0]);
    assertTrue(out.contains("=========="), out);
    Matcher m = Pattern.compile("(?m)^z = (\\S+);").matcher(out);
    double z = Double.NaN;
    while (m.find()) {
      z = Double.parseDouble(m.group(1));
    }
    assertEquals(-1.0, z, 0.01, out);
  }

  private static String statLine(String out, String stat) {
    return out.lines().filter(l -> l.contains("mzn-stat: " + stat)).findFirst().orElse(null);
  }

  @Test
  void lcgSolvesSetModels() throws IOException {
    String model =
        """
        var set of 1..4: s :: output_var;
        var 0..4: k;
        var bool: b2;
        var bool: b3;
        constraint set_card(s, k);
        constraint int_le(2, k);
        constraint set_in_reif(2, s, b2);
        constraint set_in_reif(3, s, b3);
        constraint bool_clause([], [b2, b3]);
        solve :: set_search([s], input_order, indomain_min, complete) satisfy;
        """;
    String out = run(model, "--lcg", "-s")[0];
    assertTrue(!out.contains("--lcg ignored"), out);
    assertTrue(out.contains("----------"), out);
    // the annotation's decisions on the set are followed, as without --lcg: 1 and 2 are put in s,
    // which leaves 3 out, then 4
    assertTrue(out.contains("s = {1, 2, 4};"), out);
    assertTrue(!out.contains("lcgAnnotationDecisions=0"), out);
  }

  /**
   * Random models over set variables (union, intersection, difference, subset, cardinality, element
   * and membership) with a weighted objective over the membership of their elements: the optimum
   * under --lcg, with every explanation checked, is the one of the search without it. The mirror of
   * a set variable once skipped a membership already fixed the other way, which lost solutions.
   */
  @Test
  void lcgOnSetModelsFindsTheOptimum() throws IOException {
    System.setProperty("jacop.lcg.check", "true");
    try {
      for (int seed = 1; seed <= 60; seed++) {
        String model = randomSetModel(new Random(seed));
        String expected = objective(run(model)[0]);
        String lcg = objective(run(model, "--lcg", "-f")[0]);
        assertEquals(expected, lcg, "seed " + seed + "\n" + model);
      }
    } finally {
      System.clearProperty("jacop.lcg.check");
    }
  }

  /**
   * Random weighted constraint networks over binary tables, as spot5: the cost of each variable is
   * paid when it takes the value 0. The clique rows of the tables enter the linear relaxation, and
   * the optimum, with every explanation checked under --lcg, is the one of an enumeration.
   */
  @Test
  void tableCliquesKeepTheOptimumOfBinaryTables() throws IOException {
    System.setProperty("jacop.lcg.check", "true");
    try {
      int withRows = 0;
      for (int seed = 1; seed <= 40; seed++) {
        Random r = new Random(seed);
        int n = 6;
        int[] w = new int[n];
        List<int[]> pairs = new ArrayList<>();
        List<boolean[][]> allowed = new ArrayList<>();
        StringBuilder m = new StringBuilder();
        for (int i = 0; i < n; i++) {
          w[i] = 1 + r.nextInt(20);
          m.append(
              "var 0..3: p%d :: output_var;\nvar bool: b%d;\nvar 0..1: c%d;\n".formatted(i, i, i));
        }
        m.append("var 0..1000: obj :: output_var;\n");
        for (int t = 0; t < 9; t++) {
          int i = r.nextInt(n);
          int j = r.nextInt(n);
          if (i == j) {
            continue;
          }
          boolean[][] ok = new boolean[4][4];
          StringBuilder tuples = new StringBuilder();
          for (int a = 0; a < 4; a++) {
            for (int b = 0; b < 4; b++) {
              ok[a][b] = a == 0 || b == 0 || r.nextInt(3) == 0;
              if (ok[a][b]) {
                tuples.append(tuples.isEmpty() ? "" : ", ").append(a).append(", ").append(b);
              }
            }
          }
          pairs.add(new int[] {i, j});
          allowed.add(ok);
          m.append("constraint jacop_table_int([p%d, p%d], [%s]);\n".formatted(i, j, tuples));
        }
        StringBuilder ws = new StringBuilder("1");
        StringBuilder cs = new StringBuilder("obj");
        for (int i = 0; i < n; i++) {
          m.append(
              "constraint int_eq_reif(p%d, 0, b%d);\nconstraint bool2int(b%d, c%d);\n"
                  .formatted(i, i, i, i));
          ws.append(", -").append(w[i]);
          cs.append(", c").append(i);
        }
        m.append("constraint int_lin_eq([%s], [%s], 0);\nsolve minimize obj;\n".formatted(ws, cs));
        int best = Integer.MAX_VALUE;
        for (int code = 0; code < 1 << 2 * n; code++) {
          int[] p = new int[n];
          int cost = 0;
          for (int i = 0; i < n; i++) {
            p[i] = code >> 2 * i & 3;
            cost += p[i] == 0 ? w[i] : 0;
          }
          boolean feasible = true;
          for (int t = 0; t < pairs.size() && feasible; t++) {
            feasible = allowed.get(t)[p[pairs.get(t)[0]]][p[pairs.get(t)[1]]];
          }
          if (feasible) {
            best = Math.min(best, cost);
          }
        }
        for (String[] options :
            List.of(
                new String[] {"--search-statistics"}, new String[] {"-f", "--search-statistics"})) {
          String out = run(m.toString(), options)[0];
          assertEquals("obj = " + best + ";", objective(out), "seed " + seed + "\n" + m);
          withRows += out.contains("lpTableCliques=0") || !out.contains("lpTableCliques=") ? 0 : 1;
        }
      }
      assertTrue(withRows > 20, "clique rows in " + withRows + " runs");
    } finally {
      System.clearProperty("jacop.lcg.check");
    }
  }

  /**
   * Every infeasible relaxation fails its node: the Farkas multipliers of the simplex carry
   * round-off far below the multipliers of the proof, and rounding them at a scale of 2^24 lost the
   * proof on most infeasible relaxations of spot5 2014-42 (2,556 of 4,063).
   */
  @Test
  void anInfeasibleRelaxationFailsItsNode() throws IOException {
    long infeasible = 0;
    for (int seed = 1; seed <= 3; seed++) {
      String model = weightedTables(new Random(seed), 40, 160);
      String out =
          run(model, "-f", "--lp", "sparse", "--search-statistics", "--free-config", "lcg-core=0")[
              0];
      assertEquals(stat(out, "lpInfeasible"), stat(out, "lpFailures"), "seed " + seed + "\n" + out);
      infeasible += stat(out, "lpInfeasible");
    }
    assertTrue(infeasible > 0, "infeasible relaxations: " + infeasible);
  }

  // n variables over 0..3 and t random binary tables that allow every pair with a 0; the cost of a
  // variable, small or in thousands as in spot5, is paid when it is 0
  private static String weightedTables(Random r, int n, int t) {
    int[] costs = {1, 2, 3, 1000, 2000, 3000, 5000};
    StringBuilder m = new StringBuilder();
    StringBuilder ws = new StringBuilder("1");
    StringBuilder cs = new StringBuilder("obj");
    for (int i = 0; i < n; i++) {
      m.append("var 0..3: p%d :: output_var;\nvar bool: b%d;\nvar 0..1: c%d;\n".formatted(i, i, i));
      ws.append(", -").append(costs[r.nextInt(costs.length)]);
      cs.append(", c").append(i);
    }
    m.append("var 0..1000000: obj :: output_var;\n");
    for (int k = 0; k < t; k++) {
      int i = r.nextInt(n);
      int j = r.nextInt(n);
      if (i == j) {
        continue;
      }
      StringBuilder tuples = new StringBuilder();
      for (int a = 0; a < 4; a++) {
        for (int b = 0; b < 4; b++) {
          if (a == 0 || b == 0 || r.nextInt(3) == 0) {
            tuples.append(tuples.isEmpty() ? "" : ", ").append(a).append(", ").append(b);
          }
        }
      }
      m.append("constraint jacop_table_int([p%d, p%d], [%s]);\n".formatted(i, j, tuples));
    }
    for (int i = 0; i < n; i++) {
      m.append(
          "constraint int_eq_reif(p%d, 0, b%d);\nconstraint bool2int(b%d, c%d);\n"
              .formatted(i, i, i, i));
    }
    m.append("constraint int_lin_eq([%s], [%s], 0);\nsolve minimize obj;\n".formatted(ws, cs));
    return m.toString();
  }

  private static String objective(String out) {
    return out.lines()
        .filter(l -> l.startsWith("obj = ") || l.contains("UNSATISFIABLE"))
        .reduce((a, b) -> b)
        .orElse(out);
  }

  private static String randomSetModel(Random r) {
    int sets = 3 + r.nextInt(4);
    StringBuilder vars = new StringBuilder();
    StringBuilder constraints = new StringBuilder();
    for (int i = 0; i < sets; i++) {
      vars.append("var set of 1..5: s%d;\n".formatted(i));
    }
    int extra = 0;
    for (int n = 2 + r.nextInt(5); n > 0; n--) {
      int a = r.nextInt(sets);
      int b = (a + 1 + r.nextInt(sets - 1)) % sets;
      int c = r.nextInt(sets);
      while (c == a || c == b) {
        c = r.nextInt(sets);
      }
      switch (r.nextInt(9)) {
        case 0 -> constraints.append("constraint set_union(s%d, s%d, s%d);\n".formatted(a, b, c));
        case 1 ->
            constraints.append("constraint set_intersect(s%d, s%d, s%d);\n".formatted(a, b, c));
        case 2 -> constraints.append("constraint set_diff(s%d, s%d, s%d);\n".formatted(a, b, c));
        case 3 -> constraints.append("constraint set_subset(s%d, s%d);\n".formatted(a, b));
        case 7 -> constraints.append("constraint set_le(s%d, s%d);\n".formatted(a, b));
        case 8 -> constraints.append("constraint set_lt(s%d, s%d);\n".formatted(a, b));
        case 4 -> {
          vars.append("var 0..5: k%d;\n".formatted(extra));
          constraints.append("constraint set_card(s%d, k%d);\n".formatted(a, extra));
          constraints.append("constraint int_le(%d, k%d);\n".formatted(r.nextInt(4), extra++));
        }
        case 5 -> {
          StringBuilder values = new StringBuilder();
          for (int j = 0; j < 3; j++) {
            Set<Integer> value = new TreeSet<>();
            for (int e = 1; e <= 5; e++) {
              if (r.nextInt(3) == 0) {
                value.add(e);
              }
            }
            values.append(j == 0 ? "{" : ", {");
            values.append(value.stream().map(String::valueOf).collect(Collectors.joining(",")));
            values.append('}');
          }
          vars.append("var 1..3: x%d;\n".formatted(extra));
          constraints.append(
              "constraint array_set_element(x%d, [%s], s%d);\n".formatted(extra++, values, a));
        }
        default -> {
          vars.append("var 1..5: x%d;\n".formatted(extra));
          constraints.append("constraint set_in(x%d, s%d);\n".formatted(extra++, a));
        }
      }
    }
    StringJoiner weights = new StringJoiner(",");
    StringJoiner terms = new StringJoiner(",");
    for (int i = 0; i < sets; i++) {
      for (int e = 1; e <= 5; e++) {
        vars.append("var bool: b%d_%d;\nvar 0..1: i%d_%d;\n".formatted(i, e, i, e));
        constraints.append("constraint set_in_reif(%d, s%d, b%d_%d);\n".formatted(e, i, i, e));
        constraints.append("constraint bool2int(b%d_%d, i%d_%d);\n".formatted(i, e, i, e));
        weights.add(String.valueOf(r.nextInt(11) - 5));
        terms.add("i%d_%d".formatted(i, e));
      }
    }
    vars.append("var -1000..1000: obj :: output_var;\n");
    constraints.append("constraint int_lin_eq([%s,-1], [%s,obj], 0);\n".formatted(weights, terms));
    return vars + constraints.toString() + "solve minimize obj;\n";
  }

  @Test
  void lcgIsOnByDefault() {
    // the test suites run with -Djacop.lcg=off; fzn-jacop runs without it
    String lcg = System.clearProperty("jacop.lcg");
    try {
      Options defaults = new Options(new String[] {"-s", "model.fzn"});
      assertTrue(defaults.lcg());
      assertTrue(new Options(new String[] {"-f", "model.fzn"}).lcg());

      assertFalse(new Options(new String[] {"--lcg", "off", "model.fzn"}).lcg());
      assertTrue(new Options(new String[] {"--lcg", "model.fzn"}).lcg());
      assertTrue(new Options(new String[] {"--lcg", "on", "-f", "model.fzn"}).lcg());
      // -sat is CP with a SAT solver for the Boolean constraints, not LCG, unless --lcg is given
      assertFalse(new Options(new String[] {"-sat", "model.fzn"}).lcg());
      assertTrue(new Options(new String[] {"-sat", "--lcg", "model.fzn"}).lcg());

      // a model loaded for the API keeps its constraints in the loaded store
      Options loaded = new Options(new String[] {"model.fzn"});
      loaded.doNotRunSearch();
      assertFalse(loaded.lcg());
      Options asked = new Options(new String[] {"--lcg", "model.fzn"});
      asked.doNotRunSearch();
      assertTrue(asked.lcg());
    } finally {
      restoreProperty("jacop.lcg", lcg);
    }
  }

  @Test
  void symmetryIsBrokenByDefaultWithoutPresolve() {
    // the test suites run with -Djacop.symmetry=presolve; fzn-jacop runs without it
    String symmetry = System.clearProperty("jacop.symmetry");
    try {
      assertTrue(new Options(new String[] {"model.fzn"}).symmetry());
      assertTrue(new Options(new String[] {"--presolve", "on", "model.fzn"}).symmetry());
      assertFalse(new Options(new String[] {"--symmetry", "off", "model.fzn"}).symmetry());

      // a model loaded for the API keeps the constraints of the model only
      Options loaded = new Options(new String[] {"model.fzn"});
      loaded.doNotRunSearch();
      assertFalse(loaded.symmetry());
      Options asked = new Options(new String[] {"--symmetry", "on", "model.fzn"});
      asked.doNotRunSearch();
      assertTrue(asked.symmetry());

      System.setProperty("jacop.symmetry", "presolve");
      assertFalse(new Options(new String[] {"model.fzn"}).symmetry());
      assertTrue(new Options(new String[] {"--presolve", "on", "model.fzn"}).symmetry());
      assertTrue(new Options(new String[] {"--symmetry", "on", "model.fzn"}).symmetry());
    } finally {
      restoreProperty("jacop.symmetry", symmetry);
    }
  }

  @Test
  void defaultLcgIsLeftOutForFloatModelsAndEnumeratesAllSolutionsOfSatisfactionProblems()
      throws IOException {
    // LCG on by default must not change how a model it cannot solve is solved: no "--lcg ignored"
    // message, and the Boolean constraints are not turned into clauses
    String floats =
        """
        var 0.0..2.0: f:: output_var;
        var bool: a:: output_var;
        var bool: b:: output_var;
        constraint bool_xor(a,b,true);
        constraint float_lin_le([1.0],[f],1.5);
        solve maximize f;
        """;
    String sat =
        """
        var bool: a:: output_var;
        var bool: b:: output_var;
        constraint bool_xor(a,b,true);
        solve satisfy;
        """;
    String lcg = System.clearProperty("jacop.lcg");
    try {
      String[] out = run(floats, "--precision", "0.5");
      assertFalse(out[0].contains("--lcg ignored"), out[0]);
      assertTrue(out[0].contains("=========="), out[0]);
      out = run(sat, "-a");
      assertFalse(out[0].contains("--lcg ignored"), out[0]);
      assertEquals(2, out[0].split("----------", -1).length - 1, out[0]);
      // asked for, LCG enumerates the solutions with blocking clauses
      out = run(sat, "-a", "--lcg");
      assertFalse(out[0].contains("--lcg ignored"), out[0]);
      assertEquals(2, out[0].split("----------", -1).length - 1, out[0]);
      assertTrue(out[0].contains("=========="), out[0]);
    } finally {
      restoreProperty("jacop.lcg", lcg);
    }
  }

  private static void restoreProperty(String name, String value) {
    if (value == null) {
      System.clearProperty(name);
    } else {
      System.setProperty(name, value);
    }
  }

  private String[] run(String model, String... options) throws IOException {
    Path fzn = tmp.resolve("run.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String[] args = Arrays.copyOf(options, options.length + 1);
    args[options.length] = fzn.toString();
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    ByteArrayOutputStream err = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    PrintStream originalErr = System.err;
    try (PrintStream captureOut = new PrintStream(out, true, StandardCharsets.UTF_8);
        PrintStream captureErr = new PrintStream(err, true, StandardCharsets.UTF_8)) {
      System.setOut(captureOut);
      System.setErr(captureErr);
      lastStatus = new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
      System.setErr(originalErr);
    }
    // IO.println ends lines with the platform separator ("\r\n" on Windows); the checks expect "\n"
    String[] result = {
      out.toString(StandardCharsets.UTF_8).replace("\r\n", "\n"),
      err.toString(StandardCharsets.UTF_8).replace("\r\n", "\n")
    };
    checkUnderDefaults(model, fzn, options, result[0]);
    return result;
  }

  // Every model of run() is solved a second time with the defaults of fzn-jacop, which the build
  // switches off for the expected outputs (LCG, symmetry breaking without presolve, the LP probe,
  // the symmetry budget: see the parent pom), and the answer must agree: satisfiable or not, and
  // the optimum. Runs that choose their engine or limit the search themselves are left out.
  // -Dfz.defaults.check=false skips it, -Dfz.defaults.every=N checks every N-th run only.
  private static final boolean DEFAULTS_CHECK =
      !"false".equals(System.getProperty("fz.defaults.check"));

  private static final int DEFAULTS_EVERY = Math.max(1, Integer.getInteger("fz.defaults.every", 1));

  // the options of a run that is compared with its run under the defaults
  private static final Set<String> NEUTRAL_OPTIONS = Set.of("-a", "-s", "-statistics", "-v");

  private static final Pattern OBJECTIVE =
      Pattern.compile("solve[^;]*\\b(?:minimize|maximize)\\s+([A-Za-z_][A-Za-z0-9_]*)\\s*;");

  private static int defaultsRuns;

  private void checkUnderDefaults(String model, Path fzn, String[] options, String out)
      throws IOException {
    if (!DEFAULTS_CHECK
        || !NEUTRAL_OPTIONS.containsAll(Arrays.asList(options))
        || !model.contains("solve")
        || defaultsRuns++ % DEFAULTS_EVERY != 0) {
      return;
    }
    Matcher objective = OBJECTIVE.matcher(model);
    String cost = objective.find() ? objective.group(1) : null;
    String expected = answer(out, cost);
    if (expected == null) {
      return;
    }
    String[] args = new String[options.length + 3];
    System.arraycopy(options, 0, args, 0, options.length);
    args[options.length] = "-t";
    args[options.length + 1] = "5000";
    args[options.length + 2] = fzn.toString();
    String[] names = {
      "jacop.lcg", "jacop.symmetry", "org.jacop.fz.symmetryTime", "org.jacop.fz.lpProbe"
    };
    String[] saved = new String[names.length];
    for (int i = 0; i < names.length; i++) {
      saved[i] = System.getProperty(names[i]);
      System.clearProperty(names[i]);
    }
    int status = lastStatus;
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    PrintStream originalErr = System.err;
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      System.setErr(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
      System.setErr(originalErr);
      for (int i = 0; i < names.length; i++) {
        restoreProperty(names[i], saved[i]);
      }
      lastStatus = status;
    }
    String defaults = buffer.toString(StandardCharsets.UTF_8).replace("\r\n", "\n");
    String got = answer(defaults, cost);
    // a run under the defaults that reached its time limit decides nothing
    if (got != null || defaults.contains("=====UNSATISFIABLE=====")) {
      assertEquals(
          expected,
          got,
          "under the defaults of fzn-jacop "
              + Arrays.toString(options)
              + "\n"
              + model
              + "\n--- test configuration:\n"
              + out
              + "\n--- defaults:\n"
              + defaults);
    }
  }

  // UNSAT, SAT, or the optimum of an output objective; null when the run decided nothing
  private static String answer(String out, String cost) {
    if (out.contains("=====UNKNOWN=====") || out.contains("%% Error")) {
      return null;
    }
    if (out.contains("=====UNSATISFIABLE=====")) {
      return out.contains("----------") ? null : "UNSAT";
    }
    if (!out.contains("----------")) {
      return null;
    }
    if (cost == null) {
      return "SAT";
    }
    if (!out.contains("==========")) {
      return null;
    }
    Matcher m = Pattern.compile("(?m)^" + Pattern.quote(cost) + " = (-?\\d+);$").matcher(out);
    String value = null;
    while (m.find()) {
      value = m.group(1);
    }
    return value == null ? "OPT" : "OPT " + value;
  }

  private Set<String> solveAll(String model) throws IOException {
    return new TreeSet<>(solveAllInOrder(model));
  }

  private List<String> solveAllInOrder(String model, String... options) throws IOException {
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      List<String> args = new ArrayList<>(List.of("-a"));
      args.addAll(Arrays.asList(options));
      args.add(fzn.toString());
      new Fz2jacop().callMain(args.toArray(new String[0]));
    } finally {
      System.setOut(originalOut);
    }
    return Arrays.stream(buffer.toString(StandardCharsets.UTF_8).split("----------"))
        .map(
            s ->
                String.join(
                    " ",
                    Arrays.stream(s.strip().split("\\R"))
                        .filter(line -> !line.startsWith("%"))
                        .collect(Collectors.toCollection(TreeSet::new))))
        .filter(s -> !s.isEmpty() && !s.startsWith("=========="))
        .toList();
  }

  /**
   * Three difference constraints in a cycle over wide domains: posting them propagates until the
   * bounds have crept across the whole domain, which took 27 s with -t 2000, as prop_stress (2009)
   * never left the parser. A command-line run ends a second after its time-out, with UNKNOWN.
   */
  @Test
  void commandLineRunEndsAtItsTimeOutWhilePosting() throws IOException, InterruptedException {
    // coefficients 2 and -2, so that DifferenceBoundsDetector leaves the creeping cycle alone
    Path fzn = tmp.resolve("creep.fzn");
    Files.writeString(
        fzn,
        """
        var -500000000..500000000: x:: output_var;
        var -500000000..500000000: y:: output_var;
        var -500000000..500000000: z:: output_var;
        constraint int_lin_le([2,-2],[x,y],-1);
        constraint int_lin_le([2,-2],[y,z],-1);
        constraint int_lin_le([2,-2],[z,x],-1);
        solve satisfy;
        """);
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.Fz2jacop",
            "-t",
            "1000",
            fzn.toString());
    pb.redirectErrorStream(true);
    long start = System.nanoTime();
    Process p = pb.start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    boolean ended = p.waitFor(60, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    long millis = (System.nanoTime() - start) / 1_000_000;
    assertTrue(ended, out);
    assertTrue(out.contains("=====UNKNOWN====="), out);
    assertTrue(out.contains("%% =====TIME-OUT====="), out);
    // the time-out, the grace of a second, and the start of a JVM
    assertTrue(millis < 15_000, "ended after " + millis + " ms");
  }

  /**
   * The LCG copies that bound the objective of a block (ObjectiveBlockBound) set their deadline in
   * nanoseconds of the wall clock, which the virtual clock of the benchmarks (work done since the
   * start) never reaches: tppv circ20fnonbal ran past 300 s with -t 240000, and circ20inonbal took
   * 35 s with -t 5000. The deadline now reads the solver's own clock.
   */
  @Test
  void blockBoundCopiesEndUnderTheVirtualClock() throws IOException, InterruptedException {
    Path fzn =
        Path.of("../jacop-benchmarks/src/test/fz/above10min/traveling-tppv/circ20inonbal.fzn");
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "-Djacop.virtualClock=true",
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.Fz2jacop",
            "-t",
            "3000",
            fzn.toString());
    pb.redirectErrorStream(true);
    long start = System.nanoTime();
    Process p = pb.start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    boolean ended = p.waitFor(120, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    long millis = (System.nanoTime() - start) / 1_000_000;
    assertTrue(ended, out);
    assertTrue(out.contains("=====TIME-OUT====="), out);
    // 3 s of work, parsing and the start of a JVM; 25-35 s before
    assertTrue(millis < 20_000, "ended after " + millis + " ms");
  }

  /** What the watchdog prints when it fires, by what the solver printed before. */
  @Test
  void timeLimitWatchdogPrintsWhatTheRunLacks() throws InterruptedException {
    PrintStream saved = System.out;
    try {
      assertEquals("=====UNKNOWN=====\n%% =====TIME-OUT=====\n", watchdogOutput("", true));
      assertEquals(
          "x = 1;\n----------\n%% =====TIME-OUT=====\n",
          watchdogOutput("x = 1;\n----------\n", true));
      // a run that printed its status ends on its own
      assertEquals("=====UNSATISFIABLE=====\n", watchdogOutput("=====UNSATISFIABLE=====\n", false));
      assertEquals(
          "x = 1;\n----------\n==========\n",
          watchdogOutput("x = 1;\n----------\n==========\n", false));
      // lines that only start like a solution or a status are neither
      assertEquals(
          "-- note\n== x\n=====UNKNOWN=====\n%% =====TIME-OUT=====\n",
          watchdogOutput("-- note\n== x\n", true));
      // the statistics of a search print its status as well, but the watchdog printed it already
      assertEquals(
          "=====UNKNOWN=====\n%% =====TIME-OUT=====\n%%%mzn-stat: nodes=7\n%%%mzn-stat-end\n",
          watchdogOutput(
              "",
              "",
              "=====UNKNOWN=====\n%% =====TIME-OUT=====\n%%%mzn-stat: nodes=7\n%%%mzn-stat-end\n",
              true));
      // the solution kept back without -a, unless the run printed it already as it ended
      assertEquals(
          "x = 2;\n----------\n%% =====TIME-OUT=====\n",
          watchdogOutput("", "x = 2;\n----------\n", "", true));
      assertEquals(
          "x = 2;\n----------\n%% =====TIME-OUT=====\n",
          watchdogOutput("x = 2;\n----------\n", "x = 2;\n----------\n", "", true));
    } finally {
      System.setOut(saved);
    }
  }

  // the output of a run that printed printed and was still going 0.2 s later, when a watchdog fired
  private static String watchdogOutput(String printed, boolean halts) throws InterruptedException {
    return watchdogOutput(printed, "", "", halts);
  }

  // the same, with the statistics the run would print when interrupted
  private static String watchdogOutput(
      String printed, String kept, String statistics, boolean halts) throws InterruptedException {
    ByteArrayOutputStream bytes = new ByteArrayOutputStream();
    System.setOut(new PrintStream(bytes, true, StandardCharsets.UTF_8));
    CountDownLatch halted = new CountDownLatch(1);
    TimeLimitWatchdog w =
        TimeLimitWatchdog.start(
            200 - TimeLimitWatchdog.GRACE,
            new TimeLimitWatchdog.Report() {
              @Override
              public boolean printKeptSolution() {
                System.out.print(kept);
                return !kept.isEmpty();
              }

              @Override
              public void printStatistics() {
                System.out.print(statistics);
              }
            },
            halted::countDown);
    System.out.print(printed);
    assertEquals(halts, halted.await(halts ? 5000 : 1000, TimeUnit.MILLISECONDS), printed);
    w.cancel();
    return bytes.toString(StandardCharsets.UTF_8);
  }

  @Test
  void negativeCycleOfDifferencesFailsWithoutCreeping() {
    // 2009 prop_stress in small: y0 <= y1 + 1, y1 <= x0 <= x1, x1 <= y0 - 2. Bounds propagation
    // moves the bounds by 1 each time round the cycle, 5 * 10^8 times over these domains.
    String model =
        """
        array [1..2] of int: a = [1,-1];
        var 0..500000000: y0:: output_var;
        var 0..500000000: y1:: output_var;
        var 0..500000000: x0:: output_var;
        var 0..500000000: x1:: output_var;
        constraint int_lin_le(a,[y0,y1],1);
        constraint int_le(y1,x0);
        constraint int_lin_le(a,[x0,x1],0);
        constraint int_lin_le(a,[x1,y0],-2);
        solve satisfy;
        """;
    String out = assertTimeoutPreemptively(Duration.ofSeconds(10), () -> run(model, "-s")[0]);
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void conditionalNegativeCycleFailsWithoutCreeping() {
    // b -> x + 1 <= y closes the cycle y + 1 <= z, z + 1 <= x of weight -3. Bounds propagation
    // after b = 1 moves the bounds by 3 each time round it, 10^8 times over these domains;
    // DifferenceCycles fails at once with the reason b = 1, so the solution has b = 0.
    String model =
        """
        array [1..2] of int: a = [1,-1];
        var 0..300000000: x:: output_var;
        var 0..300000000: y:: output_var;
        var 0..300000000: z:: output_var;
        var bool: b:: output_var;
        constraint int_lin_le_imp(a,[x,y],-1,b);
        constraint int_lin_le(a,[y,z],-1);
        constraint int_lin_le(a,[z,x],-1);
        solve :: bool_search([b],input_order,indomain_max,complete) satisfy;
        """;
    String out = assertTimeoutPreemptively(Duration.ofSeconds(10), () -> run(model, "-s")[0]);
    assertTrue(out.contains("b = false;"), out);
  }

  @Test
  void integerOfBool2intInASearchedOutputArrayPrintsAsInteger() throws IOException {
    // 2016 maximum-dag 25_01 printed distance = [..., true, ...]: the int_search over distance read
    // the array through getVariableArray, which wrote the Boolean alias of a bool2int integer into
    // the stored array, and that array is also the output array
    String model =
        """
        var bool: b :: output_var;
        var 0..1: x :: is_defined_var;
        var 0..2: y;
        array [1..2] of var int: a :: output_array([1..2]) = [x, y];
        constraint bool2int(b, x) :: defines_var(x);
        constraint int_le(y, x);
        solve :: int_search(a, input_order, indomain_max, complete) satisfy;
        """;
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "-a", "--lcg", lcg)[0];
      assertTrue(out.contains("a = array1d(1..2, [1, 1]);"), out);
      assertTrue(out.contains("a = array1d(1..2, [0, 0]);"), out);
      assertFalse(out.contains("true,") || out.contains("false,"), out);
    }
  }

  @Test
  void constraintNodesWithAnInlinedControlAreReleasedAfterPosting(@TempDir Path dir)
      throws Exception {
    // the constraint nodes posted with an eliminated control stayed in a map for the whole search
    // and, through their parents, the parse tree of every such constraint: 38 MB of rcpsp_max
    // psp_ubo500_33 (99,000 disjunctions b1 -> s1 + d1 <= s2, b2 -> s2 + d2 <= s1, b1 \/ b2)
    String model =
        """
        var 0..10: s1:: output_var;
        var 0..10: s2:: output_var;
        var bool: b1;
        var bool: b2;
        constraint int_lin_le_imp([1,-1],[s1,s2],-3,b1);
        constraint int_lin_le_imp([1,-1],[s2,s1],-4,b2);
        constraint bool_clause([b1,b2],[]);
        solve satisfy;
        """;
    Path file = dir.resolve("disjunction.fzn");
    Files.writeString(file, model);
    FlatzincLoader loader = new FlatzincLoader(new String[] {file.toString()});
    loader.load();
    org.jacop.fz.constraints.Support support = loader.parser.cc.support;
    java.lang.reflect.Field nodes =
        org.jacop.fz.constraints.Support.class.getDeclaredField("controlSubstitutions");
    nodes.setAccessible(true);
    assertTrue(((Map<?, ?>) nodes.get(support)).isEmpty());
    // the substitutions by eliminated control went too: only detectors read them while posting
    // (4.5 MB of rcpsp_max psp_ubo500_33 during the search)
    java.lang.reflect.Field substituted =
        org.jacop.fz.constraints.Support.class.getDeclaredField("substitutedControls");
    substituted.setAccessible(true);
    assertTrue(((Map<?, ?>) substituted.get(support)).isEmpty());
    // a control was eliminated: without enforcement inlining the store holds more constraints
    String old = System.setProperty("org.jacop.fz.enforcementInlining", "false");
    try {
      FlatzincLoader plain = new FlatzincLoader(new String[] {file.toString()});
      plain.load();
      assertTrue(
          plain.getStore().numberConstraints() > loader.getStore().numberConstraints(),
          plain.getStore().numberConstraints() + " vs " + loader.getStore().numberConstraints());
    } finally {
      if (old == null) {
        System.clearProperty("org.jacop.fz.enforcementInlining");
      } else {
        System.setProperty("org.jacop.fz.enforcementInlining", old);
      }
    }
  }

  @Test
  void unitSumsAreReleasedAfterPosting(@TempDir Path dir) throws Exception {
    // every sum of unit coefficients was kept for the AlldiffSum and partition sum detectors for
    // the whole search: 1.6 million records, 146 MB, on XCSP 2022 DiamondFree-80
    StringBuilder m = new StringBuilder();
    for (int i = 0; i < 6; i++) {
      m.append("var 0..1: b").append(i).append(":: output_var;\n");
    }
    m.append("constraint int_lin_le([1,1,1],[b0,b1,b2],2);\n");
    m.append("constraint int_lin_le([1,1,1],[b3,b4,b5],2);\n");
    m.append("constraint int_lin_le([1,1,1],[b0,b3,b5],1);\n");
    m.append("solve satisfy;\n");
    Path file = dir.resolve("sums.fzn");
    Files.writeString(file, m.toString());
    FlatzincLoader loader = new FlatzincLoader(new String[] {file.toString()});
    loader.load();
    java.lang.reflect.Field sums =
        org.jacop.fz.constraints.Support.class.getDeclaredField("unitSums");
    sums.setAccessible(true);
    assertTrue(((List<?>) sums.get(loader.parser.cc.support)).isEmpty());
  }

  /**
   * A scalar expression keeps its identifier, string or float in one field: they are the largest
   * part of the parse tree (7.8 million of XCSP 2022 RoomMate-sr0700, 48 bytes each with a field
   * for each, 40 now), and a node holds only one of them.
   */
  @Test
  void scalarExpressionsKeepOneFieldForIdentStringOrFloat() {
    List<String> fields =
        Arrays.stream(ASTScalarFlatExpr.class.getDeclaredFields())
            .filter(f -> !Modifier.isStatic(f.getModifiers()))
            .map(Field::getName)
            .sorted()
            .toList();
    assertEquals(List.of("intValue", "text", "type"), fields);
    ASTScalarFlatExpr ident = new ASTScalarFlatExpr(ParserTreeConstants.JJTSCALARFLATEXPR);
    ident.setType(2);
    ident.setIdent("x");
    assertEquals("x", ident.getIdent());
    assertNull(ident.getString());
    assertEquals(0.0, ident.getFloat());
    ASTScalarFlatExpr string = new ASTScalarFlatExpr(ParserTreeConstants.JJTSCALARFLATEXPR);
    string.setType(4);
    string.setString("\"s\"");
    assertEquals("\"s\"", string.getString());
    assertNull(string.getIdent());
    ASTScalarFlatExpr real = new ASTScalarFlatExpr(ParserTreeConstants.JJTSCALARFLATEXPR);
    real.setType(5);
    real.setFloat(2.5);
    assertEquals(2.5, real.getFloat());
    assertNull(real.getIdent());
    assertNull(real.getString());
    ASTScalarFlatExpr access = new ASTScalarFlatExpr(ParserTreeConstants.JJTSCALARFLATEXPR);
    access.setType(3);
    access.setIdent("a");
    access.setInt(4);
    assertEquals("a", access.getIdent());
    assertEquals(4, access.getInt());
  }

  /**
   * The body of a half-reified constraint of enforcement inlining is kept as a compact set, not as
   * the identity set it is collected in, whose table of 64 slots took 272 bytes for the one or two
   * variables of most bodies (53 MB of XCSP 2022 RoomMate-sr0300 while the model is read).
   */
  @Test
  @SuppressWarnings("unchecked")
  void halfReifiedBodiesOfEnforcementInliningAreCompact() throws Exception {
    Class<?> imp = Class.forName("org.jacop.fz.constraints.EnforcementInliner$Imp");
    Constructor<?> make = imp.getDeclaredConstructors()[0];
    make.setAccessible(true);
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar b = new IntVar(store, "b", 0, 1);
    Set<IntVar> collected = Collections.newSetFromMap(new IdentityHashMap<>());
    collected.add(x);
    collected.add(y);
    Object made = make.newInstance(null, b, collected);
    Method body = imp.getDeclaredMethod("body");
    body.setAccessible(true);
    Set<IntVar> kept = (Set<IntVar>) body.invoke(made);
    assertEquals(Set.of(x, y), kept);
    assertTrue(kept.contains(x));
    assertFalse(kept.contains(b));
    assertFalse(kept.getClass().getName().contains("SetFromMap"), kept.getClass().getName());
  }

  /**
   * A variable of enforcement inlining keeps its only clause without a list: a list for each
   * variable was 48 bytes of each of the 1.46 million variables of XCSP 2022 RoomMate-sr0700 while
   * the model is read. The clauses count, list and drop their dead ones as before.
   */
  @Test
  void variablesOfEnforcementInliningKeepOneClauseWithoutAList() throws Exception {
    Class<?> info = Class.forName("org.jacop.fz.constraints.EnforcementInliner$Info");
    Class<?> clause = Class.forName("org.jacop.fz.constraints.EnforcementInliner$Clause");
    Constructor<?> makeInfo = info.getDeclaredConstructor();
    makeInfo.setAccessible(true);
    Constructor<?> makeClause = clause.getDeclaredConstructors()[0];
    makeClause.setAccessible(true);
    Method add = info.getDeclaredMethod("add", clause);
    Method live = info.getDeclaredMethod("live");
    Method clauses = info.getDeclaredMethod("clauses");
    for (Method m : new Method[] {add, live, clauses}) {
      m.setAccessible(true);
    }
    Field held = info.getDeclaredField("clauses");
    held.setAccessible(true);
    Field dead = clause.getDeclaredField("dead");
    dead.setAccessible(true);

    Object v = makeInfo.newInstance();
    Object first = makeClause.newInstance(null, new ArrayList<>(), new ArrayList<>());
    Object second = makeClause.newInstance(null, new ArrayList<>(), new ArrayList<>());
    add.invoke(v, first);
    assertSame(first, held.get(v));
    assertEquals(List.of(first), clauses.invoke(v));
    add.invoke(v, second);
    assertEquals(List.of(first, second), clauses.invoke(v));
    assertEquals(2, live.invoke(v));
    dead.setBoolean(first, true);
    assertEquals(1, live.invoke(v));
    assertSame(second, held.get(v));
    dead.setBoolean(second, true);
    assertEquals(0, live.invoke(v));
    assertEquals(List.of(), clauses.invoke(v));
  }

  /**
   * A node of the parse tree keeps its id and its children only: the parser and a value of the
   * node, never read, cost 8 bytes of each of the 20 million nodes of XCSP 2022 RoomMate-sr0700
   * (163 MB while the model is read), and the parent took the 7.8 million scalar expressions from
   * 32 to 40 bytes each; the readers of a parent now get it from the root.
   */
  @Test
  void parseTreeNodesKeepNoParserOrValue() {
    List<String> fields =
        Arrays.stream(SimpleNode.class.getDeclaredFields())
            .filter(f -> !Modifier.isStatic(f.getModifiers()))
            .map(Field::getName)
            .sorted()
            .toList();
    assertEquals(List.of("children", "id"), fields);
  }

  /**
   * A node with one child keeps the child itself, not an array of one: most annotations, annotation
   * expressions and constraint items without annotations have one child, an array of 24 bytes for
   * each of about 5 million nodes of XCSP 2022 RoomMate-sr0700. The children read, copy and release
   * as before.
   */
  /**
   * A detector that reads the annotations of a constraint (the sequence detector skips the window
   * rows that define a variable) gets the constraint item with its element, since a node does not
   * keep its parent.
   */
  @Test
  void constraintElementsComeWithTheirItems(@TempDir Path dir) throws Exception {
    Path fzn = dir.resolve("items.fzn");
    Files.writeString(
        fzn,
        """
        var 0..1: a;
        var 0..1: b;
        var 0..2: s :: is_defined_var;
        constraint int_lin_eq([1,1,-1],[a,b,s],0) :: defines_var(s);
        constraint int_lin_le([1,1],[a,b],1);
        solve satisfy;
        """,
        StandardCharsets.UTF_8);
    SimpleNode tree;
    Parser parser;
    try (java.io.FileInputStream in = new java.io.FileInputStream(fzn.toFile())) {
      parser = new Parser(in);
      parser.setOptions(new Options(new String[] {fzn.toString()}));
      tree = parser.parseModel();
    }
    Method each =
        org.jacop.fz.constraints.Support.class.getDeclaredMethod(
            "forEachConstraintItem", SimpleNode.class, java.util.function.BiConsumer.class);
    each.setAccessible(true);
    List<SimpleNode> items = new ArrayList<>();
    List<ASTConstElem> elements = new ArrayList<>();
    java.util.function.BiConsumer<SimpleNode, ASTConstElem> collect =
        (item, element) -> {
          items.add(item);
          elements.add(element);
        };
    each.invoke(parser.cc.support, tree, collect);
    assertEquals(2, items.size());
    for (int i = 0; i < 2; i++) {
      assertSame(elements.get(i), items.get(i).jjtGetChild(0));
    }
    assertEquals(2, items.get(0).jjtGetNumChildren());
    assertEquals("defines_var", ((ASTAnnotation) items.get(0).jjtGetChild(1)).getAnnId());
    assertEquals(1, items.get(1).jjtGetNumChildren());
  }

  @Test
  void nodesWithOneChildKeepNoArray() {
    SimpleNode one = new SimpleNode(ParserTreeConstants.JJTANNOTATION);
    SimpleNode child = new SimpleNode(ParserTreeConstants.JJTANNEXPR);
    child.jjtSetParent(one);
    one.jjtAddChild(child, 0);
    assertFalse(one.children instanceof Node[]);
    assertEquals(1, one.jjtGetNumChildren());
    assertSame(child, one.jjtGetChild(0));
    assertThrows(ArrayIndexOutOfBoundsException.class, () -> one.jjtGetChild(1));
    SimpleNode copy = one.copy();
    assertEquals(1, copy.jjtGetNumChildren());
    assertNotSame(child, copy.jjtGetChild(0));

    // the parser adds the children of a node from the last one
    SimpleNode three = new SimpleNode(ParserTreeConstants.JJTCONSTELEM);
    SimpleNode[] kids = new SimpleNode[3];
    for (int i = 2; i >= 0; i--) {
      kids[i] = new SimpleNode(ParserTreeConstants.JJTSCALARFLATEXPR);
      three.jjtAddChild(kids[i], i);
    }
    assertEquals(3, three.jjtGetNumChildren());
    for (int i = 0; i < 3; i++) {
      assertSame(kids[i], three.jjtGetChild(i));
    }
    // and a child added after the first one turns the child into an array
    SimpleNode two = new SimpleNode(ParserTreeConstants.JJTCONSTELEM);
    two.jjtAddChild(kids[0], 0);
    two.jjtAddChild(kids[1], 1);
    assertEquals(2, two.jjtGetNumChildren());
    assertSame(kids[0], two.jjtGetChild(0));
    assertSame(kids[1], two.jjtGetChild(1));

    // a released child keeps its place
    one.releaseChildren();
    assertEquals(1, one.jjtGetNumChildren());
    assertNull(one.jjtGetChild(0));
    three.releaseChild(1);
    assertEquals(3, three.jjtGetNumChildren());
    assertNull(three.jjtGetChild(1));
    assertSame(kids[2], three.jjtGetChild(2));
  }

  @Test
  void channelMapsAreReleasedAfterPosting(@TempDir Path dir) throws Exception {
    // the int_eq_reif and int_eq_imp constraints collected for the channels were kept for the
    // whole search: 115 MB on XCSP 2022 RoomMate-sr0700 (490,000 implications)
    String model =
        """
        var 1..3: x:: output_var;
        var bool: a;
        var bool: b;
        var bool: c;
        var bool: d;
        constraint int_eq_reif(x,1,a);
        constraint int_eq_reif(x,2,b);
        constraint int_eq_imp(x,2,c);
        constraint int_eq_imp(x,3,d);
        constraint bool_clause([a,b,c,d],[]);
        solve satisfy;
        """;
    Path file = dir.resolve("channels.fzn");
    Files.writeString(file, model);
    FlatzincLoader loader = new FlatzincLoader(new String[] {file.toString()});
    loader.load();
    org.jacop.fz.constraints.Support support = loader.parser.cc.support;
    Class<?> channelMap = Class.forName("org.jacop.fz.constraints.ChannelMap");
    java.lang.reflect.Field cs = channelMap.getDeclaredField("cs");
    java.lang.reflect.Field byBoolean = channelMap.getDeclaredField("byBoolean");
    cs.setAccessible(true);
    byBoolean.setAccessible(true);
    for (String name : new String[] {"reif", "imply"}) {
      java.lang.reflect.Field f = org.jacop.fz.constraints.Support.class.getDeclaredField(name);
      f.setAccessible(true);
      Object map = f.get(support);
      assertTrue(((Map<?, ?>) cs.get(map)).isEmpty(), name);
      assertTrue(((Map<?, ?>) byBoolean.get(map)).isEmpty(), name);
    }
  }

  @Test
  void tablesOverOneKeyedRelationShareTheirBinaryParts(@TempDir Path dir) throws Exception {
    // a table whose first column is a key is posted as one binary table per other column; over a
    // relation of 80,000 words, 60 such tables built 300 binary tables with their own tuples and
    // index (5.8 GB). The tables over the same relation share the binary part of each column.
    StringBuilder m = new StringBuilder("array [1..24] of int: t = [");
    int[][] rows = {
      {1, 0, 2, 1}, {2, 1, 0, 2}, {3, 2, 2, 0}, {4, 0, 1, 1}, {5, 1, 1, 2}, {6, 2, 0, 0}
    };
    StringJoiner cells = new StringJoiner(",");
    for (int[] r : rows) {
      for (int v : r) {
        cells.add(Integer.toString(v));
      }
    }
    m.append(cells).append("];\n");
    for (int i = 0; i < 3; i++) {
      m.append("var 1..6: w").append(i).append(":: output_var;\n");
    }
    for (int j = 0; j < 9; j++) {
      m.append("var 0..2: l").append(j).append(":: output_var;\n");
    }
    for (int i = 0; i < 3; i++) {
      m.append("constraint jacop_table_int([w").append(i);
      for (int k = 0; k < 3; k++) {
        m.append(",l").append((i * 2 + k) % 9);
      }
      m.append("],t);\n");
    }
    m.append("solve satisfy;\n");
    Path file = dir.resolve("words.fzn");
    Files.writeString(file, m.toString());
    PrintStream out = System.out;
    Store store;
    try (PrintStream quiet = new PrintStream(OutputStream.nullOutputStream())) {
      System.setOut(quiet);
      FlatzincLoader loader = new FlatzincLoader(new String[] {file.toString()});
      loader.load();
      store = loader.getStore();
    } finally {
      System.setOut(out);
    }
    java.lang.reflect.Field shared = HybridTable.class.getDeclaredField("shared");
    shared.setAccessible(true);
    List<HybridTable> binary = new ArrayList<>();
    Set<Object> indexes = Collections.newSetFromMap(new IdentityHashMap<>());
    for (org.jacop.constraints.Constraint c : store.getConstraints()) {
      if (c instanceof HybridTable h && h.columnCount() == 2) {
        binary.add(h);
        indexes.add(shared.get(h));
      }
    }
    // the last letter is a function of the first one, so each table has two parts with the word
    assertEquals(6, binary.size(), binary.toString());
    assertEquals(2, indexes.size());
    for (HybridTable h : binary) {
      assertEquals(0, h.keyColumn());
    }
  }

  @Test
  void tablesOfSevenColumnsOverOneRelationShareTheirCells(@TempDir Path dir) throws Exception {
    // only tables of at most TableCliques.MAX_ARITY (6) columns shared their tuples:
    // pigeonsPlus-08-08 (XCSP 2017) posts one table of 5.8 million rows on eight lists of eight
    // variables, and with its own tuples and cells for each table it ran out of 4 GB. The rows here
    // (sum divisible by 3) have no exact reformulation.
    StringJoiner cells = new StringJoiner(",");
    int count = 0;
    for (int code = 0; code < 2187; code++) {
      int sum = 0;
      StringJoiner row = new StringJoiner(",");
      for (int i = 0, rest = code; i < 7; i++, rest /= 3) {
        sum += rest % 3;
        row.add(Integer.toString(rest % 3));
      }
      if (sum % 3 == 0) {
        cells.add(row.toString());
        count++;
      }
    }
    StringBuilder m = new StringBuilder();
    m.append("array [1..").append(7 * count).append("] of int: t = [").append(cells).append("];\n");
    for (int i = 0; i < 21; i++) {
      m.append("var 0..2: x").append(i).append(":: output_var;\n");
    }
    m.append("constraint jacop_table_int([x0,x1,x2,x3,x4,x5,x6],t);\n");
    m.append("constraint jacop_table_int([x7,x8,x9,x10,x11,x12,x13],t);\n");
    // the same rows written in the constraint, read from the packed array literal
    m.append("constraint jacop_table_int([x14,x15,x16,x17,x18,x19,x20],[")
        .append(cells)
        .append("]);\n");
    m.append("solve satisfy;\n");
    Path file = dir.resolve("tables.fzn");
    Files.writeString(file, m.toString());
    PrintStream out = System.out;
    Store store;
    try (PrintStream quiet = new PrintStream(OutputStream.nullOutputStream())) {
      System.setOut(quiet);
      FlatzincLoader loader = new FlatzincLoader(new String[] {file.toString()});
      loader.load();
      store = loader.getStore();
    } finally {
      System.setOut(out);
    }
    java.lang.reflect.Field shared = HybridTable.class.getDeclaredField("shared");
    shared.setAccessible(true);
    List<HybridTable> tables = new ArrayList<>();
    Set<Object> indexes = Collections.newSetFromMap(new IdentityHashMap<>());
    for (org.jacop.constraints.Constraint c : store.getConstraints()) {
      if (c instanceof HybridTable h && h.columnCount() == 7) {
        tables.add(h);
        indexes.add(shared.get(h));
      }
    }
    assertEquals(3, tables.size());
    assertEquals(1, indexes.size());
  }

  @Test
  void arrayLiteralsOfIntLiteralsArePackedAndReadAsNodes() {
    // the parser keeps an array literal of int literals as one int[] (a table of pigeonsPlus-11-07
    // has 70 million entries, 3.4 GB as nodes); its children are read as int literal nodes
    SimpleNode array = new SimpleNode(ParserTreeConstants.JJTARRAYLITERAL);
    array.setPackedInts(new int[] {3, -1, 7});
    assertEquals(3, array.jjtGetNumChildren());
    ASTScalarFlatExpr second = (ASTScalarFlatExpr) array.jjtGetChild(1);
    assertEquals(0, second.getType());
    assertEquals(-1, second.getInt());
    SimpleNode copy = array.copy();
    assertSame(array.packedInts(), copy.packedInts());
    // a change of a child turns the packed children into nodes
    ASTScalarFlatExpr replaced = SimpleNode.intLiteral(5);
    array.jjtAddChild(replaced, 2);
    assertNull(array.packedInts());
    assertEquals(3, ((ASTScalarFlatExpr) array.jjtGetChild(0)).getInt());
    assertSame(replaced, array.jjtGetChild(2));
    assertEquals(7, ((ASTScalarFlatExpr) copy.jjtGetChild(2)).getInt());
  }

  @Test
  void arrayLiteralsMixingIntLiteralsWithOtherElementsKeepTheirOrder() throws IOException {
    // ints then a variable then ints, negative ints, sets that start with an int literal
    String fzn =
        """
        array [1..4] of int: c = [2,-1,3,1];
        array [1..2] of set of int: s = [1..2,3..4];
        var 0..4: x:: output_var;
        var 0..4: y:: output_var;
        array [1..4] of var int: v = [1,x,-2,y];
        constraint int_lin_eq(c,v,-7);
        constraint set_in(x,s[2]);
        constraint int_lin_le([1,1],[x,y],5);
        solve satisfy;
        """;
    // 2 - x - 6 + y = -7: y = x - 3
    Set<String> expected = new TreeSet<>();
    for (int x = 3; x <= 4; x++) {
      for (int y = 0; y <= 4; y++) {
        if (2 - x - 6 + y == -7 && x + y <= 5) {
          expected.add("x = " + x + "; y = " + y + ";");
        }
      }
    }
    assertEquals(expected, solveAll(fzn));
  }

  @Test
  void regularsOverOneAutomatonShareItsGraph(@TempDir Path dir) throws Exception {
    // each regular built its own automaton and layered graph: 200 regulars over one automaton of
    // 500 states held 1.5 GB. They share one automaton, and the graph over equal domains.
    StringBuilder m = new StringBuilder();
    m.append("predicate jacop_regular(array [int] of var int: x,int: Q,int: S,");
    m.append("array [int] of int: d,int: q0,set of int: F,int: min_index);\n");
    for (int i = 0; i < 12; i++) {
      m.append("var 0..1: x").append(i).append(":: output_var;\n");
    }
    for (int r = 0; r < 3; r++) {
      m.append("constraint jacop_regular([");
      for (int i = 0; i < 4; i++) {
        m.append(i > 0 ? "," : "").append('x').append(r * 4 + i);
      }
      // no two consecutive ones
      m.append("],2,2,[1,2,1,0],1,1..2,0);\n");
    }
    m.append("solve satisfy;\n");
    Path file = dir.resolve("regular.fzn");
    Files.writeString(file, m.toString());
    PrintStream out = System.out;
    Store store;
    try (PrintStream quiet = new PrintStream(OutputStream.nullOutputStream())) {
      System.setOut(quiet);
      FlatzincLoader loader = new FlatzincLoader(new String[] {file.toString()});
      loader.load();
      store = loader.getStore();
    } finally {
      System.setOut(out);
    }
    List<Regular> regulars = new ArrayList<>();
    for (org.jacop.constraints.Constraint c : store.getConstraints()) {
      if (c instanceof Regular r) {
        regulars.add(r);
      }
    }
    assertEquals(3, regulars.size());
    assertSame(regulars.get(0).fsm, regulars.get(1).fsm);
    assertSame(regulars.get(0).fsm, regulars.get(2).fsm);
    assertTrue(regulars.get(0).sharesGraphWith(regulars.get(1)));
    assertTrue(regulars.get(0).sharesGraphWith(regulars.get(2)));
    // the words of 4 letters without two consecutive ones, 8 of them, for each of the 3 regulars
    String all = run(m.toString(), "-a")[0];
    assertEquals(8 * 8 * 8, all.split("----------", -1).length - 1, all);
  }

  @Test
  void anIdentifierKeepsItsVariableForItsStoreOnly() {
    // the nodes of a name share an Ident that keeps the variable it was looked up as; the tables of
    // another store (a portfolio thread, a presolved copy) look the name up again
    Tables first = new Tables(new Store());
    IntVar x = new IntVar(first.store, "x", 0, 5);
    BooleanVar b = new BooleanVar(first.store, "b");
    first.addVariable("x", x);
    first.addVariable("b", b);
    Tables second = new Tables(new Store());
    IntVar otherX = new IntVar(second.store, "x", 0, 5);
    second.addVariable("x", otherX);
    ASTScalarFlatExpr node = new ASTScalarFlatExpr(ParserTreeConstants.JJTSCALARFLATEXPR);
    node.setType(2);
    node.setIdent(new Ident("x"));
    assertEquals("x", node.getIdent());
    assertSame(x, first.getVariable(node));
    assertSame(otherX, second.getVariable(node));
    assertSame(x, first.getVariable(node));
    // an alias made after the lookup is followed
    first.addAlias(b, x);
    assertSame(b, first.getVariable(node));
    assertSame(b, first.getVariable("x"));
    assertSame(otherX, second.getVariable(node));
    ASTScalarFlatExpr unknown = new ASTScalarFlatExpr(ParserTreeConstants.JJTSCALARFLATEXPR);
    unknown.setType(2);
    unknown.setIdent(new Ident("y"));
    assertNull(first.getVariable(unknown));
  }

  @Test
  void anArrayOfParametersIsReadAsConstantsOnce() {
    // every detector that looked at an element read its array of parameters as constants again,
    // boxing each entry: 2000 elements over one array of 20,000 allocated 5 GB of Integer
    Tables tables = new Tables(new Store());
    int[] values = new int[2000];
    for (int i = 0; i < values.length; i++) {
      values[i] = i % 7;
    }
    tables.addIntArray("a", values);
    IntVar[] first = tables.getVariableArray("a");
    assertEquals(2000, first.length);
    assertEquals(3, first[3].value());
    assertSame(first, tables.getVariableArray("a"));
    tables.releaseConstantArrays();
    IntVar[] again = tables.getVariableArray("a");
    assertNotSame(first, again);
    assertSame(first[3], again[3]);
  }

  @Test
  void differenceCyclesKeepElementArcsWithinTheirBudget() throws IOException {
    // each y = a[index] adds two difference arcs per value of the index: 800 elements over one
    // array of 5000 variables made 8 million arcs (570 MB). Over the budget an element adds none.
    int n = 40;
    StringBuilder m = new StringBuilder();
    for (int j = 0; j < n; j++) {
      m.append("var 0..9: a").append(j).append(";\n");
    }
    for (int i = 0; i < 3; i++) {
      m.append("var 1..").append(n).append(": i").append(i).append(";\n");
      m.append("var 0..9: y").append(i).append(":: output_var;\n");
    }
    m.append("array [1..").append(n).append("] of var int: a = [");
    for (int j = 0; j < n; j++) {
      m.append(j > 0 ? "," : "").append('a').append(j);
    }
    m.append("];\n");
    for (int i = 0; i < 3; i++) {
      m.append("constraint array_var_int_element(i").append(i).append(",a,y").append(i);
      m.append(");\n");
    }
    m.append("solve satisfy;\n");
    String model = m.toString();
    assertTrue(run(model, "-debug")[0].contains("% difference cycles: 240 difference"));
    String old = System.getProperty("org.jacop.fz.differenceElements.maxArcs");
    System.setProperty("org.jacop.fz.differenceElements.maxArcs", "100");
    try {
      String out = run(model, "-debug")[0];
      assertTrue(out.contains("% difference cycles: 80 difference"), out);
      assertTrue(out.contains("----------"), out);
    } finally {
      if (old == null) {
        System.clearProperty("org.jacop.fz.differenceElements.maxArcs");
      } else {
        System.setProperty("org.jacop.fz.differenceElements.maxArcs", old);
      }
    }
  }

  @Test
  void differenceCyclesSurvivePresolveFixingAVariableOfAnArc() throws IOException {
    // fuzz seed 1300110: x <= y or y < x is a conditional cycle, so DifferenceCycles is posted with
    // the arc f1 <= x too. Presolve fixes f1, which only the literals of the constraint name, and
    // the copy in the presolved store got null for it and stopped with an error.
    String model =
        """
        predicate jacop_assignment(array [int] of var int: f,array [int] of var int: invf,\
        int: index_f,int: index_invf);
        var 1..2: f1:: output_var;
        var 1..2: f2:: output_var;
        var 1..2: g1:: output_var;
        var 1..2: g2:: output_var;
        var 4..7: x;
        var 4..7: y;
        var 4..7: z;
        var bool: b;
        var bool: p;
        var bool: q;
        constraint jacop_assignment([f1,f2],[g1,g2],1,1);
        constraint int_lin_le([-1,1],[x,f1],0);
        constraint int_lin_le_reif([1,-1],[x,y],0,b);
        constraint int_lin_ne_reif([1,-1],[x,z],0,p);
        constraint int_lin_ne_reif([1,-1],[y,z],0,q);
        solve satisfy;
        """;
    for (String lcg : new String[] {"on", "off"}) {
      // presolve fixes nothing when all solutions are asked for, so one solution is enough
      String[] out = run(model, "--presolve", "on", "--lcg", lcg);
      assertFalse(out[0].contains("Error") || out[1].contains("Error"), out[0] + out[1]);
      assertTrue(out[0].contains("----------"), out[0]);
    }
  }

  @Test
  void localSearchAfterSlowLcgPrintsOnlyBetterSolutions() throws IOException {
    // -f ls=0.1 printed 2009 and then 2018 on ta21: local search runs before LCG, and again when
    // LCG gives way as too slow (forced here), and that second local search and the free search
    // after it took no account of the best solution printed. A random 10 x 10 job shop.
    Random r = new Random(7);
    int n = 10;
    StringBuilder m = new StringBuilder();
    m.append("predicate jacop_cumulative(array [int] of var int: s,array [int] of var int: d,")
        .append("array [int] of var int: r,var int: b);\n");
    int[][] dur = new int[n][n];
    int[][] machine = new int[n][n];
    int horizon = 0;
    for (int j = 0; j < n; j++) {
      List<Integer> order = new ArrayList<>();
      for (int k = 0; k < n; k++) {
        dur[j][k] = 1 + r.nextInt(99);
        horizon += dur[j][k];
        order.add(k);
      }
      Collections.shuffle(order, r);
      for (int k = 0; k < n; k++) {
        machine[j][k] = order.get(k);
      }
    }
    for (int j = 0; j < n; j++) {
      for (int k = 0; k < n; k++) {
        m.append("var 0..").append(horizon).append(": s").append(j).append('_').append(k);
        m.append(";\n");
      }
    }
    m.append("var 0..").append(horizon).append(": makespan:: output_var;\n");
    for (int j = 0; j < n; j++) {
      for (int k = 0; k < n; k++) {
        String next = k + 1 < n ? "s" + j + "_" + (k + 1) : "makespan";
        m.append("constraint int_lin_le([1,-1],[s").append(j).append('_').append(k).append(',');
        m.append(next).append("],").append(-dur[j][k]).append(");\n");
      }
    }
    for (int q = 0; q < n; q++) {
      StringJoiner s = new StringJoiner(",", "[", "]");
      StringJoiner d = new StringJoiner(",", "[", "]");
      StringJoiner h = new StringJoiner(",", "[", "]");
      for (int j = 0; j < n; j++) {
        for (int k = 0; k < n; k++) {
          if (machine[j][k] == q) {
            s.add("s" + j + "_" + k);
            d.add(String.valueOf(dur[j][k]));
            h.add("1");
          }
        }
      }
      m.append("constraint jacop_cumulative(").append(s).append(',').append(d).append(',');
      m.append(h).append(",1);\n");
    }
    m.append("solve minimize makespan;\n");
    // lcg-slow-at=0 makes LCG give way at once, after the first local search
    String out =
        run(
            m.toString(),
            "-a",
            "-f",
            "--lcg",
            "--free-config",
            "ls=0.3,lcg-slow-at=0",
            "-t",
            "4000")[0];
    Matcher cost = Pattern.compile("makespan = (\\d+);").matcher(out);
    int last = Integer.MAX_VALUE;
    int solutions = 0;
    while (cost.find()) {
      int c = Integer.parseInt(cost.group(1));
      assertTrue(c < last, "makespan " + c + " printed after " + last);
      last = c;
      solutions++;
    }
    assertTrue(solutions > 1, out);
  }

  @Test
  void differenceBoundsKeepEverySolution() throws IOException {
    Random r = new Random(20261031);
    for (int run = 0; run < 150; run++) {
      int n = 2 + r.nextInt(3);
      int[] lo = new int[n];
      int[] hi = new int[n];
      StringBuilder model = new StringBuilder("array [1..2] of int: a = [1,-1];\n");
      model.append("array [1..2] of int: b = [-1,1];\narray [1..2] of int: c = [2,1];\n");
      for (int i = 0; i < n; i++) {
        lo[i] = r.nextInt(9) - 4;
        hi[i] = lo[i] + r.nextInt(6);
        model.append("var %d..%d: x%d:: output_var;\n".formatted(lo[i], hi[i], i));
      }
      List<java.util.function.Predicate<int[]>> checks = new ArrayList<>();
      for (int k = 1 + r.nextInt(5); k > 0; k--) {
        int p = r.nextInt(n);
        int q = (p + 1 + r.nextInt(n - 1)) % n;
        int d = r.nextInt(7) - 3;
        switch (r.nextInt(6)) {
          case 0 -> {
            model.append("constraint int_lin_le(a,[x%d,x%d],%d);\n".formatted(p, q, d));
            checks.add(v -> v[p] - v[q] <= d);
          }
          case 1 -> {
            model.append("constraint int_lin_le(b,[x%d,x%d],%d);\n".formatted(p, q, d));
            checks.add(v -> v[q] - v[p] <= d);
          }
          case 2 -> {
            model.append("constraint int_lin_eq(a,[x%d,x%d],%d);\n".formatted(p, q, d));
            checks.add(v -> v[p] - v[q] == d);
          }
          case 3 -> {
            model.append("constraint int_le(x%d,x%d);\n".formatted(p, q));
            checks.add(v -> v[p] <= v[q]);
          }
          case 4 -> {
            model.append("constraint int_lt(x%d,x%d);\n".formatted(p, q));
            checks.add(v -> v[p] < v[q]);
          }
          default -> {
            model.append("constraint int_lin_le(c,[x%d,x%d],%d);\n".formatted(p, q, d));
            checks.add(v -> 2 * v[p] + v[q] <= d);
          }
        }
      }
      model.append("solve satisfy;\n");
      int solutions = 0;
      int[] v = lo.clone();
      while (true) {
        int[] t = v;
        if (checks.stream().allMatch(ch -> ch.test(t))) {
          solutions++;
        }
        int i = 0;
        while (i < n && v[i] == hi[i]) {
          v[i] = lo[i];
          i++;
        }
        if (i == n) {
          break;
        }
        v[i]++;
      }
      String out = run(model.toString(), "-a")[0];
      long found = out.lines().filter(l -> l.equals("----------")).count();
      assertEquals(solutions, found, model + out);
      if (solutions == 0) {
        assertTrue(out.contains("=====UNSATISFIABLE====="), model + out);
      }
    }
  }

  // a prize-collecting path from node 1 as the MiniZinc Challenge 2016 model flattens it: next[i]
  // is 0 for an unused node, 1 for the edge back to node 1, and pos[next[i]] = pos[i] + 1 (MTZ)
  private static String prizeCollecting(int n, long seed) {
    Random r = new Random(seed);
    StringBuilder v = new StringBuilder();
    StringBuilder c = new StringBuilder();
    v.append("predicate jacop_array_var_int_element_nonshifted(var int: idx,")
        .append("array [int] of var int: xs,var int: y,int: min_index);\n");
    v.append("predicate int_lin_eq_imp(array [int] of int: as,array [int] of var int: bs,int: c,")
        .append("var bool: r);\n");
    v.append("predicate int_eq_imp(var int: a,var int: b,var bool: r);\n");
    StringJoiner pos = new StringJoiner(",");
    StringJoiner next = new StringJoiner(",");
    StringJoiner prize = new StringJoiner(",");
    StringJoiner ones = new StringJoiner(",");
    for (int i = 1; i <= n; i++) {
      v.append("var 0..").append(n).append(": p").append(i).append(";\n");
      v.append("var 0..").append(n).append(": x").append(i).append(";\n");
      v.append("var -1000..20: w").append(i).append(";\n");
      v.append("var 0..").append(n).append(": e").append(i).append(";\n");
      v.append("var bool: u").append(i).append(";\n");
      v.append("var bool: b").append(i).append(";\n");
      v.append("var 1..").append(n).append(": y").append(i).append(";\n");
      pos.add("p" + i);
      next.add("x" + i);
      prize.add("w" + i);
      ones.add("1");
    }
    v.append("var 0..1000: obj :: output_var;\n");
    v.append("array [1..").append(n).append("] of var int: next :: output_array([1..").append(n);
    v.append("]) = [").append(next).append("];\n");
    c.append("constraint int_eq(p1,1);\n");
    for (int i = 1; i <= n; i++) {
      // a used node has a successor, and a successor other than node 1 is one position later
      c.append("constraint int_le_reif(1,p").append(i).append(",u").append(i).append(");\n");
      c.append("constraint int_le_reif(1,x").append(i).append(",u").append(i).append(");\n");
      c.append("constraint int_le_reif(2,x").append(i).append(",b").append(i).append(");\n");
      c.append("constraint int_eq_imp(y").append(i).append(",x").append(i).append(",b").append(i);
      c.append(");\n");
      c.append("constraint jacop_array_var_int_element_nonshifted(y").append(i);
      c.append(",[").append(pos).append("],e").append(i).append(",1);\n");
      c.append("constraint int_lin_eq_imp([1,-1],[e").append(i).append(",p").append(i);
      c.append("],1,b").append(i).append(");\n");
      // the prize of the edge to next[i]; small for the edges back to node 1, so that the
      // assignment relaxation prefers the cycles the subtour cuts remove
      StringJoiner row = new StringJoiner(",");
      row.add("0");
      for (int j = 1; j <= n; j++) {
        row.add(j == i ? "-1000" : j == 1 ? "1" : Integer.toString(5 + r.nextInt(16)));
      }
      c.append("constraint jacop_array_var_int_element_nonshifted(x").append(i);
      c.append(",[").append(row).append("],w").append(i).append(",0);\n");
    }
    for (int j = 2; j <= n; j++) {
      // node j has at most one predecessor
      StringJoiner is = new StringJoiner(",");
      for (int i = 1; i <= n; i++) {
        String q = "q" + i + "_" + j;
        v.append("var bool: ").append(q).append(";\n");
        v.append("var 0..1: c").append(q).append(";\n");
        c.append("constraint int_eq_reif(x").append(i).append(',').append(j);
        c.append(',').append(q).append(");\n");
        c.append("constraint bool2int(").append(q).append(",c").append(q).append(");\n");
        is.add("c" + q);
      }
      c.append("constraint int_lin_le([").append(ones).append("],[").append(is).append("],1);\n");
    }
    c.append("constraint int_lin_eq([").append(ones).append(",-1],[").append(prize);
    c.append(",obj],0);\n");
    c.append("solve maximize obj;\n");
    return v.toString() + c;
  }

  @Test
  void successorForestNearMissesKeepTheOptimum() throws IOException {
    // models one constraint away from the path: node 3 without its position link (a cycle through
    // it is allowed), node 4 used without a successor or without a position, node 2 with two
    // predecessors; the forest must keep only what still holds, so the optimum stays
    String[] drops = {
      "constraint int_lin_eq_imp([1,-1],[e3,p3],1,b3);\n",
      "constraint int_le_reif(1,x4,u4);\n",
      "constraint int_le_reif(1,p4,u4);\n",
      "constraint int_eq(p1,1);\n"
    };
    int posted = 0;
    for (long seed = 1; seed <= 3; seed++) {
      for (int k = 0; k < drops.length + 1; k++) {
        String model = prizeCollecting(7, seed);
        model =
            k < drops.length
                ? model.replace(drops[k], "")
                : model.replaceFirst(
                    "(constraint int_lin_le\\(\\[[1,]*\\],\\[[^]]*\\]),1\\)", "$1,2)");
        assertTrue(k == drops.length || !model.contains(drops[k]), model);
        String[] options = seed == 2 ? new String[] {"-s", "-f"} : new String[] {"-s"};
        String base = run(model, options)[0];
        String expected = base.substring(base.lastIndexOf("obj = "));
        expected = expected.substring(0, expected.indexOf('\n'));
        try {
          System.setProperty("org.jacop.fz.successorForest", "true");
          String[] debug = Arrays.copyOf(options, options.length + 1);
          debug[options.length] = "-debug";
          String out = run(model, debug)[0];
          posted += out.contains("% successor forest:") ? 1 : 0;
          String got = out.substring(out.lastIndexOf("obj = "));
          assertEquals(
              expected, got.substring(0, got.indexOf('\n')), k + " " + seed + "\n" + model);
        } finally {
          System.clearProperty("org.jacop.fz.successorForest");
        }
      }
    }
    assertTrue(posted > 0, "posted " + posted);
  }

  @Test
  void successorForestCutsKeepTheOptimum() throws IOException {
    // the subtour cuts of a successor forest (off by default) remove the subtours of the LP
    // relaxation and the optimum stays the same; under free search the dense tableau of
    // prize-collecting 32-4-8-2 ran out of pivots in the first round, and the round now goes on
    // on the sparse simplex (the LP statistics are printed with -debug)
    String[][] runs = {{"-s", "-debug"}, {"-s", "-debug", "-f"}, {"-s", "-debug", "--lcg", "off"}};
    int[] cuts = new int[runs.length];
    for (long seed = 1; seed <= 5; seed++) {
      String model = prizeCollecting(8, seed);
      String base = run(model)[0];
      assertTrue(base.contains("=========="), base);
      int from = base.lastIndexOf("obj = ");
      String optimum = base.substring(from, base.indexOf('\n', from));
      try {
        System.setProperty("org.jacop.fz.successorForest", "true");
        for (int k = 0; k < runs.length; k++) {
          String out = run(model, runs[k])[0];
          String what = Arrays.toString(runs[k]) + out;
          assertTrue(out.contains("==========") && out.contains("% successor forest:"), what);
          from = out.lastIndexOf("obj = ");
          assertEquals(optimum, out.substring(from, out.indexOf('\n', from)), what);
          Matcher m = Pattern.compile("lpTreeCuts=(\\d+)").matcher(out);
          assertTrue(m.find(), what);
          cuts[k] += Integer.parseInt(m.group(1));
        }
      } finally {
        System.clearProperty("org.jacop.fz.successorForest");
      }
    }
    for (int k = 0; k < runs.length; k++) {
      assertTrue(cuts[k] > 0, Arrays.toString(runs[k]));
    }
  }

  @Test
  void singleWeightLinearLeBoundIsExact() throws IOException {
    // the bound of w * x <= c was computed in float: wrong beyond 2^24 and NaN for w = 0
    String[][] cases = {
      {
        "var 100000005..100000008: x:: output_var;",
        "int_lin_le([3],[x],300000020)",
        "[x = 100000005;, x = 100000006;] =========="
      },
      {
        "var 100000005..100000008: x:: output_var;",
        "int_lin_le([1,2],[x,x],300000020)",
        "[x = 100000005;, x = 100000006;] =========="
      },
      {
        "var -100000008..-100000005: x:: output_var;",
        "int_lin_le([-3],[x],300000020)",
        "[x = -100000005;, x = -100000006;] =========="
      },
      {
        "var 16777215..16777220: x:: output_var;",
        "int_lin_le([1],[x],16777217)",
        "[x = 16777215;, x = 16777216;, x = 16777217;] =========="
      },
      {"var 0..2: x:: output_var;", "int_lin_le([0],[x],5)", "[x = 0;, x = 1;, x = 2;] =========="},
      {"var 0..2: x:: output_var;", "int_lin_le([0],[x],-1)", "[] =====UNSATISFIABLE====="},
      {"var bool: x:: output_var;", "bool_lin_le([0],[x],3)", "[x = false;, x = true;] =========="},
      {"var bool: x:: output_var;", "bool_lin_le([0],[x],-1)", "[] =====UNSATISFIABLE====="}
    };
    for (String[] c : cases) {
      String model = c[0] + "\nconstraint " + c[1] + ";\nsolve satisfy;\n";
      assertEquals(c[2], normalised(run(model, "-a")[0], false), model);
    }
    String opt =
        "var 0..200000000: x:: output_var;\nconstraint int_lin_le([3],[x],300000020);\n"
            + "solve maximize x;\n";
    assertEquals("x = 100000006; ==========", normalised(run(opt)[0], true));
  }

  @Test
  void reifiedLinearLeSkipsZeroWeights() throws IOException {
    // (b1 + 0 * b2 <= 0) <-> r was posted as r <-> b1 = b2 = 0, which constrains b2
    String model =
        "var bool: b1:: output_var;\nvar bool: b2:: output_var;\nvar bool: r:: output_var;\n"
            + "constraint int_lin_le_reif([1,0],[b1,b2],0,r);\nsolve satisfy;\n";
    String zeros = model.replace("[1,0]", "[0,0]");
    for (String[] options : new String[][] {{"-a"}, {"-a", "--lcg"}}) {
      assertEquals(
          "[b1 = false; b2 = false; r = true;, b1 = false; b2 = true; r = true;,"
              + " b1 = true; b2 = false; r = false;, b1 = true; b2 = true; r = false;] ==========",
          normalised(run(model, options)[0], false));
      assertEquals(
          "[b1 = false; b2 = false; r = true;, b1 = false; b2 = true; r = true;,"
              + " b1 = true; b2 = false; r = true;, b1 = true; b2 = true; r = true;] ==========",
          normalised(run(zeros, options)[0], false));
    }
  }

  @Test
  void emptyXorIsUnsatisfiable() throws IOException {
    // the xor of no variables is false; the SAT translation failed with a negative array size
    String model = "var bool: b1:: output_var;\nconstraint array_bool_xor([]);\nsolve satisfy;\n";
    for (String[] options : new String[][] {{}, {"-a"}, {"--lcg"}, {"-sat"}}) {
      String[] out = run(model, options);
      assertEquals("[] =====UNSATISFIABLE=====", normalised(out[0], false), out[1]);
      assertEquals(0, lastStatus, out[1]);
      assertFalse(out[1].contains("problem detected"), out[1]);
    }
  }

  @Test
  void emptyReifiedLinearIsAConstantTest() throws IOException {
    // an empty sum was posted as a LinearInt, which needs at least one variable
    String[][] cases = {
      {"int_lin_lt_reif([],[],0,b)", "[b = false;] =========="},
      {"int_lin_lt_reif([],[],1,b)", "[b = true;] =========="},
      {"bool_lin_lt_reif([],[],0,b)", "[b = false;] =========="},
      {"int_lin_lt_imp([],[],0,b)", "[b = false;] =========="},
      {"int_lin_ge_imp([],[],1,b)", "[b = false;] =========="},
      {"int_lin_gt_imp([],[],-1,b)", "[b = false;, b = true;] =========="},
      {"int_lin_le_reif([],[],-1,b)", "[b = false;] =========="},
      {"int_lin_ne_reif([],[],0,b)", "[b = false;] =========="},
      {"int_lin_eq_reif([],[],0,b)", "[b = true;] =========="}
    };
    for (String[] c : cases) {
      String model = "var bool: b:: output_var;\nconstraint " + c[0] + ";\nsolve satisfy;\n";
      assertEquals(c[1], normalised(run(model, "-a")[0], false), model);
    }
  }

  @Test
  void reifiedTableWithItsControlInTheScope() throws IOException {
    // bool2int(b, i) makes i the control b itself, and TableReified rejects a control in its list
    int[][] table = {{2, 0}, {0, 2}, {1, 0}, {-2, 1}, {0, 1}};
    for (boolean imp : new boolean[] {true, false}) {
      for (int rows : new int[] {4, 5}) {
        StringBuilder tbl = new StringBuilder();
        Set<String> expected = new TreeSet<>();
        for (int k = 0; k < rows; k++) {
          tbl.append(k == 0 ? "" : ",").append(table[k][0]).append(',').append(table[k][1]);
        }
        for (int b = 0; b <= 1; b++) {
          for (int x = -2; x <= 2; x++) {
            boolean in = false;
            for (int k = 0; k < rows; k++) {
              in |= table[k][0] == x && table[k][1] == b;
            }
            if (imp ? b == 0 || in : (b == 1) == in) {
              expected.add("b2 = " + (b == 1) + "; i3 = " + b + "; x1 = " + x + ";");
            }
          }
        }
        String model =
            "var bool: b2:: output_var;\nvar 0..1: i3:: output_var;\n"
                + "var -2..2: x1:: output_var;\nconstraint bool2int(b2,i3);\n"
                + "constraint jacop_table_int_"
                + (imp ? "imp" : "reif")
                + "([x1,i3],["
                + tbl
                + "],b2);\nsolve satisfy;\n";
        assertEquals(expected + " ==========", normalised(run(model, "-a")[0], false), model);
      }
    }
  }

  @Test
  void emptyLexChainsAndTablesAnswer() throws IOException {
    // a chain of vectors of length 0 holds, unless it is strict over two vectors or more; a table
    // without columns has no rows and is false (a negative one true)
    String[][] cases = {
      {"jacop_lex_chain_less_int([],0)", "6"},
      {"jacop_lex_chain_less_bool([],0)", "6"},
      {"jacop_lex_chain_lesseq_int([],0)", "6"},
      {"jacop_lex_chain_lesseq_bool([],0)", "6"},
      {"jacop_lex_chain_less_int([],1)", "6"},
      {"jacop_lex_chain_less_int([],2)", "0"},
      {"jacop_lex_chain_lesseq_int([],3)", "6"},
      {"jacop_table_int([],[])", "0"},
      {"jacop_table_int_reif([],[],b)", "6"},
      {"jacop_table_int_imp([],[],b)", "6"},
      {"jacop_table_int_reif([],[],true)", "0"},
      {"jacop_negative_table_int([],[])", "6"}
    };
    for (String[] c : cases) {
      // domains of three values let -f compile the model into clauses (ClausalCompiler)
      String model =
          "var 0..2: y:: output_var;\nvar 0..2: z:: output_var;\nvar bool: b:: output_var;\n"
              + "constraint bool_eq(b,false);\nconstraint int_le(y,z);\nconstraint "
              + c[0]
              + ";\nsolve satisfy;\n";
      int expected = Integer.parseInt(c[1]);
      for (String[] options :
          new String[][] {{"-a"}, {"-a", "--lcg"}, {"-a", "--lcg", "off"}, {"-f", "--lcg"}}) {
        String[] out = run(model, options);
        String what = c[0] + " " + Arrays.toString(options) + "\n" + out[0] + out[1];
        int solutions = out[0].split("----------", -1).length - 1;
        // -f looks for one solution
        boolean all = "-a".equals(options[0]);
        assertEquals(all || expected == 0 ? expected : 1, solutions, what);
        assertTrue(out[0].contains(solutions == 0 ? "=====UNSATISFIABLE=====" : "y = "), what);
      }
    }
  }

  @Test
  void minimisationImprovingByOneWithoutConflictsEndsWithoutTimeLimit() {
    // p = f * c with c unbounded has no finite optimum; the clamp of c gives -536870909. Branch and
    // bound improves p by 1 per solution without a conflict, and its runs, budgeted by conflicts
    // only, never ended without -t (5e8 solutions); a solution now counts as a conflict of a run
    String model =
        """
        var -1..1: f :: output_var;
        var int: c :: output_var;
        var int: p :: output_var;
        constraint int_le(0, c);
        constraint int_times(f, c, p);
        solve minimize p;
        """;
    String out =
        assertTimeoutPreemptively(Duration.ofSeconds(30), () -> run(model, "--lcg", "on")[0]);
    assertTrue(out.contains("p = -536870909;"), out);
  }

  @Test
  void enumerationWithoutConflictsGoesOnWithoutLearning() throws IOException {
    // 3,998 solutions without a conflict: every one cost LCG a blocking clause and a descent that
    // pushed the literals of the earlier ones again (32,000 solutions took 30 s, then 1 s). After
    // 1,000 solutions LCG gives way to the annotation's search, which has the printed solutions as
    // nogoods: each solution is printed once and the enumeration ends
    String model =
        """
        var -1000..999: x :: output_var;
        var 0..1000: y :: output_var;
        var -1..0: d :: output_var;
        constraint int_abs(x, y) :: domain;
        constraint int_ne(x, d);
        solve :: seq_search([int_search([d], input_order, indomain_min, complete), \
        int_search([x, y], input_order, indomain_median, complete)]) satisfy;
        """;
    String out = run(model, "--lcg", "on", "-a", "-s")[0];
    assertTrue(out.contains("%%%mzn-stat: lcgEnumHandedOver="), out);
    assertTrue(out.contains("=========="), out);
    List<String> solutions =
        Arrays.stream(out.split("----------\n"))
            .map(s -> s.lines().filter(l -> !l.startsWith("%")).collect(Collectors.joining("\n")))
            .filter(s -> s.startsWith("x = "))
            .toList();
    assertEquals(3998, solutions.size());
    assertEquals(3998, new HashSet<>(solutions).size());
  }

  @Test
  void medianSearchSeesTheFirstHoleOfALargeDomain() throws IOException {
    // x has 100000 values, so its holes are kept as intervals; the first hole, x != -1, was not
    // seen
    // by the intervals cached before it, and the median search failed on a satisfiable model
    String model =
        "var -50000..49999: x :: output_var;\n"
            + "var 0..50000: y :: output_var;\n"
            + "var -1..0: d :: output_var;\n"
            + "constraint int_abs(x, y) :: domain;\n"
            + "constraint int_ne(x, d);\n"
            + "solve :: seq_search([int_search([d], input_order, indomain_min, complete),"
            + " int_search([x, y], input_order, indomain_median, complete)]) satisfy;\n";
    for (String[] options : new String[][] {{"-a"}, {"--lcg", "off"}}) {
      String out = run(model, options)[0];
      assertTrue(out.contains("x = 0;") && out.contains("d = -1;"), Arrays.toString(options) + out);
      assertFalse(out.contains("UNSATISFIABLE"), Arrays.toString(options) + out);
    }
  }

  @Test
  void congruenceOfALinearSystemPrunesFewValuesOfAWideDomain() throws IOException {
    // the congruence x0 = 1 (mod 4) of the system was applied by building every congruent value
    // between the bounds of x0, about 268 million of them for its five values: out of memory
    String model =
        """
        var {-536870910,268435456,268435457,536685545,536870909}: x0:: output_var;
        var {-536870910,-536870909,-46341,4,32768}: x2:: output_var;
        var {-3,-2,-1,65536}: x3:: output_var;
        constraint int_lin_eq([4,-1,-536870910],[x2,x0,x3],1);
        solve satisfy;
        """;
    assertEquals(List.of("x0 = 536685545; x2 = -46341; x3 = -1;"), solveAllInOrder(model));
  }

  @Test
  void elementOfConstantsBeyondTheDomainRangeIsSolved() throws IOException {
    // a constant beyond MIN_INT..MAX_INT at the only position of the index was posted as XeqC,
    // which rejected it: "Constraint XeqC has a constant c 2147483646 that is not in the
    // allowed range" instead of the answer
    String fixed =
        """
        var {1}: i:: output_var;
        var {-1,0,1}: v:: output_var;
        constraint array_int_element(i,[2147483646],v);
        solve satisfy;
        """;
    String[] out = run(fixed, "-a");
    assertTrue(out[0].contains("=====UNSATISFIABLE====="), out[0] + out[1]);
    assertEquals(0, lastStatus, out[0] + out[1]);
    String open =
        """
        var {1,2}: i:: output_var;
        var {-4,0}: v:: output_var;
        constraint array_int_element(i,[2147483646,-4],v);
        solve satisfy;
        """;
    assertEquals(List.of("i = 2; v = -4;"), solveAllInOrder(open));
  }

  @Test
  void shortLinearRowBeyondIntIsDecidedByItsBounds() throws IOException {
    // rows of two variables with unit weights are posted as XplusCeqZ, XplusYeqC or XplusClteqZ,
    // which add their bounds and constant in int and rejected these models with "Evaluation of
    // model resulted in an overflow"; each row is decided by its bounds
    String reified =
        """
        var {-3,65536,268435454}: x:: output_var;
        var bool: b:: output_var;
        constraint int_lin_ne_reif([1,-1],[x,x],2147483647,b);
        solve satisfy;
        """;
    assertEquals(
        List.of("b = true; x = -3;", "b = true; x = 65536;", "b = true; x = 268435454;"),
        solveAllInOrder(reified));
    String implied =
        """
        var {-536870909,0,536870909}: x:: output_var;
        var {-536870909,0,536870909}: y:: output_var;
        var bool: b:: output_var;
        constraint int_lin_eq_imp([1,-1],[x,y],2147483646,b);
        constraint bool_eq(b,true);
        solve satisfy;
        """;
    String[] out = run(implied, "-a");
    assertTrue(out[0].contains("=====UNSATISFIABLE====="), out[0] + out[1]);
    assertEquals(0, lastStatus, out[0] + out[1]);
    String plain =
        """
        var {-65536,1,268435454}: x:: output_var;
        var {-32768,7}: y:: output_var;
        constraint int_lin_le([1,-1],[y,x],-2147483647);
        solve satisfy;
        """;
    out = run(plain, "-a");
    assertTrue(out[0].contains("=====UNSATISFIABLE====="), out[0] + out[1]);
    assertEquals(0, lastStatus, out[0] + out[1]);
  }

  @Test
  void diffnProjectionOverAWideSpanIsLeftOut() throws IOException {
    // the cumulative projection of diffn bounds its span by first + span = last, whose int bounds
    // reach twice the distance from the lowest origin to the highest end: XplusYeqZ rejected it
    // and the model ended in "Evaluation of model resulted in an overflow"
    String model =
        """
        var {-536870910,536870908}: x0:: output_var;
        var {-268435455,536870909}: x1:: output_var;
        var {-536870910,32768}: y0:: output_var;
        var {0,536870908}: w0:: output_var;
        var {0,268435455}: h1:: output_var;
        constraint jacop_diff2_strict([x0,x1],[y0,-46340],[w0,2],[65536,h1]);
        solve satisfy;
        """;
    long expected = 0;
    int[] xs0 = {-536870910, 536870908};
    int[] xs1 = {-268435455, 536870909};
    int[] ys0 = {-536870910, 32768};
    int[] ws0 = {0, 536870908};
    int[] hs1 = {0, 268435455};
    for (long a : xs0) {
      for (long b : xs1) {
        for (long c : ys0) {
          for (long w : ws0) {
            for (long h : hs1) {
              if (a + w <= b || c + 65536 <= -46340 || b + 2 <= a || -46340 + h <= c) {
                expected++;
              }
            }
          }
        }
      }
    }
    assertEquals(expected, solveAllInOrder(model).size());
  }

  /** No set has an empty union, so it partitions only the empty universe. */
  @Test
  void aPartitionOfNoSetHoldsOnlyForAnEmptyUniverse() throws IOException {
    String model =
        "var 0..1: y :: output_var;\nconstraint jacop_partition_set([], %s);\nsolve satisfy;\n";
    for (String[] options : new String[][] {{"-a"}, {"-a", "--lcg", "off"}}) {
      String rejected = run(model.formatted("{1}"), options)[0];
      assertTrue(rejected.contains("=====UNSATISFIABLE====="), rejected);
      assertEquals(Set.of("y = 0;", "y = 1;"), solveAll(model.formatted("{}")));
    }
  }

  /** An index of array_float_element beyond the array selects no value and gave an exception. */
  @Test
  void aFloatElementIndexBeyondTheArraySelectsNoValue() throws IOException {
    String head = "var 1.0..1.0: f :: output_var;\nvar 2.0..2.0: g :: output_var;\n";
    String[][] cases = {
      {"var 3..3: i :: output_var;\nconstraint array_float_element(i, [0.0, 2.0], 2.0);\n", "0"},
      {"var 2..3: i :: output_var;\nconstraint array_float_element(i, [0.0, 2.0], 2.0);\n", "1"},
      {"var 2..4: i :: output_var;\nconstraint array_var_float_element(i, [f, g], g);\n", "1"},
      {"var 3..3: i :: output_var;\nconstraint array_var_float_element(i, [f, g], f);\n", "0"}
    };
    for (String[] c : cases) {
      String model = head + c[0] + "solve satisfy;\n";
      for (String[] options : new String[][] {{"-a"}, {"-a", "--lcg", "off"}}) {
        String[] out = run(model, options);
        String what = model + out[0] + out[1];
        assertFalse(out[1].contains("Exception"), what);
        if (c[1].equals("0")) {
          assertTrue(out[0].contains("=====UNSATISFIABLE====="), what);
        } else {
          assertTrue(out[0].contains("i = 2;") && out[0].contains("=========="), what);
        }
      }
    }
  }

  /** float_lin_* over no variable is the constant test 0 rel c; LinearFloat rejected it. */
  @Test
  void anEmptyFloatLinearRowIsAConstantTest() throws IOException {
    String head = "var bool: b :: output_var;\n";
    String[][] cases = {
      {"float_lin_le([], [], 0.0)", "b = false; b = true;"},
      {"float_lin_le([], [], -1.0)", ""},
      {"float_lin_eq([], [], 1.0)", ""},
      {"float_lin_ne([], [], 1.0)", "b = false; b = true;"},
      {"float_lin_lt([], [], 0.0)", ""},
      {"float_lin_lt_reif([], [], 1.0, b)", "b = true;"},
      {"float_lin_eq_reif([], [], 1.0, b)", "b = false;"}
    };
    for (String[] c : cases) {
      String model = head + "constraint " + c[0] + ";\nsolve satisfy;\n";
      String[] out = run(model, "-a");
      String what = model + out[0] + out[1];
      Set<String> expected =
          c[1].isEmpty()
              ? Set.of("=====UNSATISFIABLE=====")
              : new TreeSet<>(Arrays.asList(c[1].split(" (?=b)")));
      assertEquals(expected, solveAll(model), what);
      assertTrue(out[0].contains(c[1].isEmpty() ? "=====UNSATISFIABLE=====" : "=========="), what);
    }
  }

  @Test
  void sumMergedIntoAMinimumKeepsTheHoleOfItsVariable() throws IOException {
    // z = x + y is merged into m = min(z, w) without z; the hole z != 3 is a constraint on x + y
    // that the merge dropped (160 solutions for 120)
    String model =
        "var 0..3: x :: output_var;\n"
            + "var 0..3: y :: output_var;\n"
            + "var {0,1,2,4,5,6}: z;\n"
            + "var 0..9: w :: output_var;\n"
            + "var 0..9: m :: output_var;\n"
            + "constraint int_lin_eq([1,1,-1],[x,y,z],0);\n"
            + "constraint int_min(z, w, m);\n"
            + "solve satisfy;\n";
    int expected = 0;
    for (int x = 0; x <= 3; x++) {
      for (int y = 0; y <= 3; y++) {
        expected += x + y == 3 ? 0 : 10;
      }
    }
    assertEquals(expected, solveAll(model).size());
  }

  @Test
  void indexDisjunctionKeepsTheDomainOfAnElementResult() throws IOException {
    // r0 = [x0,x1][k] takes only 0 or 2, and x0, x1 are 1 or 2, so r0 = 2 and r0 < r1 has no
    // solution; the disjunction x0 < x1 or x1 < x0 without the domain of r0 printed r0 = 1
    String model =
        "var 1..2: x0 :: output_var;\n"
            + "var 1..2: x1 :: output_var;\n"
            + "var 1..2: k0 :: output_var;\n"
            + "var {0,2}: r0 :: output_var;\n"
            + "var 0..2: r1 :: output_var;\n"
            + "constraint array_var_int_element(k0,[x0,x1],r0);\n"
            + "constraint array_var_int_element(k0,[x1,x0],r1);\n"
            + "constraint int_lt(r0,r1);\n"
            + "solve satisfy;\n";
    String[] out = run(model);
    assertTrue(out[0].contains("=====UNSATISFIABLE====="), out[0] + out[1]);
  }

  @Test
  void indexDisjunctionKeepsAnIndexDeclaredEqualToAnOutput() throws IOException {
    // the only solution has k0 = 2 and r0 = x1 = 1; with k0 and r0 left out of the model, z and w,
    // declared equal to them, were printed as 1 and 0
    String model =
        "var 0..2: x0 :: output_var;\n"
            + "var 1..2: x1 :: output_var;\n"
            + "var 1..2: k0;\n"
            + "var 0..2: r0;\n"
            + "var 0..2: r1;\n"
            + "var 1..2: z :: output_var = k0;\n"
            + "var 0..2: w :: output_var = r0;\n"
            + "constraint array_var_int_element(k0,[x0,x1],r0);\n"
            + "constraint array_var_int_element(k0,[x1,x0],r1);\n"
            + "constraint int_lt(r0,r1);\n"
            + "constraint int_lt(x1, x0);\n"
            + "solve satisfy;\n";
    String[] out = run(model);
    assertTrue(out[0].contains("z = 2;") && out[0].contains("w = 1;"), out[0] + out[1]);
  }

  @Test
  void setUnionKeepsAnInnerUnionDeclaredEqualToAnOutput() throws IOException {
    // w is declared equal to the inner union u3 of {e0} + ... + {e7}; the union chain was replaced
    // by membership clauses on its root, u3 was left free and w was printed as 1..9
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 8; i++) {
      model.append("var 1..9: e").append(i).append(" :: output_var;\n");
      model.append("var set of 1..9: s").append(i).append(";\n");
    }
    for (int i = 1; i < 8; i++) {
      model.append("var set of 1..9: u").append(i).append(";\n");
    }
    model.append("var set of 1..9: w :: output_var = u3;\n");
    for (int i = 0; i < 8; i++) {
      model.append("constraint set_card(s").append(i).append(", 1);\n");
      model.append("constraint set_in(e").append(i).append(", s").append(i).append(");\n");
    }
    model.append("constraint set_union(s0, s1, u1);\n");
    for (int i = 2; i < 8; i++) {
      model.append("constraint set_union(u").append(i - 1).append(", s").append(i);
      model.append(", u").append(i).append(");\n");
    }
    model.append("constraint int_lt(e0, e1);\n");
    model.append("solve :: int_search([e0,e1,e2,e3,e4,e5,e6,e7], input_order, indomain_min,");
    model.append(" complete) satisfy;\n");
    String[] out = run(model.toString());
    // e0 = 1, e1 = 2 and the others 1
    assertTrue(out[0].contains("w = 1..2;"), out[0] + out[1]);
  }

  @Test
  void propagationWhileTheModelIsBuiltStopsAtTheTimeOut() throws IOException {
    // x < y < z < x over wide domains fails only after the bounds have crept one unit per step
    // across them, in the propagation of the constraints posted (or of the root, for rows posted
    // late): minutes past -t when run in process, where no watchdog ends the run
    String vars =
        "var -500000000..500000000: x :: output_var;\n"
            + "var -500000000..500000000: y :: output_var;\n"
            + "var -500000000..500000000: z :: output_var;\n";
    String[] models = {
      vars
          + "var 1..3: a :: output_var;\n"
          + "var 1..3: b :: output_var;\n"
          + "constraint int_lin_le([1,-1,1],[x,y,a],0);\n"
          + "constraint int_lin_le([1,-1,1],[y,z,b],0);\n"
          + "constraint int_lin_le([1,-1],[z,x],-1);\n"
          + "solve satisfy;\n",
      vars
          + "var -500000000..500000000: w :: output_var;\n"
          + "constraint int_lin_le([2,-3],[x,y],-1);\n"
          + "constraint int_lin_le([3,-2],[y,z],-1);\n"
          + "constraint int_lin_le([1,-1,1],[z,x,w],-1);\n"
          + "constraint int_lin_le([-1],[w],0);\n"
          + "solve satisfy;\n"
    };
    for (String model : models) {
      long start = System.nanoTime();
      String out = run(model, "-t", "300")[0];
      long millis = (System.nanoTime() - start) / 1_000_000;
      assertTrue(out.contains("=====UNKNOWN====="), out);
      assertTrue(!out.contains("=====UNSATISFIABLE====="), out);
      // about 0.3 s; it took 20 s and more before
      assertTrue(millis < 8_000, millis + " ms");
    }
  }

  @Test
  void equalityOverBooleansWithWeightsBeyondIntIsPosted() throws IOException {
    // the weights add up to more than an int holds: LinearBool threw "overflow" for the valid
    // model; b2 = b1 = 1, b0 = 0 is the only assignment, for each of the 3 values of x
    String head =
        "var bool: b0 :: output_var;\n"
            + "var bool: b1 :: output_var;\n"
            + "var bool: b2 :: output_var;\n"
            + "var 0..2: x :: output_var;\n";
    for (String row :
        new String[] {
          "bool_lin_eq([2147483646,1073741824,3],[b0,b2,b1],1073741827)",
          "int_lin_eq([2147483646,1073741824,3],[b0,b2,b1],1073741827)"
        }) {
      String model = head + "constraint " + row + ";\nsolve satisfy;\n";
      Set<String> solutions = solveAll(model);
      assertEquals(3, solutions.size(), model + solutions);
      assertTrue(solutions.contains("b0 = false; b1 = true; b2 = true; x = 1;"), model + solutions);
    }
  }

  @Test
  void floatDomainNarrowedToTheFloatRangeProvesNoUnsatisfiability() throws IOException {
    // x is declared up to 1e300 and narrowed to 1e150; ln(x) >= 400 needs x >= e^400, about
    // 5e173, beyond the narrowed domain: the search fails, but the model has solutions
    String model =
        "var 1.0..1e300: x :: output_var;\n"
            + "var 400.0..1000.0: y :: output_var;\n"
            + "constraint float_ln(x, y);\n"
            + "solve satisfy;\n";
    String[] out = run(model);
    assertFalse(out[0].contains("=====UNSATISFIABLE====="), out[0]);
    assertTrue(out[0].contains("=====UNKNOWN====="), out[0]);
  }

  @Test
  void setOverTheWholeIntegerRangeIsSolvedWithoutMirroringItsElements() throws IOException {
    // LCG mirrors each open element of a set by a 0/1 variable: a billion of them ran out of memory
    String model =
        "var set of -536870910..536870909: s :: output_var;\n"
            + "var 0..10: c :: output_var;\n"
            + "constraint set_card(s, c);\n"
            + "constraint set_in(-536870910, s);\n"
            + "constraint set_in(536870909, s);\n"
            + "solve minimize c;\n";
    String[] out = run(model, "--lcg", "on");
    assertTrue(out[0].contains("c = 2;") && out[0].contains("=========="), out[0] + out[1]);
  }

  @Test
  void comparisonWithAConstantBeyondTheRangeIsDecided() throws IOException {
    // no variable reaches a constant beyond JaCoP's integer range; the comparisons threw
    // "Constant ... outside variable bounds" for these valid models
    String[][] cases = {
      {"int_le(x, 999000001)", "x = 0; x = 1;"},
      {"int_ne(999000001, x)", "x = 0; x = 1;"},
      {"int_lt(x, -999000001)", ""},
      {"int_le_reif(x, 999000001, b)", "b = true; x = 0; b = true; x = 1;"},
      {"int_eq_reif(-999000001, x, b)", "b = false; x = 0; b = false; x = 1;"},
      {"int_le_imp(x, -999000001, b)", "b = false; x = 0; b = false; x = 1;"}
    };
    for (String[] c : cases) {
      String model =
          "var 0..1: x :: output_var;\nvar bool: b;\n"
              + "constraint "
              + c[0]
              + ";\nsolve satisfy;\n";
      if (c[0].contains(", b)")) {
        model = model.replace("var bool: b;", "var bool: b :: output_var;");
      }
      Set<String> expected =
          c[1].isEmpty()
              ? Set.of("=====UNSATISFIABLE=====")
              : new TreeSet<>(
                  Arrays.asList(c[1].split(" (?=" + (c[0].contains(", b)") ? "b" : "x") + ")")));
      assertEquals(expected, solveAll(model), model);
    }
  }

  @Test
  void listDomainWithValuesBeyondTheRangeIsNarrowed() throws IOException {
    // {1, 2000000000} kept 2000000000 beyond JaCoP's range: x + y <= 5 wrapped around and accepted
    // x = y = 2000000000, and x = 10^9 * y was reported unsatisfiable though x = 2*10^9, y = 2
    // holds
    String sum =
        "var {1,2000000000}: x :: output_var;\n"
            + "var {1,2000000000}: y :: output_var;\n"
            + "constraint int_lin_le([1,1],[x,y],5);\n"
            + "solve satisfy;\n";
    assertEquals(Set.of("x = 1; y = 1;"), solveAll(sum));
    String product =
        "var {2,2000000000}: x :: output_var;\n"
            + "var -10..10: y :: output_var;\n"
            + "constraint int_lin_eq([1,-1000000000],[x,y],0);\n"
            + "solve satisfy;\n";
    String[] out = run(product);
    assertFalse(out[0].contains("=====UNSATISFIABLE====="), out[0]);
  }

  @Test
  void verboseStatisticsOfLcgWithRestartsPrintTheSolution() throws IOException {
    // --restart with LCG keeps a restart calculator but no restart search: printing the verbose
    // statistics of a solution read the restarts of that missing search (NullPointerException)
    String model =
        "var 1..3: x :: output_var;\n"
            + "var 1..3: y :: output_var;\n"
            + "constraint int_lt(x,y);\n"
            + "solve minimize y;\n";
    String[] out = run(model, "-v", "--lcg", "on", "--restart", "luby", "-t", "5000");
    assertTrue(out[0].contains("y = 2;") && out[0].contains("=========="), out[0] + out[1]);
  }

  @Test
  void objectivePresolveKeepsTheExactlyOneSetDefiningTheObjective() throws IOException {
    // x + y + z = 1 was read as the definition of the objective x and as an exactly-one set; the
    // shift by that set gave the equation x = x, which replaced the definition: x = y = z = 0
    for (String sense : new String[] {"minimize", "maximize"}) {
      String model =
          "var 0..1: x :: output_var;\n"
              + "var 0..1: y :: output_var;\n"
              + "var 0..1: z :: output_var;\n"
              + "constraint int_lin_eq([1,1,1],[x,y,z],1);\n"
              + "solve "
              + sense
              + " x;\n";
      String[] out = run(model);
      int ones = 0;
      for (String v : new String[] {"x", "y", "z"}) {
        if (out[0].contains(v + " = 1;")) {
          ones++;
        }
      }
      assertEquals(1, ones, out[0] + out[1]);
      assertTrue(out[0].contains("x = " + (sense.equals("minimize") ? 0 : 1) + ";"), out[0]);
    }
  }

  @Test
  void portfolioDoesNotWaitForAStuckThreadPastTheTimeOut() throws InterruptedException {
    // a thread in a start-up phase that does not look at the time-out (the root LP, the trail of
    // lazy clause generation) held the run for up to 10 s after the answer was printed
    CountDownLatch release = new CountDownLatch(1);
    Thread stuck =
        new Thread(
            () -> {
              boolean done = false;
              while (!done) {
                try {
                  done = release.await(60, TimeUnit.SECONDS);
                } catch (InterruptedException _) {
                  // a phase that ignores interrupts
                }
              }
            });
    stuck.setDaemon(true);
    stuck.start();
    try {
      long start = System.nanoTime();
      Portfolio.join(List.of(stuck), System.currentTimeMillis());
      long millis = (System.nanoTime() - start) / 1_000_000;
      assertTrue(stuck.isAlive());
      // 0.3 s after the time-out; 10 s before
      assertTrue(millis < 5_000, millis + " ms");
      // a thread that ends is waited for
      Thread quick = new Thread(() -> {});
      quick.start();
      Portfolio.join(List.of(quick), 0);
      assertFalse(quick.isAlive());
    } finally {
      release.countDown();
    }
  }

  // options whose time-out passes after a given number of checks, once armed: a phase that looks at
  // the clock is stopped at a point that does not depend on the speed of the machine
  private static final class CheckCountingOptions extends Options {
    boolean armed;
    long checks;
    long passAfter = Long.MAX_VALUE;

    CheckCountingOptions(String[] args) {
      super(args);
    }

    // every check reads the clock, so the counts do not depend on the sampling of the set-up
    @Override
    public int timeOutCheckStride() {
      return 1;
    }

    @Override
    public boolean timeOutPassed() {
      if (!armed) {
        return false;
      }
      checks++;
      return checks > passAfter;
    }
  }

  // the parsed items of a model, as Constraints reads them before any constraint is posted
  private static SimpleNode parsedItems(Parser parser) throws ParseException {
    parser.pred_decl_items();
    parser.var_decl_items();
    parser.constraint_items();
    SimpleNode tree = new SimpleNode(ParserTreeConstants.JJTMODEL);
    Node constraints = parser.jjtree.popNode();
    tree.jjtAddChild(parser.jjtree.popNode(), 0);
    tree.jjtAddChild(constraints, 1);
    return tree;
  }

  @Test
  void cliqueSearchOfTheAlldifferentDetectorStopsAtTheTimeOut() throws IOException, ParseException {
    // the time-out was checked while the constraints were scanned, not in the search for cliques
    // of disequalities that follows (4.5 s on hidato_table)
    StringBuilder model = new StringBuilder();
    int n = 8;
    for (int i = 0; i < n; i++) {
      model.append("var 0..9: x").append(i).append(";\n");
    }
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        model.append("constraint int_ne(x").append(i).append(", x").append(j).append(");\n");
      }
    }
    model.append("solve satisfy;\n");
    Path fzn = tmp.resolve("cliques.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      for (boolean stop : new boolean[] {false, true}) {
        CheckCountingOptions opt =
            new CheckCountingOptions(new String[] {"-t", "60000", fzn.toString()});
        try (java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
          Parser parser = new Parser(input);
          parser.setOptions(opt);
          parser.cc.setOptions(opt);
          SimpleNode tree = parsedItems(parser);
          Support support = parser.cc.support;
          opt.armed = true;
          // the scan of the constraints checks once per constraint
          int scanChecks = n * (n - 1) / 2;
          if (stop) {
            opt.passAfter = scanChecks;
          }
          AlldifferentDetector detector = new AlldifferentDetector(support);
          if (stop) {
            // the time-out passes after the scan, in the clique search
            assertThrows(ModelTimeOut.class, () -> detector.detect(tree));
          } else {
            detector.detect(tree);
            assertEquals(n * (n - 1) / 2, detector.replaced().size());
            assertTrue(opt.checks > scanChecks, opt.checks + " checks");
          }
        }
      }
    } finally {
      System.setOut(originalOut);
    }
  }

  @Test
  void propagationUnderLazyClauseGenerationStopsAtTheTimeOut() throws IOException {
    // b = true makes x < y < z < x, which fails only after the bounds have crept one unit per step
    // across the wide domains, in one propagation of the store under lazy clause generation: it
    // ran 14 s past -t 1000 in process and ran out of memory, since the trail records every step
    // (a crawl of the propagation while the model is built stops at the time-out since 8004e83cc)
    String model =
        "var -500000000..500000000: x :: output_var;\n"
            + "var -500000000..500000000: y :: output_var;\n"
            + "var -500000000..500000000: z :: output_var;\n"
            + "var 1..3: a :: output_var;\n"
            + "var 1..3: c :: output_var;\n"
            + "var bool: b :: output_var;\n"
            + "constraint int_lin_le_reif([1,-1,1],[x,y,a],0,b);\n"
            + "constraint int_lin_le([1,-1,1],[y,z,c],0);\n"
            + "constraint int_lin_le([1,-1],[z,x],-1);\n"
            + "solve :: bool_search([b],input_order,indomain_max,complete) satisfy;\n";
    long start = System.nanoTime();
    // a shorter time-out can pass while the model is built, before the search
    String out = run(model, "-t", "3000", "--lcg", "on")[0];
    long millis = (System.nanoTime() - start) / 1_000_000;
    // the propagation stopped at the deadline is no failure: b = false has solutions
    assertTrue(out.contains("=====UNKNOWN====="), out);
    assertFalse(out.contains("=====UNSATISFIABLE====="), out);
    // about 3 s; 40 s and an out of memory error before
    assertTrue(millis < 15_000, millis + " ms");
    // narrower domains: the propagation fails within the time-out, and b = false is the answer
    String narrow = model.replace("-500000000..500000000", "-2000..2000");
    out = run(narrow, "-t", "60000", "--lcg", "on")[0];
    assertTrue(out.contains("b = false;\n----------\n"), out);
  }

  @Test
  void roundOfCommonSubexpressionsStopsAtTheTimeOut() throws IOException, ParseException {
    // the time-out was checked once per round over the constraints, which takes seconds on a large
    // model
    StringBuilder model = new StringBuilder();
    int n = 600;
    for (int i = 0; i <= n; i++) {
      model.append("var 0..9: x").append(i).append(";\n");
    }
    for (int i = 0; i < n; i++) {
      model
          .append("constraint int_lin_le([1,-1],[x")
          .append(i)
          .append(", x")
          .append(i + 1)
          .append("], 0);\n");
    }
    model.append("solve satisfy;\n");
    Path fzn = tmp.resolve("cse.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    for (boolean stop : new boolean[] {false, true}) {
      CheckCountingOptions opt =
          new CheckCountingOptions(new String[] {"-t", "60000", fzn.toString()});
      try (java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
        Parser parser = new Parser(input);
        parser.setOptions(opt);
        parser.cc.setOptions(opt);
        SimpleNode tree = parsedItems(parser);
        opt.armed = true;
        // nothing merges: one round, checked once at its start
        if (stop) {
          opt.passAfter = 1;
        }
        CommonSubexpressions cse = new CommonSubexpressions(parser.cc.support, Set.of());
        if (stop) {
          assertThrows(ModelTimeOut.class, () -> cse.detect(tree));
        } else {
          cse.detect(tree);
          assertTrue(cse.replaced().isEmpty());
          assertTrue(opt.checks > 1, opt.checks + " checks");
        }
      }
    }
  }

  /**
   * A portfolio reads the model before any of its threads starts, without looking at the time-out:
   * road_33 (86 MB) answered 1.9 s after -t 2000 from Portfolio.readModel on a slow disk. A model
   * that never arrives (a pipe no one writes) held the run for good; a command-line run ends a
   * second after its time-out, with UNKNOWN, as one thread does.
   */
  @Test
  void commandLinePortfolioEndsAtItsTimeOutWhileReading() throws IOException, InterruptedException {
    Path fifo = tmp.resolve("never.fzn");
    Process mkfifo;
    try {
      mkfifo = new ProcessBuilder("mkfifo", fifo.toString()).start();
    } catch (IOException e) {
      org.junit.jupiter.api.Assumptions.abort("no mkfifo: " + e.getMessage());
      return;
    }
    org.junit.jupiter.api.Assumptions.assumeTrue(
        mkfifo.waitFor(30, TimeUnit.SECONDS) && mkfifo.exitValue() == 0, "no named pipe");
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    Path log = tmp.resolve("never.out");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.Fz2jacop",
            "-p",
            "2",
            "-t",
            "500",
            fifo.toString());
    pb.redirectErrorStream(true);
    pb.redirectOutput(log.toFile());
    // a writer that never writes nor closes the pipe: the run can open the model, and reading it
    // waits for good, as for a large model on a slow disk
    CountDownLatch testOver = new CountDownLatch(1);
    Thread writer =
        new Thread(
            () -> {
              try (OutputStream _ = Files.newOutputStream(fifo)) {
                testOver.await();
              } catch (IOException _) {
                // the test is over
              } catch (InterruptedException _) {
                Thread.currentThread().interrupt();
              }
            });
    writer.setDaemon(true);
    writer.start();
    Process p = pb.start();
    boolean ended = p.waitFor(60, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
      p.waitFor(10, TimeUnit.SECONDS);
    }
    testOver.countDown();
    String out = Files.readString(log, StandardCharsets.UTF_8);
    assertTrue(ended, "still reading 60 s after -t 500: " + out);
    assertEquals(0, p.exitValue(), out);
    assertTrue(out.contains("=====UNKNOWN=====\n%% =====TIME-OUT====="), out);
  }

  /**
   * The watchdog of a portfolio prints the answer the run lacks once: the best solution, or
   * UNKNOWN, with the time-out; nothing once the answer is out, and no solution after its own.
   */
  @Test
  void portfolioWatchdogPrintsTheAnswerOnce() throws InterruptedException {
    Options options = new Options(new String[] {"-p", "2", "-t", "1000", "m.fzn"});
    int[] halts = new int[1];
    Runnable halt = () -> halts[0]++;
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream out = new PrintStream(buffer, true, StandardCharsets.UTF_8);

    Portfolio none = new Portfolio(options);
    none.timeLimit(out, System.currentTimeMillis(), halt);
    none.timeLimit(out, System.currentTimeMillis(), halt);
    assertEquals(
        "=====UNKNOWN=====\n%% =====TIME-OUT=====\n", buffer.toString(StandardCharsets.UTF_8));
    assertEquals(1, halts[0]);

    buffer.reset();
    Portfolio solved = new Portfolio(options);
    Portfolio.Worker w = solved.new Worker("w", List.of());
    w.solution("x = 7;\n----------\n", 7, false, new String[0], new int[0]);
    solved.timeLimit(out, System.currentTimeMillis(), halt);
    // a thread that finds a better solution once the watchdog fired is too late
    w.solution("x = 5;\n----------\n", 5, false, new String[0], new int[0]);
    solved.timeLimit(out, System.currentTimeMillis(), halt);
    assertEquals(
        "x = 7;\n----------\n%% =====TIME-OUT=====\n", buffer.toString(StandardCharsets.UTF_8));
    assertEquals(2, halts[0]);

    // started, it fires on its own after the delay
    buffer.reset();
    CountDownLatch fired = new CountDownLatch(1);
    PrintStream saved = System.out;
    Portfolio stuck = new Portfolio(options);
    try {
      System.setOut(out);
      stuck.startWatchdog(10, fired::countDown);
    } finally {
      System.setOut(saved);
    }
    assertTrue(fired.await(30, TimeUnit.SECONDS));
    assertEquals(
        "=====UNKNOWN=====\n%% =====TIME-OUT=====\n", buffer.toString(StandardCharsets.UTF_8));
  }

  @Test
  void freeSearchFirstKeepsTheClausesOfLcg() throws IOException {
    // a sum of four squares runs free search without learning before LCG when a time-out is given;
    // the clauses collected for LCG were not in its store, so it ignored b and printed x = 1
    String model =
        """
        var 0..3: x :: output_var;
        var -3..3: d;
        var -2..3: m;
        var 0..9: s1;
        var 2..13: u;
        var 0..168: s2;
        var 0..4: v;
        var 0..16: s3;
        var -5..7: w;
        var 0..49: s4;
        var -260..260: obj :: output_var;
        var bool: b :: output_var;
        constraint int_lin_eq([-1,2],[d,x],3);
        constraint int_max(d,-2,m);
        constraint int_times(m,m,s1);
        constraint int_times(u,u,s2);
        constraint int_pow(v,2,s3);
        constraint int_pow(w,2,s4);
        constraint int_lin_eq([1,1,1,3,-1],[s1,s2,s3,s4,obj],0);
        constraint int_le_reif(x, 0, b);
        constraint bool_clause([b], []);
        solve minimize obj;
        """;
    String out = run(model, "-t", "5000", "--lcg", "on")[0];
    assertTrue(out.endsWith("x = 0;\nobj = 8;\nb = true;\n----------\n==========\n"), out);
  }

  @Test
  void knapsackSurrogateKeepsBooleanItemsApart() throws IOException {
    // every Boolean variable has store index -1, so the detector merged d9 and d11 (bool2int
    // aliases of b3 and b7) into one item of the surrogate knapsack and refuted the model
    String model =
        """
        var 0..1: x0 :: output_var;
        var 0..1: x2 :: output_var;
        var bool: b3 :: output_var;
        var 0..1: x4 :: output_var;
        var 0..1: x6 :: output_var;
        var bool: b7 :: output_var;
        var 0..1: d8 :: output_var;
        var 0..1: d9 :: output_var;
        var 0..1: d10 :: output_var;
        var 0..1: d11 :: output_var;
        constraint bool2int(b3,d9);
        constraint bool2int(b7,d11);
        constraint int_lin_le([7,1,2],[x2,d9,x0],7);
        constraint int_lin_le([-2,-9,-7,-2,-4,-6,-1,-9],[x0,d8,x2,d9,x4,d10,x6,d11],-34);
        solve satisfy;
        """;
    // brute force: x2 = 1, x0 = d9 = 0, d8 = x4 = d10 = d11 = 1, x6 free
    assertEquals(2, solveAll(model).size());
  }

  @Test
  void maxCliqueKeepsConflictsOfAVariableDeclaredEqualToAVertex() throws IOException {
    // the sum names a = v0 and the conflicts name v0: the model was taken for pure maximum clique,
    // its conflicts were left to the bound, which holds those between vertices only, and z = 9
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 10; i++) {
      model.append("var 0..1: v").append(i).append(";\n");
    }
    model.append("var 0..1: a = v0;\nvar 0..10: z :: output_var;\n");
    for (int i = 1; i < 10; i++) {
      model.append("constraint int_lin_le([1,1],[v0,v").append(i).append("],1);\n");
    }
    model.append("constraint int_lin_le([1,1],[v1,v2],1);\n");
    model.append(
        "constraint int_lin_eq([1,1,1,1,1,1,1,1,1,1,-1],[a,v1,v2,v3,v4,v5,v6,v7,v8,v9,z],0);\n");
    model.append("solve maximize z;\n");
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model.toString(), "--lcg", lcg)[0];
      // v0 = 0 and one of v1, v2: 8
      assertTrue(out.endsWith("z = 8;\n----------\n==========\n"), out);
    }
  }

  @Test
  void emptySearchArraysSearchNothing() throws IOException {
    // MiniZinc may write a search over no variable or a sequence of no search; seq_search([]),
    // priority_search over [] and set_search or float_search over [] threw an exception
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_lt(x, y);
        solve :: %s satisfy;
        """;
    for (String ann :
        new String[] {
          "seq_search([])",
          "seq_search([seq_search([]), int_search([y], input_order, indomain_max, complete)])",
          "priority_search([], [], input_order, complete)",
          "set_search([], input_order, indomain_min, complete)",
          "float_search([], 0.1, input_order, indomain_split, complete)",
          "seq_search([float_search([], 0.1, input_order, indomain_split, complete),"
              + " int_search([x, y], input_order, indomain_min, complete)])"
        }) {
      String out = run(String.format(model, ann), "-a")[0];
      assertEquals(3, out.split("----------", -1).length - 1, ann + "\n" + out);
      assertTrue(out.contains("=========="), ann + "\n" + out);
    }
  }

  @Test
  void unknownVariableSelectionIsInputOrder() throws IOException {
    // the warning said input_order was used, and the search threw a NullPointerException
    String[] r =
        run(
            """
            var 1..3: x :: output_var;
            var 1..3: y :: output_var;
            constraint int_lt(x, y);
            solve :: int_search([x, y], no_such_heuristic, indomain_min, complete) satisfy;
            """,
            "-a");
    assertTrue(r[1].contains("no_such_heuristic"), r[1]);
    assertEquals(
        "x = 1;\ny = 2;\n----------\nx = 1;\ny = 3;\n----------\nx = 2;\ny = 3;\n----------\n==========\n",
        r[0]);
  }

  @Test
  void nestedSequenceSearchFollowsItsFirstSearch() throws IOException {
    // the master of seq_search([seq_search([a, b])]) was labelled with the selection of b: the
    // search branched on y before x, and a random selection shared by both searches printed a
    // solution with a variable not fixed ("Variable is not grounded in the solution")
    String order =
        run(
            """
            var 1..2: x :: output_var;
            var 1..2: y :: output_var;
            solve :: seq_search([seq_search([int_search([x], input_order, indomain_min, \
            complete), int_search([y], input_order, indomain_max, complete)])]) satisfy;
            """,
            "-a")[0];
    assertEquals(
        """
        x = 1;
        y = 2;
        ----------
        x = 1;
        y = 1;
        ----------
        x = 2;
        y = 2;
        ----------
        x = 2;
        y = 1;
        ----------
        ==========
        """,
        order);
    String out =
        run(
            """
            var 1..3: a :: output_var;
            var 1..2: k :: output_var;
            var -20..20: w :: output_var;
            solve :: seq_search([seq_search([int_search([w], input_order, indomain_min, \
            complete), int_search([k,w,a], random, indomain_min, complete)])]) satisfy;
            """,
            "-a")[0];
    assertEquals(41 * 2 * 3, out.split("----------", -1).length - 1, out);
    assertTrue(out.endsWith("==========\n"), out);
  }

  @Test
  void onRestartWithRestartsKeepsTheClausesOfLcg() throws IOException {
    // on_restart with restarts searches without learning, but the clauses collected for LCG were
    // never posted in the store: the at most one of a, b, c was ignored
    String model =
        """
        var 1..5: st :: output_var;
        var bool: a :: output_var;
        var bool: b :: output_var;
        var bool: c :: output_var;
        constraint jacop_on_restart_status(st);
        constraint bool_clause([],[a,b]);
        constraint bool_clause([],[b,c]);
        constraint bool_clause([],[a,c]);
        solve :: bool_search([a,b,c], input_order, indomain_max, complete) satisfy;
        """;
    for (String[] options :
        new String[][] {
          {"--lcg", "on", "--restart", "luby", "--lp", "off"},
          {"--lcg", "on", "-f", "--restart", "luby", "--lp", "off"}
        }) {
      String out = run(model, options)[0];
      assertTrue(out.contains("a = true;\nb = false;\nc = false;\n----------\n"), out);
    }
  }

  @Test
  void onRestartWithRestartsFailsOnAClauseFalseAtTheRoot() throws IOException {
    // the table fixes a and b before the clauses of a = b are posted for the restart search: its
    // first run failed at the root, the next runs forgot it and printed a = false, b = true
    String model =
        """
        var 1..5: st :: output_var;
        var bool: a :: output_var;
        var bool: b :: output_var;
        constraint jacop_on_restart_status(st);
        constraint bool_eq(a,b);
        constraint jacop_table_bool([a,b],[false,true]);
        solve :: bool_search([a,b], input_order, indomain_max, complete) satisfy;
        """;
    String out = run(model, "--lcg", "on", "--restart", "luby", "--lp", "off")[0];
    assertEquals("=====UNSATISFIABLE=====\n", out);
  }

  @Test
  void variablesNamedLikeGeneratedOnesKeepTheirConstraints() throws IOException {
    // the closed cardinality creates counters named counter0 and counter1, which hid the model's
    // own counter0 and counter1 from the store's constraints: the components missed the link
    // counter0 + counter1 <= 3, fixed counter0 = 2 with its own component and refuted the model
    String model =
        """
        var 1..2: a :: output_var;
        var 1..2: counter0 :: output_var;
        var 1..2: counter1 :: output_var;
        var 1..2: p1;
        var 1..2: p2;
        var 1..2: p3;
        var bool: r;
        var bool: s12;
        var bool: s13;
        var bool: s23;
        var 1..2: y1;
        var 1..2: y2;
        constraint int_ne(a, counter0);
        constraint int_lin_le([1,1],[counter0,counter1],3);
        constraint int_eq_reif(counter1, 1, r);
        constraint int_ne_reif(p1, p2, s12);
        constraint int_ne_reif(p1, p3, s13);
        constraint int_ne_reif(p2, p3, s23);
        constraint bool_clause([s12],[r]);
        constraint bool_clause([s13],[r]);
        constraint bool_clause([s23],[r]);
        constraint jacop_global_cardinality_low_up_closed([y1,y2],[1,2],[0,0],[2,2]);
        solve satisfy;
        """;
    // r = 1 puts three pigeons p1..p3 into two holes, so counter1 = 2, counter0 = 1 and a = 2
    String out = run(model)[0];
    assertEquals("a = 2;\ncounter0 = 1;\ncounter1 = 2;\n----------\n", out);
    assertEquals(1, solveAll(model).size());
  }

  @Test
  void variablesNamedLikeLatticeVariablesKeepTheirConstraints() throws IOException {
    // the market split system x1..x7 is reformulated over lattice variables named _lattice0_0,
    // _lattice0_1, ..., which hid the model's own _lattice0_0 and _lattice0_1 from the store's
    // constraints: the components missed _lattice0_0 + _lattice0_1 <= 3 and refuted the model
    String model =
        """
        var 0..1: x1;
        var 0..1: x2;
        var 0..1: x3;
        var 0..1: x4;
        var 0..1: x5;
        var 0..1: x6;
        var 0..1: x7;
        var 1..2: a :: output_var;
        var 1..2: _lattice0_0 :: output_var;
        var 1..2: _lattice0_1 :: output_var;
        var 1..2: p1;
        var 1..2: p2;
        var 1..2: p3;
        var bool: r;
        var bool: s12;
        var bool: s13;
        var bool: s23;
        var 1..2: y1;
        var 1..2: y2;
        constraint int_lin_eq([12,23,37,41,53,17,29],[x1,x2,x3,x4,x5,x6,x7],119);
        constraint int_lin_eq([31,13,27,19,11,43,22],[x1,x2,x3,x4,x5,x6,x7],99);
        constraint int_ne(a, _lattice0_0);
        constraint int_lin_le([1,1],[_lattice0_0,_lattice0_1],3);
        constraint int_eq_reif(_lattice0_1, 1, r);
        constraint int_ne_reif(p1, p2, s12);
        constraint int_ne_reif(p1, p3, s13);
        constraint int_ne_reif(p2, p3, s23);
        constraint bool_clause([s12],[r]);
        constraint bool_clause([s13],[r]);
        constraint bool_clause([s23],[r]);
        solve satisfy;
        """;
    // r = 1 puts three pigeons p1..p3 into two holes, so _lattice0_1 = 2, _lattice0_0 = 1, a = 2
    String out = run(model)[0];
    assertEquals("a = 2;\n_lattice0_0 = 1;\n_lattice0_1 = 2;\n----------\n", out);
  }

  @Test
  void anObjectiveThatIsNoIdentifierOfTheModelIsAnError() throws IOException {
    // minimizing an undeclared q was solved as satisfaction (and -a printed every solution, -p 2
    // no ==========), maximizing it threw a NullPointerException
    for (String sense : new String[] {"minimize", "maximize"}) {
      String model = "var 1..3: x :: output_var;\nsolve " + sense + " q;\n";
      for (String[] options : new String[][] {{}, {"-a"}, {"-p", "2"}}) {
        String[] out = run(model, options);
        assertEquals("", out[0], sense + " " + Arrays.toString(options));
        assertTrue(out[1].contains("%% Error: Symbol \"q\""), out[1]);
        assertEquals(1, lastStatus);
      }
    }
    // a parameter as objective is still solved
    assertEquals(
        "x = 1;\n----------\n==========\n",
        run("var 1..3: x :: output_var;\nint: c = 2;\nsolve minimize c;\n")[0]);
  }

  @Test
  void anUndefinedSymbolIsAnErrorOfTheModel() throws IOException {
    // an undeclared y threw a RuntimeException out of the run, a stack trace on the command line,
    // where -p 2 printed a message
    String model = "var 1..3: x :: output_var;\nconstraint int_le(x, y);\nsolve satisfy;\n";
    for (String[] options : new String[][] {{}, {"-p", "2"}}) {
      String[] out = run(model, options);
      assertEquals("", out[0], Arrays.toString(options));
      assertTrue(out[1].contains("%% Error: Symbol \"y\""), out[1]);
      assertEquals(1, lastStatus);
    }
  }

  @Test
  void aParameterInTheArrayOfASearchAnnotationIsAConstant() throws IOException {
    // a parameter in the array of a search was looked up as a variable only: the null in its place
    // threw a NullPointerException in every variable selection but input_order, and in set_search
    // and float_search
    String ints =
        "var 1..3: x :: output_var;\nint: c = 2;\n"
            + "solve :: int_search([c, x], first_fail, indomain_max, complete) satisfy;\n";
    assertEquals("x = 3;\n----------\n", run(ints)[0]);
    assertEquals(3, solveAll(ints).size());
    String sets =
        "var set of 1..3: s :: output_var;\nset of int: p = {1};\n"
            + "solve :: set_search([s, p], first_fail, indomain_min, complete) satisfy;\n";
    assertEquals(8, solveAll(sets).size());
    String floats =
        "var 1.0..3.0: f :: output_var;\nfloat: p = 1.0;\n"
            + "solve :: float_search([f, p], 0.1, input_order, indomain_split, complete) satisfy;\n";
    assertTrue(run(floats)[0].endsWith("----------\n"), run(floats)[0]);
  }

  @Test
  void boolSearchWithIndomainMiddleOrMedianLabelsTheBooleans() throws IOException {
    // indomain_middle and indomain_median refused the bounds domain of a Boolean variable under
    // jacop.asserts.enabled, although they label it like any other domain (as they did without it)
    for (String value : List.of("indomain_middle", "indomain_median")) {
      String model =
          """
          var bool: a :: output_var;
          var bool: b :: output_var;
          var bool: c :: output_var;
          constraint bool_clause([a,b],[c]);
          solve :: bool_search([a,b,c], input_order, %s, complete) satisfy;
          """
              .formatted(value);
      assertEquals(7, solveAll(model).size(), value);
    }
  }

  /**
   * The shutdown hook of a portfolio (a run with -s killed by SIGTERM) prints the answer while the
   * threads still run: a solution a thread finds after it is not printed under -a, after the
   * status.
   */
  @Test
  void portfolioPrintsNoSolutionAfterItsAnswerAtShutdown() {
    Options options = new Options(new String[] {"-p", "2", "-a", "-t", "1000", "m.fzn"});
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream out = new PrintStream(buffer, true, StandardCharsets.UTF_8);
    PrintStream saved = System.out;
    try {
      System.setOut(out);
      Portfolio portfolio = new Portfolio(options);
      Portfolio.Worker w = portfolio.new Worker("w", List.of());
      portfolio.printAtShutdown(out, System.currentTimeMillis());
      w.solution("x = 5;\n----------\n", 5, false, new String[0], new int[0]);
    } finally {
      System.setOut(saved);
    }
    assertEquals(
        "=====UNKNOWN=====\n%% =====TIME-OUT=====\n", buffer.toString(StandardCharsets.UTF_8));
  }

  /**
   * The shutdown hook of a run with -s (SIGTERM) prints the answer while the search runs: once the
   * search printed its answer, the hook prints no second one after its status (the best solution
   * again after ==========, 2 of 63 runs killed near their end).
   */
  @Test
  void theShutdownHookPrintsNoSecondAnswer() throws IOException, ParseException {
    Path fzn = tmp.resolve("hook.fzn");
    Files.writeString(
        fzn,
        """
        var 0..9: x :: output_var;
        var 0..9: y :: output_var;
        constraint int_lin_le([1, 1], [x, y], 12);
        constraint int_ne(x, y);
        solve :: int_search([x, y], input_order, indomain_min, complete) maximize x;
        """,
        StandardCharsets.UTF_8);
    Options opt =
        new Options(new String[] {"-s", "--lcg", "off", "--presolve", "off", fzn.toString()});
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8);
        java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
      System.setOut(capture);
      Parser parser = new Parser(input);
      parser.setOptions(opt);
      parser.model();
      new RunWhenShuttingDown(parser).run();
    } finally {
      System.setOut(originalOut);
    }
    String out = buffer.toString(StandardCharsets.UTF_8);
    assertEquals(1, out.split("----------", -1).length - 1, out);
    assertTrue(out.strip().contains("==========\n"), out);
    assertEquals(out.indexOf("x = 9;"), out.lastIndexOf("x = 9;"), out);
  }

  @Test
  void anInvalidOptionValueIsAnErrorOfTheCommandLine() throws IOException {
    // -t abc and the others threw a NumberFormatException out of the run, a stack trace
    String model = "var 1..3: x :: output_var;\nsolve satisfy;\n";
    Map<List<String>, String> options =
        Map.of(
            List.of("-t", "abc"),
            "option -t: abc is not a valid number",
            List.of("-p", "x"),
            "option -p: x is not a valid number",
            List.of("-n", "q"),
            "option -n: q is not a valid number",
            List.of("-d", "z"),
            "option -d: z is not a valid number",
            List.of("-r", "1.5"),
            "option -r: 1.5 is not a valid number",
            List.of("--gap", "x"),
            "--gap x: not a number",
            List.of("-p", "2", "--free-config", "portfolio-split=x"),
            "option --free-config portfolio-split=x: not a number");
    for (Map.Entry<List<String>, String> o : options.entrySet()) {
      String[] out = run(model, o.getKey().toArray(new String[0]));
      assertEquals("", out[0], o.getKey().toString());
      assertEquals("%% Error: " + o.getValue() + "\n", out[1], o.getKey().toString());
      assertEquals(1, lastStatus, o.getKey().toString());
    }
    String valid = run(model, "-n", "1")[0];
    assertTrue(valid.startsWith("x = 1;\n----------\n"), valid);
  }

  @Test
  void anEmptyOutputArrayIsPrintedUnderAsserts() throws IOException {
    // output_array([1..0]) of an empty array, which MiniZinc writes, made IntervalDomain(1, 0) and
    // failed under jacop.asserts.enabled (as the tests run); without it the array was printed
    assertEquals(
        "x = 1;\nb = array1d({}, []);\n----------\n",
        run(
            "var 1..3: x :: output_var;\n"
                + "array [1..0] of var int: b :: output_array([1..0]) = [];\nsolve satisfy;\n")[0]);
  }

  @Test
  void symmetryBreakingDoesNotChannelSetsWithElementsFarApart() throws IOException {
    // the channel of a set variable that symmetries move makes one Boolean per value from the
    // smallest to the largest element of its upper bound: 300,001 here (and out of memory for
    // {-100000000, 100000000}), so such sets keep a colour of their own
    String out =
        run(
            "var set of {0, 300000}: s0 :: output_var;\n"
                + "var set of {0, 300000}: s1 :: output_var;\n"
                + "constraint set_union(s0, s1, {0, 300000});\n"
                + "solve :: set_search([s0, s1], input_order, indomain_min, complete) satisfy;\n",
            "-s",
            "-v",
            "--symmetry",
            "on")[0];
    assertTrue(out.contains("s0 = {0, 300000};"), out);
    assertTrue(out.contains("%%%mzn-stat: symmetryConstraints=0\n"), out);
  }

  @Test
  void setVariablesThatAreNotOutputAreCompleted() throws IOException {
    // after the search on the output variables the completion search labelled only the integer and
    // Boolean variables left: s0 = {-5} with b0 = false was printed, although s1 != {-5} makes s1
    // empty and so a subset of s2
    String model =
        "var set of {-5, 0}: s0 :: output_var;\n"
            + "var set of -5..-5: s1;\n"
            + "var set of {-5, 0}: s2;\n"
            + "var bool: b0 :: output_var;\n"
            + "constraint set_superset_reif(s2, s1, b0);\n"
            + "constraint set_ne(s1, s0);\n"
            + "solve :: set_search([s0], input_order, indomain_min, complete) satisfy;\n";
    List<String> all = solveAllInOrder(model, "--lcg", "off");
    assertEquals(7, all.size(), all.toString());
    assertFalse(all.contains("b0 = false; s0 = -5..-5;"), all.toString());
  }

  @Test
  void floatVariablesThatAreNotOutputAreCompleted() throws IOException {
    // the completion search after the search on the output variables labelled only the integer
    // and Boolean variables: a = 1 was printed, although it asks f * g >= 0.1 with g = -f
    String model =
        "var 0..1: a :: output_var;\n"
            + "var -1.0..1.0: f;\n"
            + "var -1.0..1.0: g;\n"
            + "var -1.0..1.0: h;\n"
            + "var bool: b;\n"
            + "constraint float_lin_eq([1.0, 1.0], [f, g], 0.0);\n"
            + "constraint float_times(f, g, h);\n"
            + "constraint int_eq_reif(a, 1, b);\n"
            + "constraint float_le_reif(0.1, h, b);\n"
            + "solve :: int_search([a], input_order, indomain_min, complete) satisfy;\n";
    List<String> all = solveAllInOrder(model, "--lcg", "off");
    assertEquals(List.of("a = 0;"), all, all.toString());
  }

  @Test
  void floatObjectiveImprovesFromSolutionToSolution() throws IOException {
    // with precision 0.01 the objective of a solution is an interval up to 0.01 wide, printed as
    // its middle; each next solution had only to raise its minimum by one float, so the printed
    // objective went down: 5.8786, 5.8775, 5.8757
    String model =
        "var -1000.0..1000.0: x :: output_var;\n"
            + "var -10.0..10.0: y :: output_var;\n"
            + "var -2..2: i :: output_var;\n"
            + "var -1000.0..1000.0: fi;\n"
            + "var -1.0e9..1.0e9: obj :: output_var;\n"
            + "constraint int2float(i, fi);\n"
            + "constraint float_lin_le([2.63,2.76,-2.14],[x,y,fi],6.07);\n"
            + "constraint float_lin_le([1.75,0.9,-2.71],[x,y,fi],-3.27);\n"
            + "constraint float_lin_eq([-1.09,2.77,0.86],[x,y,fi],6.16);\n"
            + "constraint float_lin_eq([0.53,-2.22,-0.49,-1.0],[x,y,fi,obj],0.0);\n"
            + "solve :: float_search([x,y],0.01,input_order,indomain_split,complete)"
            + " maximize obj;\n";
    List<String> all = solveAllInOrder(model, "--lcg", "off");
    double last = Double.NEGATIVE_INFINITY;
    for (String solution : all) {
      Matcher m = Pattern.compile("obj = ([-0-9.Ee]+);").matcher(solution);
      assertTrue(m.find(), solution);
      double obj = Double.parseDouble(m.group(1));
      assertTrue(obj > last, all.toString());
      last = obj;
    }
  }

  @Test
  void statisticsCountTheSolutionsReportedWithACompletionOfHiddenFloats() throws IOException {
    // the search on a, the completion of b and the float completion of f, g and h each counted
    // solutions of their own, and the statistics took the completion's count: solutions=2 for
    // the one solution a = 0
    String model =
        "var 0..1: a :: output_var;\n"
            + "var -1.0..1.0: f;\n"
            + "var -1.0..1.0: g;\n"
            + "var -1.0..1.0: h;\n"
            + "var bool: b;\n"
            + "constraint float_lin_eq([1.0, 1.0], [f, g], 0.0);\n"
            + "constraint float_times(f, g, h);\n"
            + "constraint int_eq_reif(a, 1, b);\n"
            + "constraint float_le_reif(0.1, h, b);\n"
            + "solve :: int_search([a], input_order, indomain_min, complete) satisfy;\n";
    String out = run(model, "-a", "-s", "--lcg", "off")[0];
    assertEquals(1, out.lines().filter(l -> l.equals("----------")).count(), out);
    assertTrue(out.contains("%%%mzn-stat: solutions=1\n"), out);
  }

  @Test
  void floatVariablesThatAreNotOutputAreCompletedUnderAFloatObjective() throws IOException {
    // the float completion was left out under a float objective: a = 1 with obj = 1.0 was printed
    // as the optimum, although a = 1 asks f * g >= 0.1 with g = -f
    String model =
        "var 0..1: a :: output_var;\n"
            + "var -1.0..1.0: f;\n"
            + "var -1.0..1.0: g;\n"
            + "var -1.0..1.0: h;\n"
            + "var 0.0..1.0: obj :: output_var;\n"
            + "var bool: b;\n"
            + "constraint int2float(a, obj);\n"
            + "constraint float_lin_eq([1.0, 1.0], [f, g], 0.0);\n"
            + "constraint float_times(f, g, h);\n"
            + "constraint int_eq_reif(a, 1, b);\n"
            + "constraint float_le_reif(0.1, h, b);\n"
            + "solve :: int_search([a], input_order, indomain_min, complete) maximize obj;\n";
    List<String> all = solveAllInOrder(model, "--lcg", "off");
    assertEquals(List.of("a = 0; obj = 0.0;"), all, all.toString());
  }

  @Test
  void floatPowWithASingletonExponentKeepsItsSolutions() throws IOException {
    // with precision 0.01 the exponent 1.995..2.004 counted as the constant 1.995, its lower end,
    // and 10^1.995 = 98.86 is outside z: UNSATISFIABLE, although 10^2 = 100 is a solution
    String model =
        "var 10.0..10.0: x :: output_var;\n"
            + "var 1.995..2.004: y :: output_var;\n"
            + "var 99.5..100.5: z :: output_var;\n"
            + "constraint float_pow(x, y, z);\n"
            + "solve satisfy;\n";
    String out = run(model, "--precision", "0.01")[0];
    assertTrue(out.contains("----------"), out);
  }

  @Test
  void floatDomainBeyondTheFloatRangeHasNoValue() throws IOException {
    // 1.5e308..1.5e308 is above JaCoP's float range 1e150: the bounds became 1.5e308..1e150, an
    // inverted domain, and x = 7.5E307 (outside the declared domain) was printed as a solution
    String model =
        "var 1.5e308..1.5e308: x :: output_var;\n"
            + "var -1.0..1.0: y :: output_var;\n"
            + "constraint float_le(y, 0.5);\n"
            + "solve satisfy;\n";
    String out = run(model)[0];
    assertFalse(out.contains("x = "), out);
    assertTrue(out.contains("=====UNKNOWN====="), out);
  }

  @Test
  void theBinCompletionHintLeavesTheRootSolveOfTheRelaxationAtTheRoot() throws IOException {
    // the hint fixed the objective to its bound at a level of its own, where propagation failed
    // before the linear relaxation, queued since its imposition, ran: removing the level dropped
    // it from the queue, and its first solve came at a probe of LCG's root, whose bounds its cuts
    // took as the root's; -f reported 7 instead of the optimum 3
    StringBuilder model = new StringBuilder();
    for (int i = 0; i <= 10; i++) {
      model.append("var 0..1: s").append(i).append(" :: output_var;\n");
    }
    model.append("var 1..9: it :: output_var;\n");
    for (int b = 0; b <= 8; b++) {
      model.append("var 0..1: ld").append(b).append(" :: output_var;\n");
    }
    model
        .append("var 0..39: obj :: output_var;\n")
        .append("constraint int_lin_le([-3,-4],[s9,s0],-5);\n")
        .append("constraint int_lin_le([-4,-1,-3],[s5,s1,s8],-3);\n")
        .append("constraint jacop_bin_packing([it],[ld0,ld1,ld2,ld3,ld4,ld5,ld6,ld7,ld8],[1],1);\n")
        .append("constraint int_lin_eq([1,4,4,4,5,1,5,5,5,1,3,1,-1],")
        .append("[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,ld0,obj],0);\n")
        .append("solve minimize obj;\n");
    for (String[] options :
        new String[][] {{"-f", "--lcg", "on"}, {"--lcg", "on"}, {"--lcg", "off", "--lp", "off"}}) {
      String out = run(model.toString(), options)[0];
      assertTrue(
          out.contains("obj = 3;\n----------\n=========="), String.join(" ", options) + ": " + out);
    }
  }

  @Test
  void binPackingCostBoundSkipsLoadsWhereTheCostIsUndefined() throws IOException {
    // y = T[load - 1] is undefined for loads 0 and 1, which LoadFunctionDetector marks with
    // Long.MIN_VALUE; the enumeration took that as a cost, its sums wrapped, it cut the packing of
    // cost -6 and posted the sum of the costs >= -4, so every search reported the optimum 0
    StringBuilder model = new StringBuilder();
    model
        .append("var 1..3: b0 :: output_var;\n")
        .append("var {1,3}: b1 :: output_var;\n")
        .append("var 1..1: b2 :: output_var;\n")
        .append("var 1..3: b3 :: output_var;\n")
        .append("var 1..3: b4 :: output_var;\n");
    for (int p = 0; p < 3; p++) {
      model
          .append("var 0..13: l")
          .append(p)
          .append(" :: output_var;\n")
          .append("var -5..20: d")
          .append(p)
          .append(";\n")
          .append("var -10..20: y")
          .append(p)
          .append(" :: output_var;\n");
    }
    model
        .append("var -100..100: obj :: output_var;\n")
        .append("constraint jacop_bin_packing([b0,b1,b2,b3,b4],[l0,l1,l2],[3,2,2,3,3],1);\n");
    for (int p = 0; p < 3; p++) {
      model
          .append("constraint int_lin_eq([1,-1],[l")
          .append(p)
          .append(",d")
          .append(p)
          .append("],1);\n")
          .append("constraint array_int_element(d")
          .append(p)
          .append(",[6,-2,9,7,4,-2,-4,3,0,8,-3,-4],y")
          .append(p)
          .append(");\n");
    }
    model
        .append("constraint int_lin_eq([1,1,1,-1],[y0,y1,y2,obj],0);\n")
        .append("solve minimize obj;\n");
    for (String[] options : new String[][] {{"--lcg", "on"}, {"--lcg", "off"}, {"-f"}}) {
      String out = run(model.toString(), options)[0];
      assertTrue(
          out.contains("obj = -6;\n----------\n=========="),
          String.join(" ", options) + ": " + out);
    }
  }

  @Test
  void aSearchOverUndeclaredSymbolsOrSymbolsOfAnotherTypeIsAnError() throws IOException {
    // the thread that followed the annotation threw a NullPointerException (or ignored an
    // undeclared q under input_order), while -f and the other threads of -p 2 solved the model
    String head = "var 1..3: x :: output_var;\nvar set of 1..3: s :: output_var;\n";
    Map<String, String> searches =
        Map.of(
            "int_search(qq, input_order, indomain_min, complete)",
            "\"qq\" does not",
            "int_search([x, q], input_order, indomain_min, complete)",
            "\"q\" does not",
            "int_search([x, q], first_fail, indomain_min, complete)",
            "\"q\" does not",
            "int_search([s], input_order, indomain_min, complete)",
            "\"s\" in int_search",
            "set_search([x], input_order, indomain_min, complete)",
            "\"x\" in set_search",
            "float_search([x], 0.1, input_order, indomain_split, complete)",
            "\"x\" in float_search",
            "seq_search([int_search([x], input_order, indomain_min, complete),"
                + " int_search([q], input_order, indomain_min, complete)])",
            "\"q\" does not");
    for (Map.Entry<String, String> search : searches.entrySet()) {
      String model = head + "solve :: " + search.getKey() + " satisfy;\n";
      for (String[] options : new String[][] {{}, {"-f"}, {"-p", "2"}}) {
        String[] out = run(model, options);
        String what = search.getKey() + " " + Arrays.toString(options);
        assertEquals("", out[0], what);
        assertTrue(out[1].contains("%% Error: Symbol " + search.getValue()), what + out[1]);
        assertEquals(1, lastStatus, what);
      }
    }
    // a Boolean in int_search and an integer in bool_search are still searched
    assertEquals(
        6,
        solveAll(
                "var 1..3: x :: output_var;\nvar bool: b :: output_var;\n"
                    + "solve :: seq_search([int_search([b], input_order, indomain_min, complete),"
                    + " bool_search([x], input_order, indomain_min, complete)]) satisfy;\n")
            .size());
  }

  @Test
  void constraintArgumentsOfAnotherTypeNumberOrLengthAreAnError() throws IOException {
    // a set where an integer is expected threw a ClassCastException, an undeclared array of
    // coefficients a NullPointerException (and -p 2 printed a message instead), int_le with three
    // arguments was solved as int_le with two, coefficients beyond the variables were dropped
    String head =
        "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\nvar bool: b :: output_var;\n";
    Map<String, String> constraints =
        Map.of(
            "int_le(x, {1,2})",
            "Argument 2 of constraint int_le is not of type var int",
            "int_lin_le(w, [x], 3)",
            "Symbol \"w\" does not have assigned value",
            "int_le(x, y, 3)",
            "Constraint int_le has 3 arguments, its predicate takes 2",
            "int_lin_le([1,1,1], [x,y], 3)",
            "Arguments 1 and 2 of constraint int_lin_le",
            "array_bool_and([b, {1}], b)",
            "Argument 1 of constraint array_bool_and",
            "int_lin_eq([1], x, 3)",
            "Argument 2 of constraint int_lin_eq",
            "jacop_regular([x], 1, 3, [1,0], 1, {1}, 1)",
            "jacop_regular: the transition table has 2 elements, not 1 x 3 entries",
            "bool_and(x, b, b)",
            "Argument 1 of constraint bool_and is not of type var bool",
            // a transition to a state the automaton does not have was an internal error
            "jacop_regular([x], 1, 1, [2], 1, {1}, 1)",
            "jacop_regular: the next state 2 is not a state 0..1",
            "jacop_networkflow([1,2], [x], [x, y], [0,0], x)",
            "Arguments 2 and 3 of constraint jacop_networkflow");
    for (Map.Entry<String, String> c : constraints.entrySet()) {
      String model = head + "constraint " + c.getKey() + ";\nsolve satisfy;\n";
      for (String[] options :
          new String[][] {{}, {"-f"}, {"--lcg", "on"}, {"-p", "2"}, {"--presolve", "on"}}) {
        String[] out = run(model, options);
        String what = c.getKey() + " " + Arrays.toString(options);
        assertEquals("", out[0], what);
        assertTrue(out[1].contains("%% Error: " + c.getValue()), what + out[1]);
        assertFalse(out[1].contains("Exception"), what + out[1]);
        assertEquals(1, lastStatus, what);
      }
    }
    // a Boolean where an integer is expected, a 0..1 integer where a Boolean is, are still read:
    // b = 0 with any y and x in 1..2, or b = 1 with y = 1 and x = 2
    assertEquals(
        5,
        solveAll(
                head.replace("1..3: y", "0..1: y")
                    + "constraint int_lt(b, x);\n"
                    + "constraint bool_and(y, b, b);\nconstraint int_le(x, 2);\nsolve satisfy;\n")
            .size());
    // a network without arcs threw a NoSuchElementException; its cost is 0
    assertEquals(
        Set.of("c = 0;"),
        solveAll(
            "var 0..3: c :: output_var;\nconstraint jacop_networkflow([], [], [], [0], c);\n"
                + "solve satisfy;\n"));
  }

  @Test
  void aSecondDeclarationOrAnArrayOfAnotherLengthIsAnError() throws IOException {
    // both x were made and printed, an array of 2 values declared with 3 was printed with 2, an
    // output_array of 3 or 4 elements was printed for an array of 2
    Map<String, String> models =
        Map.of(
            "var 1..3: x :: output_var;\nvar 4..5: x :: output_var;\n",
            "Symbol \"x\" is declared more than once",
            "var 1..3: x;\narray [1..1] of var int: x :: output_array([1..1]) = [x];\n",
            "Symbol \"x\" is declared more than once",
            "int: n = 3;\nint: n = 4;\nvar 1..n: x :: output_var;\n",
            "Symbol \"n\" is declared more than once",
            "var 1..3: x;\narray [1..3] of var int: a :: output_array([1..3]) = [x, x];\n",
            "Different size declaration and initialization of variable array a",
            "var 1..3: x;\narray [1..2] of var int: a :: output_array([1..3]) = [x, x];\n",
            "Index sets of output_array of a do not have its 2 elements",
            "var 1..3: x;\narray [1..2] of var int: a :: output_array([1..2, 1..2]) = [x, x];\n",
            "Index sets of output_array of a do not have its 2 elements");
    for (Map.Entry<String, String> m : models.entrySet()) {
      String model = m.getKey() + "solve satisfy;\n";
      for (String[] options : new String[][] {{}, {"-p", "2"}, {"--presolve", "on"}}) {
        String[] out = run(model, options);
        String what = m.getKey() + Arrays.toString(options);
        assertEquals("", out[0], what);
        assertTrue(out[1].contains("%% Error: " + m.getValue()), what + out[1]);
        assertEquals(1, lastStatus, what);
      }
    }
    // a two-dimensional output of all its elements is still printed
    assertEquals(
        "a = array2d(1..2, 1..1, [1, 1]);\n----------\n",
        run(
            "var 1..3: x;\narray [1..2] of var int: a :: output_array([1..2, 1..1]) = [x, x];\n"
                + "solve satisfy;\n")[0]);
  }

  @Test
  void theArgumentCheckOfAConstraintGivesItsFirstErrorAndAcceptsWhatMiniZincWrites()
      throws IOException {
    // the check of a constraint that fits its predicate looks up each argument once; the first
    // error of one that does not is still an undeclared symbol or an index out of its array, then
    // the number of arguments, then the types and lengths in the order of the arguments
    String head =
        "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\nvar bool: b :: output_var;\n"
            + "array [1..2] of var 1..3: a = [x, y];\narray [1..2] of int: c = [1, 1];\n"
            + "set of int: s = 1..2;\n";
    Map<String, String> errors =
        Map.of(
            "int_lin_le({1}, [x], w)",
            "Symbol \"w\" does not have assigned value",
            "int_le(x, y, w)",
            "Symbol \"w\" does not have assigned value",
            "int_lin_le(c, [a[1], a[3]], 3)",
            "Index out of bound for a[3]",
            "int_lin_le(c, [x], {1})",
            "Arguments 1 and 2 of constraint int_lin_le are arrays of different lengths",
            "jacop_cumulative([x, y], [1], [1, 1], 2)",
            "Arguments 1 and 2 of constraint jacop_cumulative are arrays of different lengths",
            "bool_eq(b, 2)",
            "Argument 2 of constraint bool_eq is not of type var bool",
            "array_int_element(x, a, y)",
            "Argument 2 of constraint array_int_element is not of type array of int");
    for (Map.Entry<String, String> e : errors.entrySet()) {
      String[] out = run(head + "constraint " + e.getKey() + ";\nsolve satisfy;\n");
      assertEquals("", out[0], e.getKey());
      assertTrue(out[1].contains("%% Error: " + e.getValue()), e.getKey() + out[1]);
      assertEquals(1, lastStatus, e.getKey());
    }
    // literals where variables are declared, arrays of parameters for arrays of variables, empty
    // arrays, Booleans as integers and 0/1 as Booleans, elements of arrays, sets of parameters
    for (String accepted :
        new String[] {
          "int_lin_le(c, a, 3)",
          "int_lin_le([1, 1], [x, 2], 3)",
          "int_lin_le([], [], 0)",
          "jacop_alldiff([a[1], a[2], 3])",
          "jacop_increasing([b, true])",
          "set_in(x, s)",
          "int_lin_le(c, [x, b], 3)",
          "bool_eq(b, 1)",
          "array_var_int_element(x, c, y)",
          "bool_clause([b], [])"
        }) {
      String[] out = run(head + "constraint " + accepted + ";\nsolve satisfy;\n");
      assertTrue(out[0].endsWith("----------\n"), accepted + out[1]);
      assertEquals(0, lastStatus, accepted);
    }
  }

  // a model whose arguments do not agree is an error of the model with this message, in one thread
  // and in a portfolio, instead of an exception out of the front end
  private void assertModelError(String model, String message) throws IOException {
    for (String[] options : new String[][] {{}, {"-p", "2"}}) {
      String[] out = run(model, options);
      assertEquals("", out[0], Arrays.toString(options));
      assertTrue(out[1].contains("%% Error: " + message + "\n"), Arrays.toString(options) + out[1]);
      assertEquals(1, lastStatus, Arrays.toString(options));
    }
  }

  @Test
  void linearRowsWithArraysOfDifferentLengthsAreAnErrorOfTheModel() throws IOException {
    // fewer weights than variables threw ArrayIndexOutOfBoundsException out of the translation of
    // the row ("JaCoP internal error"), as did a repeated variable beyond the weights
    String vars = "var 0..3: x :: output_var;\nvar 0..3: y;\nvar 0..3: z;\n";
    assertModelError(
        vars + "constraint int_lin_eq([1, 2], [x, y, z], 3);\nsolve satisfy;\n",
        "Arguments 1 and 2 of constraint int_lin_eq are arrays of different lengths; execution aborted");
    assertModelError(
        vars + "constraint int_lin_le([], [x, y, z], 3);\nsolve satisfy;\n",
        "Arguments 1 and 2 of constraint int_lin_le are arrays of different lengths; execution aborted");
    assertModelError(
        vars + "constraint int_lin_ne([1, 2, -1], [x, y, z, z], 2);\nsolve satisfy;\n",
        "Arguments 1 and 2 of constraint int_lin_ne are arrays of different lengths; execution aborted");
  }

  @Test
  void flattenedMatricesWhoseSizesDoNotDivideAreAnErrorOfTheModel() throws IOException {
    // a negative number of vectors, lists, columns or dimensions threw NegativeArraySizeException
    // out of the run, 0 an ArithmeticException printed as an overflow, a huge one ran out of
    // memory, and a number that does not divide the array dropped its last elements silently
    String vars = "var 0..1: x :: output_var;\nvar 0..1: y;\nvar 0..1: z;\n";
    String bools = "var bool: a :: output_var;\nvar bool: b;\n";
    assertModelError(
        vars + "constraint jacop_lex_chain_less_int([x, y], 0);\nsolve satisfy;\n",
        "jacop_lex_chain_less_int: 2 elements do not split into 0 vectors");
    assertModelError(
        vars + "constraint jacop_lex_chain_lesseq_int([x, y, z], 2);\nsolve satisfy;\n",
        "jacop_lex_chain_lesseq_int: 3 elements do not split into 2 vectors");
    assertModelError(
        vars + "constraint jacop_lex_chain_lesseq_int([x, y, z], 2147483647);\nsolve satisfy;\n",
        "jacop_lex_chain_lesseq_int: 3 elements do not split into 2147483647 vectors");
    assertModelError(
        bools + "constraint jacop_lex_chain_less_bool([a, b], -1);\nsolve satisfy;\n",
        "jacop_lex_chain_less_bool: the number of vectors is negative");
    assertModelError(
        vars + "constraint jacop_all_different_lists([x, y], -1);\nsolve satisfy;\n",
        "jacop_all_different_lists: the number of lists is negative");
    assertModelError(
        vars
            + "constraint jacop_all_different_lists_except([x, y], 1, [0, 1, 0]);\n"
            + "solve satisfy;\n",
        "jacop_all_different_lists_except: 3 elements do not split into excluded tuples of length 2");
    assertModelError(
        vars + "constraint jacop_symmetric_gcc([x, y], -1, [y], [z]);\nsolve satisfy;\n",
        "jacop_symmetric_gcc: the number of columns is negative");
    assertModelError(
        vars + "constraint jacop_diffn_k([x, y], [z, z], -1, true);\nsolve satisfy;\n",
        "jacop_diffn_k: the number of dimensions is negative");
    assertModelError(
        vars + "constraint jacop_diffn_k([x, y], [z, z], 0, true);\nsolve satisfy;\n",
        "jacop_diffn_k: 2 elements do not split into boxes of 0 dimensions");
    // boxes of no dimensions are an error of the model even without boxes; no vectors form a chain
    assertModelError(
        vars + "constraint jacop_diffn_k([], [], 0, true);\nsolve satisfy;\n",
        "jacop_diffn_k: the number of dimensions is not positive");
    assertEquals(
        "x = 0;\n----------\nx = 1;\n----------\n==========\n",
        run(vars + "constraint jacop_lex_chain_less_int([], 0);\nsolve satisfy;\n", "-a")[0]);
  }

  @Test
  void parallelArraysOfDifferentLengthsAreAnErrorOfTheModel() throws IOException {
    // arrays with one entry per task, item or value threw ArrayIndexOutOfBoundsException when one
    // was shorter ("JaCoP internal error"), or were cut to the shortest without a word
    String vars = "var 0..3: x :: output_var;\nvar 0..3: y;\nvar 1..2: d;\nvar bool: b;\n";
    assertModelError(
        vars + "constraint jacop_cumulative([x, y], [d], [d, d], 2);\nsolve satisfy;\n",
        "Arguments 1 and 2 of constraint jacop_cumulative are arrays of different lengths; execution aborted");
    assertModelError(
        vars + "constraint jacop_if_then_else_int([b], [x, y], 1);\nsolve satisfy;\n",
        "Arguments 1 and 2 of constraint jacop_if_then_else_int are arrays of different lengths; execution aborted");
    assertModelError(
        vars + "constraint jacop_sort([x, y], [y]);\nsolve satisfy;\n",
        "Arguments 1 and 2 of constraint jacop_sort are arrays of different lengths; execution aborted");
    assertModelError(
        vars
            + "constraint jacop_global_cardinality_closed([x, y], [0, 1, 2, 3], [x, y]);\n"
            + "solve satisfy;\n",
        "Arguments 2 and 3 of constraint jacop_global_cardinality_closed are arrays of different lengths; execution aborted");
    assertModelError(
        vars + "constraint jacop_knapsack([1, 2], [1], x, y, [d, d]);\nsolve satisfy;\n",
        "Arguments 1 and 2 of constraint jacop_knapsack are arrays of different lengths; execution aborted");
    // a knapsack without items has no weight and no profit (Knapsack threw on it)
    assertEquals(
        "x = 0;\n----------\n==========\n",
        run(vars + "constraint jacop_knapsack([], [], x, y, []);\nsolve satisfy;\n", "-a")[0]);
  }

  @Test
  void automataWithSizesOrStatesOutOfRangeAreAnErrorOfTheModel() throws IOException {
    // a negative number of states threw NegativeArraySizeException out of the run, 2^31 - 1 states
    // ran out of memory, and a start, next or final state outside the states, or a table shorter
    // than Q x S, threw ArrayIndexOutOfBoundsException ("JaCoP internal error")
    String vars = "var 0..1: x :: output_var;\nvar 0..1: y;\nvar 0..9: c;\n";
    String[][] cases = {
      {
        "jacop_regular([x, y], -1, 2, [1, 2, 2, 1], 1, {1}, 0)",
        "the number of states is not positive"
      },
      {
        "jacop_regular([x, y], 2147483647, 2, [1, 2, 2, 1], 1, {1}, 0)",
        "the transition table has 4 elements, not 2147483647 x 2 entries"
      },
      {
        "jacop_regular([x, y], 2, 2, [1, 2, 2, 1], 3, {1}, 0)",
        "the start state 3 is not a state 1..2"
      },
      {
        "jacop_regular_set([x, y], 2, 0..1, [1, 3, 2, 1], 1, {1}, 0)",
        "the next state 3 is not a state 0..2"
      },
      {
        "jacop_regular_set([x, y], 2, 0..1, [1, 2, 2, 1], 1, {0}, 0)",
        "a final state is not a state 1..2"
      },
      {
        "jacop_cost_regular([x, y], 2, 2, [1, 2, 2, 1], 1, {1}, [0, 1, 1], c)",
        "the cost table has 3 elements, not one cost per transition"
      },
      {
        "jacop_regular_nfa([x, y], 2, 0..1, [{1}, {2}, {2}, {1, 2}], 1, {1}, 1, 0, 2147483647)",
        "the transition table has 4 elements, not 2 x 2147483647 entries"
      }
    };
    for (String[] c : cases) {
      String name = c[0].substring(0, c[0].indexOf('('));
      assertModelError(vars + "constraint " + c[0] + ";\nsolve satisfy;\n", name + ": " + c[1]);
    }
  }

  @Test
  void diagramsTablesAndNetworksWithIndicesOutOfRangeAreAnErrorOfTheModel() throws IOException {
    // an edge, a scope or an arc beyond its nodes, positions or balances, and a negative length,
    // threw ArrayIndexOutOfBoundsException ("JaCoP internal error") or NegativeArraySizeException
    // out of the run; a network without arcs threw NoSuchElementException
    String vars = "var 0..3: x :: output_var;\nvar 0..3: y;\nvar 0..30: p;\n";
    assertModelError(
        vars
            + "constraint jacop_mdd([x, y], [1, 2], [1, 1, 2, 3], [{0}, {1}, {0, 1}, {2}],"
            + " [2, 3, 0, 0]);\nsolve satisfy;\n",
        "Constraint ExtensionalSupportMdd has edge 2 outside nodes 1..2");
    assertModelError(
        vars
            + "constraint jacop_chance_table([x, y], [-1, 1], [1, 2, 2], [2, 1], [0, 1, 1, 0, 2],"
            + " [1, 2], [1, 1, 2], [1, 1], p);\nsolve satisfy;\n",
        "jacop_chance_table: arrays of the wrong length");
    assertModelError(
        vars
            + "constraint jacop_chance_table([x, y], [2, 1], [1, 2, 3], [2, 1], [0, 1, 1, 0, 2],"
            + " [1, 2], [1, 1, 2], [1, 1], p);\nsolve satisfy;\n",
        "jacop_chance_table: a position, a table index or a weight is out of range");
    assertModelError(
        vars
            + "constraint jacop_networkflow([1, 2, 2], [x, y], [1, 1], [1, -1], p);\n"
            + "solve satisfy;\n",
        "jacop_networkflow: arc has 3 elements, not two nodes per flow");
    // a network without arcs carries no flow and costs nothing
    assertEquals(
        "x = 0;\n----------\n==========\n",
        run(vars + "constraint jacop_networkflow([], [], [], [0], x);\nsolve satisfy;\n", "-a")[0]);
  }

  @Test
  void geostWithSizesThatDoNotAgreeIsAnErrorOfTheModel() throws IOException {
    // a negative number of dimensions threw NegativeArraySizeException out of the run, 2^31 - 1
    // ran out of memory, arrays that do not split into k dimensions, a shape outside the boxes or
    // a bounding box of the wrong length threw ArrayIndexOutOfBoundsException ("JaCoP internal
    // error"), and an empty shape NullPointerException
    String vars =
        "var 0..3: x :: output_var;\nvar 0..3: y;\nvar 0..3: z;\nvar 0..3: w;\n"
            + "var 1..2: k1;\nvar 1..2: k2;\n";
    String objects = "[x, y, z, w], [k1, k2]";
    String[][] cases = {
      {
        "jacop_geost(-1, [1, 1, 2, 1], [0, 0, 0, 0], [{1}, {2}], " + objects + ")",
        "the number of dimensions is negative"
      },
      {
        "jacop_geost(3, [1, 1, 2, 1], [0, 0, 0, 0], [{1}, {2}], " + objects + ")",
        "4 elements do not split into boxes of 3 dimensions"
      },
      {
        "jacop_geost(2, [1, 1, 2, 1], [0, 0, 0, 0], [{}, {2}], " + objects + ")",
        "the shape 1 is not a set of boxes 1..2"
      },
      {
        "jacop_geost(2, [1, 1, 2, 1], [0, 0, 0, 0], [{1}, {3}], " + objects + ")",
        "the shape 2 is not a set of boxes 1..2"
      },
      {
        "jacop_geost_bb(2, [1, 1, 2, 1], [0, 0, 0, 0], [{1}, {2}], " + objects + ", [0], [4, 4])",
        "l has 1 elements, not one bound per dimension"
      }
    };
    for (String[] c : cases) {
      String name = c[0].substring(0, c[0].indexOf('('));
      assertModelError(vars + "constraint " + c[0] + ";\nsolve satisfy;\n", name + ": " + c[1]);
    }
    // no objects: nothing overlaps (Geost threw on it)
    assertEquals(
        "x = 0;\n----------\n==========\n",
        run(
            "var 0..0: x :: output_var;\n"
                + "constraint jacop_geost_bb(0, [], [], [], [], [], [], []);\nsolve satisfy;\n",
            "-a")[0]);
  }

  @Test
  void tablesWhoseTuplesDoNotFitTheVariablesAreAnErrorOfTheModel() throws IOException {
    // a table of 5 values on 2 variables threw ArrayIndexOutOfBoundsException in
    // PermutationElementSums ("JaCoP internal error"); the reified tables cut the last tuple
    String vars = "var 0..3: x :: output_var;\nvar 0..3: y;\nvar bool: b;\n";
    assertModelError(
        vars + "constraint jacop_table_int([x, y], [0, 0, 1, 1, 1]);\nsolve satisfy;\n",
        "jacop_table_int: 5 elements do not split into tuples of 2 values");
    assertModelError(
        vars + "constraint jacop_table_int_reif([x, y], [0, 0, 1], b);\nsolve satisfy;\n",
        "jacop_table_int_reif: 3 elements do not split into tuples of 2 values");
    // a table without tuples holds for no assignment, a negative one for all
    assertTrue(
        run(vars + "constraint jacop_table_int([x, y], []);\nsolve satisfy;\n")[0].endsWith(
            "=====UNSATISFIABLE=====\n"));
    assertEquals(
        4,
        solveAll(vars + "constraint jacop_negative_table_int([x], []);\nsolve satisfy;\n").size());
  }

  @Test
  void aChannelWithoutABooleanPerValueIsAnErrorOfTheModel() throws IOException {
    // ChannelReif listed the values of 0..1000000000 before it compared their number with the
    // Booleans, and ran out of memory
    assertModelError(
        "var 0..3: x :: output_var;\nvar bool: a;\nvar bool: b;\n"
            + "constraint jacop_channel(x, [a, b], 0..1000000000);\nsolve satisfy;\n",
        "jacop_channel: b has 2 elements, not one Boolean per value");
  }

  @Test
  void aSpanningTreeOfMoreNodesThanItsEdgesSpanFails() throws IOException {
    // jacop_wst and jacop_dwst made one variable per node: 2^31 - 1 nodes ran out of memory, and a
    // negative number threw NegativeArraySizeException out of the run
    String model =
        "var bool: e1;\nvar bool: e2;\nvar 0..9: k :: output_var;\n"
            + "constraint jacop_wst(%d, [1, 2], [2, 3], [1, 1], [e1, e2], k);\nsolve satisfy;\n";
    assertEquals(
        "=====UNSATISFIABLE=====\n",
        run(String.format(model, 2147483647))[0].replace(
            "%% problem detected for jacop_wst\n", ""));
    assertEquals("k = 2;\n----------\n==========\n", run(String.format(model, 3), "-a")[0]);
    assertModelError(String.format(model, -1), "jacop_wst: the number of nodes is negative");
  }

  @Test
  void amongAHugeSetIsPostedAtOnce() throws IOException {
    // the set was copied value by value: 15 s for 0..1000000000 before the search started
    long start = System.nanoTime();
    String out =
        run(
            "var 0..3: x :: output_var;\nvar 0..3: y;\nvar 0..1: n;\n"
                + "constraint jacop_among([x, y], 0..1000000000, n);\nsolve satisfy;\n")[0];
    assertTrue(out.endsWith("=====UNSATISFIABLE=====\n"), out);
    assertTrue(System.nanoTime() - start < 5_000_000_000L, "among took more than 5 s");
  }

  @Test
  void aNegativeBinCapacityFails() throws IOException {
    // the load of a bin with capacity -1 was the empty domain 0..-1, on which Binpacking threw
    // ArrayIndexOutOfBoundsException ("JaCoP internal error"); even an empty bin exceeds it
    String out =
        run(
            "var 1..2: x :: output_var;\nvar 1..2: y;\n"
                + "constraint jacop_bin_packing_capacity([x, y], [-1, 4], [1, 2], 1);\n"
                + "solve satisfy;\n")[0];
    assertTrue(out.endsWith("=====UNSATISFIABLE=====\n"), out);
    assertEquals(0, lastStatus);
  }

  // x = y and x < y over floats, when a = 1: each pass of the two moves a bound by one ulp, so
  // the propagation that fails takes about 2^62 passes
  private static final String FLOAT_CRAWL =
      "var 0..1: a :: output_var;\nvar bool: b;\nvar 0.0..1.0: f;\nvar 0.0..1.0: g;\n"
          + "constraint int_eq_reif(a, 1, b);\nconstraint float_eq_reif(f, g, b);\n"
          + "constraint float_lt_reif(f, g, b);\n";

  // the run ends within a few seconds of -t 1000, and without a proof
  private void assertEndsAtTheTimeOut(String model, String... options) {
    String[] args = Arrays.copyOf(options, options.length + 2);
    args[options.length] = "-t";
    args[options.length + 1] = "1000";
    String out =
        assertTimeoutPreemptively(
            Duration.ofSeconds(60),
            () -> {
              long start = System.nanoTime();
              String o = run(model, args)[0];
              long millis = (System.nanoTime() - start) / 1_000_000;
              assertTrue(millis < 10_000, millis + " ms");
              return o;
            });
    // a propagation cut at the time-out proves nothing, so the search may still reach a solution
    // of another branch before it reads the clock: no answer or a solution, never a proof
    assertTrue(out.contains("=====UNKNOWN=====\n") || out.contains("----------\n"), out);
    assertFalse(out.contains("=====UNSATISFIABLE====="), out);
    assertFalse(out.contains("=========="), out);
  }

  @Test
  void freeSearchStopsAPropagationAtTheTimeOut() {
    // FreeSearch read the clock at its nodes only: the propagation of a = 1 ran for minutes
    // in process (the command line watchdog ended it at -t + 1 s)
    withoutFloatStalls(() -> assertEndsAtTheTimeOut(FLOAT_CRAWL + "solve maximize a;\n"));
  }

  @Test
  void probingStopsAPropagationAtItsBudget() {
    // a probe of presolve propagated without a deadline: probing b = 1 ran for minutes in process
    withoutFloatStalls(
        () ->
            assertEndsAtTheTimeOut(
                FLOAT_CRAWL
                    + "solve :: int_search([a], input_order, indomain_max, complete) minimize a;\n",
                "--presolve",
                "on"));
  }

  // the float crawl moves its bounds by an ulp per pass, which the stall of float narrowings
  // (FloatDomain.stallLimit) ends after a thousand passes
  private void withoutFloatStalls(Runnable test) {
    int limit = FloatDomain.stallLimit();
    FloatDomain.setStallLimit(Integer.MAX_VALUE);
    try {
      test.run();
    } finally {
      FloatDomain.setStallLimit(limit);
    }
  }

  @Test
  void diffnHandleProbingStopsAPropagationAtTheTimeOut() {
    // the probes of the presence handles of a non-strict diffn_k propagated without a deadline:
    // the probe a = 0 ran for minutes in process
    assertEndsAtTheTimeOut(
        "predicate jacop_diffn_k(array [int] of var int: posn, array [int] of var int: size,"
            + " int: k, bool: strict);\n"
            + "var 0..1: a :: output_var;\nvar 0..2: l;\nvar 0..2: m;\nvar bool: b;\n"
            + "var 0.0..1.0: f;\nvar 0.0..1.0: g;\narray [1..6] of var 0..3: p;\n"
            + "constraint int_eq_reif(a, 0, b);\nconstraint float_eq_reif(f, g, b);\n"
            + "constraint float_lt_reif(f, g, b);\n"
            + "constraint jacop_diffn_k(p, [a, l, m, 1, 1, 1], 3, false);\nsolve satisfy;\n");
  }

  // x + 1 <= y and y <= x when a = 1: the bounds of x and y move by one per pass (the variables
  // of a crawl, then its constraints)
  private static String crawlVariables(String a) {
    StringBuilder b = new StringBuilder();
    for (String v : new String[] {"x", "y", "z"}) {
      b.append("var 0..500000000: ").append(v).append(a).append(";\n");
    }
    for (String v : new String[] {"t", "u", "v"}) {
      b.append("var bool: ").append(v).append(a).append(";\n");
    }
    return b.toString();
  }

  private static String crawlConstraints(String a) {
    return ("constraint int_eq_reif(A, 1, tA);\nconstraint int_plus(xA, 1, zA);\n"
            + "constraint int_le_reif(zA, yA, uA);\nconstraint int_le_reif(yA, xA, vA);\n"
            + "constraint bool_clause([uA], [tA]);\nconstraint bool_clause([vA], [tA]);\n")
        .replace("A", a);
  }

  @Test
  void presolveStopsARootPropagationAtTheTimeOut() {
    // presolve propagated the values it derived at the root without a deadline: one of a and b is
    // 1, and its crawl ran for minutes in process
    assertEndsAtTheTimeOut(
        "var 0..1: a :: output_var;\nvar 0..1: b :: output_var;\n"
            + crawlVariables("a")
            + crawlVariables("b")
            + crawlConstraints("a")
            + crawlConstraints("b")
            + "constraint int_ne(a, b);\nsolve satisfy;\n",
        "--presolve",
        "on");
  }

  @Test
  void binCompletionStopsAPropagationAtTheTimeOut() {
    // the dives before the solver of free LCG search propagated without a deadline: with the
    // objective at its bound 1, x + 1 <= y and y <= x moved the bounds by one per pass, for minutes
    // in process
    assertEndsAtTheTimeOut(
        "predicate jacop_bin_packing_capacity(array [int] of var int: bin, array [int] of int: cap,"
            + " array [int] of int: w, int: min_bin);\n"
            + "var 1..3: b1 :: output_var;\nvar 1..3: b2 :: output_var;\n"
            + "var 1..3: b3 :: output_var;\nvar 1..3: cost :: output_var;\n"
            + "var 0..500000000: x;\nvar 0..500000000: y;\nvar 0..500000000: z;\n"
            + "constraint jacop_bin_packing_capacity([b1, b2, b3], [10, 10, 10], [3, 3, 3], 1);\n"
            + "constraint int_le(b1, cost);\nconstraint int_le(b2, cost);\n"
            + "constraint int_le(b3, cost);\nconstraint int_plus(x, 1, z);\n"
            + "constraint int_lin_le([1, -1, -600000000], [z, y, cost], -600000000);\n"
            + "constraint int_lin_le([1, -1, -600000000], [y, x, cost], -600000000);\n"
            + "solve minimize cost;\n",
        "-f",
        "--lcg",
        "on");
  }

  @Test
  void countValuesBoundsBelowTheIntegersCountsFromZero() throws IOException {
    // the circuit cost detector made a counter of domain -2^31..2 for the lower bound -2^31, on
    // which lazy clause generation split its domain and threw IllegalStateException; 52 of the
    // 81 assignments have at most two 0s and one or two 1s
    String model =
        "predicate jacop_count_values_bounds(array [int] of var int: x, array [int] of int: cover,"
            + " array [int] of int: lbound, array [int] of int: ubound);\n"
            + "array [1..4] of var 0..2: x :: output_array([1..4]);\n"
            + "constraint jacop_count_values_bounds(x, [0, 1], [-2147483648, 1], [2, 2]);\n"
            + "solve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "-a", "--lcg", lcg)[0];
      assertEquals(52, out.split("----------", -1).length - 1, out);
      assertTrue(out.endsWith("==========\n"), out);
    }
  }

  @Test
  void geostBoxesNearTheEndOfTheIntegers() throws IOException {
    // geost_bb with l = -2^31 computed u - l with overflow and failed (960 solutions); a size or
    // an offset of 2^31 - 1 made the sweep of Geost loop for ever (240 and 116 solutions, the boxes
    // that do not fit in the bounding box removed first); without a bounding box a size of 2^31 - 1
    // gave 996 solutions instead of 708, and a negative size, which the MiniZinc library sends to
    // its decomposition, was taken as a box: both are errors of the model
    String vars =
        "array [1..4] of var 0..3: x :: output_array([1..4]);\n"
            + "array [1..2] of var 1..2: k :: output_array([1..2]);\n";
    String[][] counted = {
      {"[1, 1, 1, 1], [0, 0, 0, 0]", ", [-2147483648, 0], [2147483647, 10]", "960"},
      {"[1, 1, 2, 2147483647], [0, 0, 0, 0]", ", [0, 0], [4, 4]", "240"},
      {"[1, 1, 2, 1], [2147483647, 0, 0, 0]", ", [0, 0], [4, 4]", "116"}
    };
    for (String[] c : counted) {
      String model =
          vars
              + "constraint jacop_geost_bb(2, "
              + c[0]
              + ", [{1}, {2}], x, k"
              + c[1]
              + ");\nsolve satisfy;\n";
      String out =
          assertTimeoutPreemptively(Duration.ofSeconds(60), () -> run(model, "-a", "--lcg", "off"))[
              0];
      assertEquals(Integer.parseInt(c[2]), out.split("----------", -1).length - 1, c[0]);
      assertTrue(out.endsWith("==========\n"), out);
    }
    assertModelError(
        vars
            + "constraint jacop_geost(2, [1, 1, 2, 2147483647], [0, 0, 0, 0], [{1}, {2}], x, k);\n"
            + "solve satisfy;\n",
        "jacop_geost: box 2 of object 1 reaches beyond the integers");
    assertModelError(
        vars
            + "constraint jacop_geost(2, [-1, 1, 2, 1], [0, 0, 0, 0], [{1}, {2}], x, k);\n"
            + "solve satisfy;\n",
        "jacop_geost: box 1 has the negative size -1");
  }

  @Test
  void lcgPeakDepthCountsDecisionsOnly() throws IOException {
    // peakDepth counted the level of the assumptions as well, nodes only the decisions: a 0/1
    // knapsack solved by one decision printed nodes=1 and peakDepth=2
    int[] w = {25, 47, 44, 18, 33, 48, 40, 50, 47, 14, 48, 10, 40, 26};
    int[] v = {45, 24, 22, 55, 40, 44, 45, 40, 35, 50, 19, 24, 50, 19};
    StringBuilder model = new StringBuilder();
    StringJoiner xs = new StringJoiner(",");
    StringJoiner ws = new StringJoiner(",");
    StringJoiner vs = new StringJoiner(",");
    for (int i = 0; i < w.length; i++) {
      model.append("var 0..1: x").append(i).append(" :: output_var;\n");
      xs.add("x" + i);
      ws.add(String.valueOf(w[i]));
      vs.add(String.valueOf(v[i]));
    }
    model
        .append("var 0..1000: obj :: output_var;\n")
        .append("constraint int_lin_le([" + ws + "],[" + xs + "],245);\n")
        .append("constraint int_lin_eq([" + vs + ",-1],[" + xs + ",obj],0);\n")
        .append("solve maximize obj;\n");
    for (String[] options : new String[][] {{"--lcg", "on", "-f", "-s"}, {"--lcg", "on", "-s"}}) {
      String out = run(model.toString(), options)[0];
      assertTrue(out.contains("obj = 353;\n"), out);
      assertTrue(statistic(out, "peakDepth") <= statistic(out, "nodes"), out);
    }
  }

  @Test
  void verboseObjectiveOfAFloatIsTheValuePrinted() throws IOException {
    // -v printed the lower bound of the float objective, the solution the middle of its interval
    for (String goal : new String[] {"minimize", "maximize"}) {
      String out =
          run(
              "var 0.0..10.0: f :: output_var;\nvar 1.3..2.3: g;\n"
                  + "constraint float_times(g, g, f);\nsolve "
                  + goal
                  + " f;\n",
              "-v",
              "--lcg",
              "off")[0];
      int at = out.lastIndexOf("f = ");
      assertTrue(at >= 0, out);
      String printed = out.substring(at + 4, out.indexOf(';', at));
      String key = "%%%mzn-stat: objective=";
      int stat = out.lastIndexOf(key);
      assertTrue(stat >= 0, out);
      String objective = out.substring(stat + key.length(), out.indexOf('\n', stat));
      assertEquals(Double.parseDouble(printed), Double.parseDouble(objective), out);
    }
  }

  @Test
  void theStatisticsOfAModelThatFailsAtTheRootEndTheirBlock() throws IOException {
    // a model that failed while it was built printed variables, propagators and propagations
    // without the %%%mzn-stat-end that closes every other block of statistics
    String model =
        "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\n"
            + "constraint int_lt(x, y);\nconstraint int_lt(y, x);\nsolve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "-s", "--lcg", lcg)[0];
      assertTrue(out.startsWith("=====UNSATISFIABLE=====\n"), out);
      int propagations = out.indexOf("%%%mzn-stat: propagations=");
      assertTrue(propagations >= 0, out);
      String rest = out.substring(out.indexOf('\n', propagations) + 1);
      assertTrue(rest.startsWith("%%%mzn-stat-end\n"), out);
    }
  }

  @Test
  void constantsBeyondTheIntegersAreNoVariablesWithoutTheirValue() throws IOException {
    // a constant beyond MAX_INT became a variable c..c, whose SmallDenseDomain above 2^31 - 64
    // does not contain c: the clausal compilation of int_le(x, 2147483646) and the reified
    // comparisons, and alldifferent, reported unsatisfiable; where a variable is expected, the
    // constraints expect domains within the range and may fail (value_precede_chain), which now
    // proves nothing
    for (String c :
        new String[] {
          "int_le(x, 2147483646)",
          "int_ne(x, 2147483647)",
          "int_eq_reif(x, 2147483646, b)",
          "int_lt_reif(2147483647, x, b)",
          "int_le_imp(x, -2147483648, b)"
        }) {
      String model =
          "var 0..3: x :: output_var;\nvar bool: b :: output_var;\nconstraint "
              + c
              + ";\nsolve satisfy;\n";
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "--lcg", lcg)[0];
        assertTrue(out.contains("----------"), c + " --lcg " + lcg + ": " + out);
      }
    }
    String vars = "var 0..3: x :: output_var;\nvar 0..3: y :: output_var;\nvar 1..4: n;\n";
    for (String c :
        new String[] {
          "jacop_alldiff([2147483647, x, y])",
          "jacop_value_precede_chain_int([0, 1, 2], [-2147483648, x, y])"
        }) {
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(vars + "constraint " + c + ";\nsolve satisfy;\n", "--lcg", lcg)[0];
        assertFalse(out.contains("UNSATISFIABLE"), c + " --lcg " + lcg + ": " + out);
      }
    }
    // the constant of a linear row lies beyond the range and is solved as before
    String out =
        run(
            "var 0..536870909: x :: output_var;\nvar 0..536870909: y :: output_var;\n"
                + "constraint int_lin_eq([1, 1], [x, y], 600000000);\n"
                + "constraint int_le(500000000, x);\nsolve satisfy;\n",
            "--lcg",
            "off")[0];
    assertTrue(out.contains("----------"), out);
  }

  @Test
  void anEnumerationOfANarrowedModelIsCompleteOnlyWhenNoSolutionIsCut() throws IOException {
    // x in 536870908..536870911 is narrowed to ..536870909: the solutions 536870910 and
    // 536870911 were cut, but -a printed "==========", since a solution moved to the end of the
    // range is one for satisfiability; an enumeration misses the moved ones
    String cut =
        "var 536870908..536870911: x :: output_var;\nconstraint int_lt(1, x);\nsolve satisfy;\n";
    String kept = "var 0..1073741824: x :: output_var;\nconstraint int_le(x, 3);\nsolve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(cut, "-a", "--lcg", lcg)[0];
      assertEquals(2, out.split("----------", -1).length - 1, out);
      assertFalse(out.contains("=========="), out);
      out = run(kept, "-a", "--lcg", lcg)[0];
      assertEquals(4, out.split("----------", -1).length - 1, out);
      assertTrue(out.endsWith("==========\n"), out);
    }
  }

  @Test
  void localSearchBeforeTheSolverStartsFromThePropagatedRoot() throws IOException {
    // local search opened a level of its own while the linear relaxation, queued since its
    // imposition, had not run: removing the level dropped it from the queue, so the relaxation
    // took its first solve, whose bounds its cuts take as the root's, above the root. The root's
    // pending propagation now runs before each phase that opens a level (asserted under -ea)
    String model =
        "var 0..5: x0 :: output_var;\n"
            + "var 0..8: x1 :: output_var;\n"
            + "var 0..7: x2 :: output_var;\n"
            + "var 0..8: x3 :: output_var;\n"
            + "var 0..3: x4 :: output_var;\n"
            + "var 0..5: x5 :: output_var;\n"
            + "var 0..1000: z :: output_var;\n"
            + "constraint int_lin_le([6,9,5,8,5,5],[x0,x1,x2,x3,x4,x5],30);\n"
            + "constraint int_lin_le([3,1,8,9,5,6],[x0,x1,x2,x3,x4,x5],41);\n"
            + "constraint int_lin_le([5,8,5,9,6,6],[x0,x1,x2,x3,x4,x5],28);\n"
            + "constraint int_lin_eq([1,-1],[x5,x2],1);\n"
            + "constraint int_lin_eq([7,6,3,8,6,6,-1],[x0,x1,x2,x3,x4,x5,z],0);\n"
            + "solve :: int_search([x0,x1,x2,x3,x4,x5], input_order, indomain_min, complete)"
            + " maximize z;\n";
    for (String[] options :
        new String[][] {
          {"-f", "--lp", "on", "--free-config", "ls=0.2,ls-max=300"},
          {"-f", "--lp", "on", "--lcg", "off", "--free-config", "ls=0.2,ls-max=300"},
          {"-f", "--lp", "on", "--free-config", "pump=1,ls=0.2,ls-max=300"}
        }) {
      String out = run(model, options)[0];
      assertTrue(
          out.contains("z = 34;\n----------\n=========="), String.join(" ", options) + ": " + out);
    }
  }

  @Test
  void geostPlacesObjectsAtTheEndsOfTheIntegerRange() throws IOException {
    // an origin at MIN_INT, or a box ending at MAX_INT + 1, made the model unsatisfiable: Geost
    // took the coordinate for its marker of "no feasible position"
    for (String origin : new String[] {"-536870910, y1, x2, y2", "x1, y1, x2, 536870909"}) {
      String model =
          "var 0..1: x1 :: output_var;\nvar 0..1: y1 :: output_var;\n"
              + "var 0..1: x2 :: output_var;\nvar 0..1: y2 :: output_var;\n"
              + "var 1..2: k1 :: output_var;\nvar 1..2: k2 :: output_var;\n"
              + "constraint jacop_geost(2, [1, 1, 2, 1], [0, 0, 0, 0], [{1}, {2}], ["
              + origin
              + "], [k1, k2]);\nsolve satisfy;\n";
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "-a", "--lcg", lcg)[0];
        // the boxes never meet: every assignment of the 6 variables is a solution
        assertEquals(64, out.split("----------", -1).length - 1, origin + " " + out);
        assertTrue(out.endsWith("==========\n"), out);
      }
    }
  }

  @Test
  void networkFlowWithAnArcOfWeightMinIntIsSatisfiable() throws IOException {
    // the artificial arcs of the network simplex cost 100000, less than the arc of weight
    // MIN_INT, and the optimum kept flow on them: the network was found infeasible
    String model =
        "var 0..3: f1 :: output_var;\nvar 0..3: f2 :: output_var;\nvar 0..3: f3 :: output_var;\n"
            + "var 0..3: w1 :: output_var;\nvar 0..3: w2 :: output_var;\n"
            + "var 0..30: k :: output_var;\n"
            + "constraint jacop_networkflow([1, 2, 2, 3, 1, 3], [f1, f2, f3], [w1, w2, -536870910],"
            + " [1, 0, -1], k);\nsolve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "-a", "--lcg", lcg)[0];
      // f1 = f2 = 1, f3 = 0 and k = w1 + w2
      assertEquals(16, out.split("----------", -1).length - 1, out);
      assertTrue(out.endsWith("==========\n"), out);
    }
  }

  @Test
  void stockingCostWithAPeriodBelowTheIntegersPrintsNoSolution() throws IOException {
    // order 1 produced at -2^31 for a due date of 1 costs 2^31 + 1 > 30; due - x wrapped in int,
    // and x2 = 1, x3 = 3, k = 0 was printed as a solution
    String model =
        "var 0..3: x2 :: output_var;\nvar 0..3: x3 :: output_var;\nvar 0..30: k :: output_var;\n"
            + "constraint jacop_stocking_cost([-2147483648, x2, x3], [1, 2, 3], [1, 1, 1], k, 1);\n"
            + "solve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "-a", "--lcg", lcg)[0];
      assertFalse(out.contains("----------"), out);
      assertTrue(out.contains("=====UNKNOWN====="), out);
    }
  }

  @Test
  void nvalueWithAConstantBeyondTheIntegersFindsAllSolutions() throws IOException {
    // Values restricted the constant 536870910 to 536870910..MAX_INT, an empty interval, and an
    // assertion failed (IllegalStateException). Every solution has n = |{c, x2, x3}|: 16 of them,
    // and the search, over a constant beyond the range, is reported neither complete nor UNSAT
    for (String c : new String[] {"536870910", "2147483647"}) {
      String model =
          "var 0..3: x2 :: output_var;\nvar 0..3: x3 :: output_var;\nvar 1..4: n :: output_var;\n"
              + "constraint jacop_nvalue(n, ["
              + c
              + ", x2, x3]);\nsolve satisfy;\n";
      Set<String> expected = new TreeSet<>();
      for (int x2 = 0; x2 <= 3; x2++) {
        for (int x3 = 0; x3 <= 3; x3++) {
          expected.add(x2 + " " + x3 + " " + (x2 == x3 ? 2 : 3));
        }
      }
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "-a", "--lcg", lcg)[0];
        assertFalse(out.contains("=========="), out);
        assertFalse(out.contains("UNSATISFIABLE"), out);
        Set<String> found = new TreeSet<>();
        int count = 0;
        for (String sol : out.split("----------")) {
          Matcher m = Pattern.compile("x2 = (\\d+);\\s*x3 = (\\d+);\\s*n = (\\d+);").matcher(sol);
          if (m.find()) {
            found.add(m.group(1) + " " + m.group(2) + " " + m.group(3));
            count++;
          }
        }
        assertEquals(16, count, out);
        assertEquals(expected, found, out);
      }
    }
  }

  @Test
  void alldifferentOptWithTheConstantIntegerMaxValueFindsAllSolutions() {
    // the filter of AlldifferentExcept looped over the values of a domain ending at
    // Integer.MAX_VALUE with an int, which wrapped: -a never ended. 120 solutions, the 60 with
    // b3 = true holding the constant 2147483647
    String model =
        "var 0..3: x1 :: output_var;\nvar 0..3: x2 :: output_var;\n"
            + "var bool: b1 :: output_var;\nvar bool: b2 :: output_var;\n"
            + "var bool: b3 :: output_var;\n"
            + "constraint jacop_alldifferent_opt([x1, x2, 2147483647], [b1, b2, b3]);\n"
            + "solve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out =
          assertTimeoutPreemptively(Duration.ofSeconds(60), () -> run(model, "-a", "--lcg", lcg))[
              0];
      assertEquals(120, out.split("----------", -1).length - 1, out);
    }
  }

  @Test
  void alldifferentOptWithDomainsAtTheEndsOfTheIntegerRangeFindsAllSolutions() throws IOException {
    // the value for an absent variable was one below the smallest value, beyond IntDomain.MIN_INT
    // for a domain starting there: the model was rejected. Solution counts by brute force: the
    // value above the domains (33), a value between them (56), and no free value (15)
    int lo = IntDomain.MIN_INT;
    int hi = IntDomain.MAX_INT;
    String[] models = {
      "var "
          + lo
          + ".."
          + (lo + 2)
          + ": x1 :: output_var;\nvar "
          + lo
          + ".."
          + (lo + 2)
          + ": x2 :: output_var;\n"
          + "var bool: b1 :: output_var;\nvar bool: b2 :: output_var;\n"
          + "constraint jacop_alldifferent_opt([x1, x2], [b1, b2]);\nsolve satisfy;\n",
      "var {"
          + lo
          + ", "
          + (lo + 1)
          + "}: x1 :: output_var;\nvar {"
          + (hi - 1)
          + ", "
          + hi
          + "}: x2 :: output_var;\n"
          + "var {"
          + lo
          + ", "
          + hi
          + "}: x3 :: output_var;\n"
          + "var bool: b1 :: output_var;\nvar bool: b2 :: output_var;\nvar bool: b3 :: output_var;\n"
          + "constraint jacop_alldifferent_opt([x1, x2, x3], [b1, b2, b3]);\nsolve satisfy;\n",
      "var "
          + lo
          + ".."
          + hi
          + ": x1 :: output_var;\nvar {"
          + lo
          + ", "
          + hi
          + "}: x2 :: output_var;\n"
          + "var bool: b1 :: output_var;\nvar bool: b2 :: output_var;\n"
          + "constraint jacop_alldifferent_opt([x1, x2], [b1, b2]);\n"
          + "constraint int_le(x1, "
          + (lo + 1)
          + ");\nsolve satisfy;\n"
    };
    int[] expected = {33, 56, 15};
    for (int m = 0; m < models.length; m++) {
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(models[m], "-a", "--lcg", lcg)[0];
        assertTrue(out.contains("=========="), out);
        assertEquals(expected[m], out.split("----------", -1).length - 1, out);
      }
    }
  }

  @Test
  void theLcgSpeedCheckEndsWhenTheNumberOfSolutionsStopsTheSearch() throws Exception {
    // -n stops LCG by throwing from the solution listener: the speed check thread was only
    // interrupted when the search returned, so it went on after the run, kept the solver and
    // printed its -debug line after the run had ended
    Random rnd = new Random(5);
    StringBuilder fzn = new StringBuilder();
    int n = 14;
    for (int i = 0; i < n; i++) {
      fzn.append("var 0..9: x").append(i).append(";\n");
    }
    fzn.append("var -1000..1000: obj :: output_var;\n");
    for (int k = 0; k < 20; k++) {
      int a = rnd.nextInt(n);
      int b = (a + 1 + rnd.nextInt(n - 1)) % n;
      fzn.append("constraint int_ne(x%d,x%d);%n".formatted(a, b));
    }
    for (int k = 0; k < 6; k++) {
      StringJoiner cs = new StringJoiner(",");
      StringJoiner xs = new StringJoiner(",");
      for (int j = 0; j < 4; j++) {
        cs.add(String.valueOf(1 + rnd.nextInt(5)));
        xs.add("x" + rnd.nextInt(n));
      }
      fzn.append("constraint int_lin_le([%s],[%s],%d);%n".formatted(cs, xs, 15 + rnd.nextInt(26)));
    }
    StringJoiner cs = new StringJoiner(",");
    StringJoiner xs = new StringJoiner(",");
    for (int i = 0; i < n; i++) {
      cs.add(String.valueOf(rnd.nextInt(11) - 5));
      xs.add("x" + i);
    }
    fzn.append("constraint int_lin_eq([%s,-1],[%s,obj],0);%n".formatted(cs, xs));
    fzn.append("solve maximize obj;\n");
    Path model = tmp.resolve("speedcheck.fzn");
    Files.writeString(model, fzn.toString(), StandardCharsets.UTF_8);
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    String atReturn;
    String later;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop()
          .callMain(
              new String[] {
                "-f",
                "--lcg",
                "on",
                "-debug",
                "-n",
                "2",
                "-t",
                "20000",
                "--free-config",
                "lcg-slow-at=0.05",
                model.toString()
              });
      atReturn = out.toString(StandardCharsets.UTF_8);
      // the check comes 1 s into the search
      Thread.sleep(1500);
      later = out.toString(StandardCharsets.UTF_8);
    } finally {
      System.setOut(originalOut);
    }
    assertEquals(2, atReturn.split("----------", -1).length - 1, atReturn);
    assertEquals("", later.substring(atReturn.length()));
  }

  @Test
  void listsDifferClausesReadNoSumOfMinValueWeightsAsADifference() throws IOException {
    // int_lin_ne_imp([-2147483648, -2147483648], [p_i, p_j], 0, b) says p_i + p_j != 0, but
    // a[0] == -a[1] holds for it in int arithmetic, so DisjunctiveListsDifferDetector read it as
    // p_i != p_j and AllDifferentLists lost the 4 solutions with p_i = -p_j != 0 and q_i = q_j
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 3; i++) {
      model.append("var -1..1: p").append(i).append(" :: output_var;\n");
      model.append("var 0..1: q").append(i).append(" :: output_var;\n");
    }
    for (int b = 0; b < 6; b++) {
      model.append("var bool: b").append(b).append(";\n");
    }
    int b = 0;
    for (int i = 0; i < 3; i++) {
      for (int j = i + 1; j < 3; j++) {
        model.append("constraint int_lin_ne_imp([-2147483648,-2147483648],[p" + i + ",p" + j);
        model.append("],0,b").append(b).append(");\n");
        model.append("constraint int_ne_imp(q" + i + ",q" + j + ",b" + (b + 1) + ");\n");
        model.append("constraint bool_clause([b" + b + ",b" + (b + 1) + "],[]);\n");
        b += 2;
      }
    }
    model.append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    // brute force: p in -1..1 and q in 0..1 with p_i + p_j != 0 or q_i != q_j for every pair
    assertEquals(124, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void optionalUnaryReadsNoSumOfMinValueWeightsAsADisequality() throws IOException {
    // s_i + 2 <= s_j \/ s_j + 2 <= s_i \/ b with b -> m_i + m_j != 0, written with the weights
    // [-2147483648, -2147483648]: the precedences never hold over 0..1, the last literal always
    // does over 1..2, so all 64 assignments are solutions; read as m_i != m_j it posted unary
    // resources with optional tasks that left none
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 3; i++) {
      model.append("var 0..1: s").append(i).append(" :: output_var;\n");
      model.append("var 1..2: m").append(i).append(" :: output_var;\n");
    }
    for (int b = 0; b < 9; b++) {
      model.append("var bool: b").append(b).append(";\n");
    }
    int b = 0;
    for (int i = 0; i < 3; i++) {
      for (int j = i + 1; j < 3; j++) {
        model.append("constraint int_lin_le_imp([1,-1],[s" + i + ",s" + j + "],-2,b" + b + ");\n");
        model.append(
            "constraint int_lin_le_imp([1,-1],[s" + j + ",s" + i + "],-2,b" + (b + 1) + ");\n");
        model.append("constraint int_lin_ne_imp([-2147483648,-2147483648],[m" + i + ",m" + j);
        model.append("],0,b").append(b + 2).append(");\n");
        model.append(
            "constraint bool_clause([b" + b + ",b" + (b + 1) + ",b" + (b + 2) + "],[]);\n");
        b += 3;
      }
    }
    model.append("solve satisfy;\n");
    System.setProperty("org.jacop.fz.agreementCount", "false");
    try {
      String out = run(model.toString(), "-a", "--lcg", "off")[0];
      assertEquals(64, out.split("----------\n", -1).length - 1, out);
    } finally {
      System.clearProperty("org.jacop.fz.agreementCount");
    }
  }

  @Test
  void disjunctiveCliquesReadNoSumOfMinValueWeightsAsAPrecedence() throws IOException {
    // b -> -2147483648 * (s_i + s_j) <= 2147483647 says s_i + s_j >= 0, true over 0..1, but
    // a[0] != -a[1] failed for these weights in int arithmetic, so the detector read s_j >= s_i +
    // 1 and posted a unary resource of three unit tasks in two time points: no solution was left
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 3; i++) {
      model.append("var 0..1: s").append(i).append(" :: output_var;\n");
    }
    for (int b = 0; b < 6; b++) {
      model.append("var bool: b").append(b).append(";\n");
    }
    int b = 0;
    for (int i = 0; i < 3; i++) {
      for (int j = i + 1; j < 3; j++) {
        model.append("constraint int_lin_le_imp([-2147483648,-2147483648],[s" + i + ",s" + j);
        model.append("],2147483647,b").append(b).append(");\n");
        model.append("constraint int_lin_le_imp([-2147483648,-2147483648],[s" + j + ",s" + i);
        model.append("],2147483647,b").append(b + 1).append(");\n");
        model.append("constraint bool_clause([b" + b + ",b" + (b + 1) + "],[]);\n");
        b += 2;
      }
    }
    model.append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    assertEquals(8, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void agreementCountReadsNoSumOfMinValueWeightsAsADisequality() throws IOException {
    // b_ij <-> -2147483648 * (m_i + m_j) != 0 with every b_ij true says m_i + m_j != 0, true over
    // 1..2; read as m_i != m_j, three pairwise different values out of two made the agreement
    // count infeasible
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 3; i++) {
      model.append("var 1..2: m").append(i).append(" :: output_var;\n");
    }
    for (int b = 0; b < 3; b++) {
      model.append("var bool: b").append(b).append(";\n");
    }
    int b = 0;
    for (int i = 0; i < 3; i++) {
      for (int j = i + 1; j < 3; j++) {
        model.append("constraint int_lin_ne_reif([-2147483648,-2147483648],[m" + i + ",m" + j);
        model.append("],0,b").append(b).append(");\n");
        model.append("constraint bool_clause([b").append(b).append("],[]);\n");
        b++;
      }
    }
    model.append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    assertEquals(8, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void cardinalityReadsNoSumOfMinValueWeightsAsACounter() throws IOException {
    // -2147483648 * (count(x, 1) + y) = 0 says y = -count(x, 1); read as count(x, 1) - y = 0, the
    // redundant GCC took y as the counter of value 1 and kept only the 8 assignments without a 1
    StringBuilder model = new StringBuilder();
    StringBuilder constraints = new StringBuilder();
    for (int i = 1; i <= 3; i++) {
      model.append("var 1..3: x").append(i).append(" :: output_var;\n");
    }
    model.append("var -3..3: y;\nvar 0..3: z;\n");
    for (int i = 1; i <= 3; i++) {
      for (int v = 1; v <= 2; v++) {
        String k = i + "_" + v;
        model.append("var bool: b").append(k).append(";\nvar 0..1: i").append(k).append(";\n");
        constraints.append("constraint int_eq_reif(x" + i + "," + v + ",b" + k + ");\n");
        constraints.append("constraint bool2int(b" + k + ",i" + k + ");\n");
      }
    }
    constraints.append("constraint int_lin_eq([-2147483648,-2147483648,-2147483648,-2147483648],");
    constraints.append("[i1_1,i2_1,i3_1,y],0);\n");
    constraints.append("constraint int_lin_eq([1,1,1,-1],[i1_2,i2_2,i3_2,z],0);\n");
    model.append(constraints).append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    assertEquals(27, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void countPartnersReadNoSumOfMinValueWeightsAsADisequality() throws IOException {
    // -2147483648 * (x0 + x1) != 0 says x0 + x1 != 0; read as x0 != x1 (and x0 != x2 alike), x3
    // was left the only partner of x0 and x0 = x3 removed 8 of the 15 solutions
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 4; i++) {
      model.append("var {-1,1,2}: x").append(i).append(" :: output_var;\n");
    }
    int[] values = {-1, 1, 2};
    StringBuilder constraints = new StringBuilder();
    for (int k = 0; k < values.length; k++) {
      model.append("var 0..4: n").append(k).append(";\n");
      constraints.append("constraint int_ne(n").append(k).append(",1);\n");
      constraints.append("constraint jacop_count([x0,x1,x2,x3],").append(values[k]);
      constraints.append(",n").append(k).append(");\n");
    }
    model.append(constraints);
    model.append("constraint int_lin_ne([-2147483648,-2147483648],[x0,x1],0);\n");
    model.append("constraint int_lin_ne([-2147483648,-2147483648],[x0,x2],0);\n");
    model.append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    assertEquals(15, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void increasingSumReadsNoSumOfMinValueWeightsAsAnOrder() throws IOException {
    // -2147483648 * (x1 + x0) <= 0 says x0 + x1 >= 0; read as x0 <= x1, the redundant
    // IncreasingSum of x0 + x1 = s kept 9 of the 15 solutions
    String model =
        "var -2..2: x0 :: output_var;\n"
            + "var -2..2: x1 :: output_var;\n"
            + "var -4..4: s :: output_var;\n"
            + "constraint int_lin_le([MIN,MIN],[x1,x0],0);\n"
            + "constraint int_lin_eq([1,1,-1],[x0,x1,s],0);\n"
            + "solve satisfy;\n";
    String out = run(model.replace("MIN", "-2147483648"), "-a", "--lcg", "off")[0];
    assertEquals(15, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void antichainReadsNoSumOfMinValueWeightsAsAnOrder() throws IOException {
    // three vectors of 0..2 pairwise incomparable, but one literal of the clauses is
    // -2147483648 * (v1_1 + v0_1) <= -1, which says v0_1 + v1_1 >= 1; read as v0_1 < v1_1, the
    // LYM inequality kept only vectors of rank 2, 6 of the 18 solutions
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 3; i++) {
      for (int c = 0; c < 2; c++) {
        model.append("var 0..2: v").append(i).append('_').append(c).append(" :: output_var;\n");
      }
    }
    StringBuilder constraints = new StringBuilder();
    int r = 0;
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 3; j++) {
        if (i == j) {
          continue;
        }
        StringBuilder clause = new StringBuilder();
        for (int c = 0; c < 2; c++) {
          model.append("var bool: r").append(r).append(";\n");
          if (i == 0 && j == 1 && c == 1) {
            constraints.append("constraint int_lin_le_reif([-2147483648,-2147483648],[v1_1,v0_1]");
          } else {
            constraints.append("constraint int_lin_le_reif([1,-1],[v" + i + "_" + c + ",v" + j);
            constraints.append("_").append(c).append(']');
          }
          constraints.append(",-1,r").append(r).append(");\n");
          clause.append(c == 0 ? "" : ",").append('r').append(r++);
        }
        constraints.append("constraint bool_clause([").append(clause).append("],[]);\n");
      }
    }
    model.append(constraints).append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    assertEquals(18, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void weightedCompletionReadsNoSumOfMinValueWeightsAsAPrecedence() throws IOException {
    // -2147483648 * (x1 + s1) <= 0 says x1 >= -s1; read as x1 >= s1, the weighted completion
    // bound of the unary resource raised the optimum of x1 + x2 from -10 to 2
    String model =
        "var 0..6: s1 :: output_var;\n"
            + "var 0..6: s2 :: output_var;\n"
            + "var -10..10: x1 :: output_var;\n"
            + "var -10..10: x2 :: output_var;\n"
            + "var -20..20: obj :: output_var;\n"
            + "constraint jacop_cumulative([s1,s2],[2,2],[1,1],1);\n"
            + "constraint int_lin_le([MIN,MIN],[x1,s1],0);\n"
            + "constraint int_lin_le([MIN,MIN],[x2,s2],0);\n"
            + "constraint int_lin_eq([1,1,-1],[x1,x2,obj],0);\n"
            + "solve minimize obj;\n";
    String out = run(model.replace("MIN", "-2147483648"), "--lcg", "off")[0];
    assertTrue(out.contains("obj = -10;"), out);
  }

  @Test
  void energyPrecedenceReadsNoSumOfMinValueWeightsAsAPrecedence() throws IOException {
    // -2147483648 * (s2 + s1) <= 1 says s1 + s2 >= 0; read as s2 >= s1 + 1 (and s3 alike), the
    // energy precedence raised the optimal makespan from 6 to 10
    String model =
        "var 4..10: s1 :: output_var;\n"
            + "var 0..10: s2 :: output_var;\n"
            + "var 0..10: s3 :: output_var;\n"
            + "var 0..20: mk :: output_var;\n"
            + "constraint jacop_cumulative([s1,s2,s3],[2,2,2],[2,2,2],2);\n"
            + "constraint int_lin_le([MIN,MIN],[s2,s1],1);\n"
            + "constraint int_lin_le([MIN,MIN],[s3,s1],1);\n"
            + "constraint int_lin_le([1,-1],[s1,mk],-2);\n"
            + "constraint int_lin_le([1,-1],[s2,mk],-2);\n"
            + "constraint int_lin_le([1,-1],[s3,mk],-2);\n"
            + "solve minimize mk;\n";
    String out = run(model.replace("MIN", "-2147483648"), "--lcg", "off")[0];
    assertTrue(out.contains("mk = 6;"), out);
  }

  @Test
  void alldifferentCliquesReadNoSumOfMinValueWeightsAsADisequality() throws IOException {
    // -2147483648 * (xi + xj) != 0 says xi + xj != 0; read as xi != xj, the clique of five
    // replaced the rows by an all-different and kept 720 of the 2150 solutions
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 5; i++) {
      model.append("var -2..3: x").append(i).append(" :: output_var;\n");
    }
    for (int i = 0; i < 5; i++) {
      for (int j = i + 1; j < 5; j++) {
        model.append(
            "constraint int_lin_ne([-2147483648,-2147483648],[x" + i + ",x" + j + "],0);\n");
      }
    }
    model.append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    assertEquals(2150, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void alldifferentDifferencesReadNoSumOfMinValueWeightsAsADifference() throws IOException {
    // -2147483648 * (x0 + x1) + t = 0 says t = 2^31 * (x0 + x1), so x0 + x1 = 0 and t = 0; read
    // as t = 2^31 * (x0 - x1), x0 != x1 of the all-different removed t = 0: no solution of 24
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 5; i++) {
      model.append("var -2..2: x").append(i).append(" :: output_var;\n");
    }
    model.append("var -3..3: t :: output_var;\n");
    for (int i = 0; i < 5; i++) {
      for (int j = i + 1; j < 5; j++) {
        model.append("constraint int_ne(x").append(i).append(",x").append(j).append(");\n");
      }
    }
    model.append("constraint int_lin_eq([-2147483648,-2147483648,1],[x0,x1,t],0);\n");
    model.append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    assertEquals(24, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void pairedInequalitiesOfMinValueWeightsMakeNoParityRow() throws IOException {
    // -2147483648 * b1 + b2 + b3 <= 1 and -2147483648 * b1 - b2 - b3 <= -1 are no equation (b2 + b3
    // = 1 only when b1 = 0), but -(-2147483648) is -2147483648 in int: paired, they gave the parity
    // row b2 xor b3 = 1 and the XOR system kept 8 of the 10 solutions
    StringBuilder model = new StringBuilder();
    for (int i = 1; i <= 5; i++) {
      model.append("var bool: b").append(i).append(" :: output_var;\nvar 0..1: i").append(i);
      model.append(";\n");
    }
    for (int i = 1; i <= 5; i++) {
      model.append("constraint bool2int(b").append(i).append(",i").append(i).append(");\n");
    }
    model.append("constraint int_lin_le([-2147483648,1,1],[i1,i2,i3],1);\n");
    model.append("constraint int_lin_le([-2147483648,-1,-1],[i1,i2,i3],-1);\n");
    model.append("constraint int_lin_eq([1,1,1,1],[i2,i3,i4,i5],2);\n");
    model.append("solve satisfy;\n");
    String out = run(model.toString(), "-a", "--lcg", "off")[0];
    assertEquals(10, out.split("----------\n", -1).length - 1, out);
  }

  @Test
  void linearRelaxationReasonsCiteOnlyFactsThatHold() throws IOException {
    // the relaxation explains a bound by the latest of its deductions on the variable that the
    // trail implies; a deduction of another branch that took the column [x2 = 4] at 1 cited the
    // bounds of x2 as its fact without checking that x2 = 4 held, so in the core-guided phase
    // [obj <= 14] got an empty reason, a root fact that cuts off the optimum 15
    String model =
        ""
            + "var 1..2: x0;\n"
            + "var 1..5: x1;\n"
            + "var 1..4: x2;\n"
            + "var bool: b0;\n"
            + "var {-2,-1,0,1,2,3,5,6}: y0;\n"
            + "var bool: b1 :: output_var;\n"
            + "var bool: b2 :: output_var;\n"
            + "var bool: b3;\n"
            + "var bool: b4 :: output_var;\n"
            + "var bool: b5 :: output_var;\n"
            + "var bool: b6 :: output_var;\n"
            + "var {-1,0,2,3,4,5,6}: y1;\n"
            + "var bool: b7 :: output_var;\n"
            + "var bool: b8 :: output_var;\n"
            + "var bool: b9 :: output_var;\n"
            + "var bool: b10 :: output_var;\n"
            + "var {1,2,3,4,6}: y2;\n"
            + "var bool: b11;\n"
            + "var bool: b12;\n"
            + "var 0..2: y3;\n"
            + "var 0..1: y4 :: output_var;\n"
            + "var 0..1: y5;\n"
            + "var -15..36: obj :: output_var;\n"
            + "constraint int_eq_reif(x2,1,b7) :: defines_var(b7);\n"
            + "constraint int_eq_reif(x2,2,b8);\n"
            + "constraint int_eq_reif(x1,5,b5);\n"
            + "constraint int_ne_reif(x1,3,b3);\n"
            + "constraint bool2int(b2,y5) :: defines_var(y5);\n"
            + "constraint array_bool_or([b11],b12) :: defines_var(b12);\n"
            + "constraint array_int_element(x0,[6,-2,0],y0) :: defines_var(y0);\n"
            + "constraint int_eq_reif(x1,4,b4);\n"
            + "constraint array_int_element(x1,[-1,0,4,6,1],y1);\n"
            + "constraint int_eq_reif(x1,1,b1) :: defines_var(b1);\n"
            + "constraint int_ne_reif(x2,3,b9);\n"
            + "constraint jacop_count([x0,x1,x2],2,y3);\n"
            + "constraint array_int_element(x2,[1,5,1,6,2],y2) :: defines_var(y2);\n"
            + "constraint jacop_alldiff([x0,x1,x2]);\n"
            + "constraint int_eq_imp(x2,4,b10);\n"
            + "constraint int_ne_reif(x0,2,b0);\n"
            + "constraint bool2int(b9,y4) :: defines_var(y4);\n"
            + "constraint int_eq_reif(x1,2,b2) :: defines_var(b2);\n"
            + "constraint int_lin_eq([1,1,4,-2,1,3,5,3,1,-1,3,0,2,-1,-2,-1],[y0,b1,b4,b6,y1,b7,b8,b9,b10,y2,b11,b12,y3,y4,y5,obj],0) :: defines_var(obj);\n"
            + "constraint int_lin_le([1,1],[b4,b10],1);\n"
            + "constraint bool_clause_reif([b8,b6,b10],[],b11);\n"
            + "constraint int_eq_reif(x1,6,b6) :: defines_var(b6);\n"
            + "solve maximize obj;\n";
    System.setProperty("jacop.lcg.check", "true");
    try {
      String out = run(model, "--lcg", "on")[0];
      assertTrue(out.contains("obj = 15;\n----------\n=========="), out);
    } finally {
      System.clearProperty("jacop.lcg.check");
    }
  }

  @Test
  void dominanceNogoodsTieAnAffineViewToItsBase() throws IOException {
    // the fast presolve level makes b1 the view 2 * x11; the dominance nogoods read b1 as a
    // variable of its own, which only the objective row holds, raised it to 6, so x11 = 3, and
    // every search reported the model unsatisfiable (x11 = 2 in each solution, the optimum is 78)
    String model =
        "var {0,2,3}: x0 :: output_var;\n"
            + "var 0..2: x1 :: output_var;\n"
            + "var 1..4: x2 :: output_var;\n"
            + "var 2..3: x3 :: output_var;\n"
            + "var 2..5: x6 :: output_var;\n"
            + "var 2..5: x7 :: output_var;\n"
            + "var {1,2,4,5,6}: x8 :: output_var;\n"
            + "var 2..6: x9 :: output_var;\n"
            + "var -1..4: x11 :: output_var;\n"
            + "var 2..6: x12 :: output_var;\n"
            + "var 11..27: b0;\n"
            + "var 1..7: b1;\n"
            + "var 31..43: b2;\n"
            + "var -1000..1000: obj :: output_var;\n"
            + "constraint int_lin_eq([2,1,-1],[x7,x6,x3],7);\n"
            + "constraint int_lin_eq([-1,1,2,-1],[x3,x7,x1,x11],1);\n"
            + "constraint jacop_alldiff([x9,x3,x7]);\n"
            + "constraint int_lin_eq([2,-1],[x11,b1],0);\n"
            + "constraint int_lin_eq([1,3,1,2,2,1,1,-1],[x6,x12,x9,x2,x7,x8,x0,b2],0);\n"
            + "constraint int_lin_eq([1,2,1,-1],[b0,b1,b2,obj],0);\n"
            + "solve maximize obj;\n";
    for (String level : new String[] {"fast", "medium"}) {
      String out = run(model, "--presolve", "on", "--lcg", "off", "--presolve-level", level)[0];
      assertTrue(out.contains("obj = 78;\n----------\n=========="), level + ": " + out);
    }
  }

  @Test
  void clausalModelFixesAnOutputSetVariableOfNoConstraint() throws IOException {
    // a satisfaction model of clauses over small domains is solved by JaSAT on its CNF; the
    // variables the clauses do not cover were fixed only when they were integers, so the set s0
    // of no constraint was printed with its bounds, {{}..{0..2}}[card={0..3}], instead of a value
    String model =
        "var set of 0..2: s0 :: output_var;\n"
            + "var 1..3: x1 :: output_var;\n"
            + "var bool: b;\n"
            + "constraint int_eq_reif(x1,2,b);\n"
            + "constraint bool_eq(b,true);\n"
            + "solve satisfy;\n";
    String out = run(model, "--lcg", "on")[0];
    assertTrue(out.contains("s0 = {};\nx1 = 2;\n----------"), out);
  }

  @Test
  void dualReductionsKeepTheLinksOfAnObjectiveOfCollectedClauses() throws IOException {
    // under LCG the clause b0 = true is kept for the SAT solver, not in the store, so b0 is exempt
    // from the dual reductions; the alias al = b0 was still taken for the definition of the
    // objective, al was fixed to 0 for minimize b0, and the model was reported unsatisfiable
    String model =
        "var bool: b0 :: output_var;\n"
            + "var bool: al :: output_var = b0;\n"
            + "constraint bool_eq(b0,true);\n"
            + "solve minimize b0;\n";
    String out = run(model, "--lcg", "on", "--presolve", "on")[0];
    assertTrue(out.contains("b0 = true;\nal = true;\n----------\n=========="), out);
  }

  @Test
  void linearIndexElementKeepsAnIndexThatAnAllDifferentOfDisequalitiesReads() throws IOException {
    // z_i = x_i + 3 y_i is read by its element and by int_ne disequalities that the all-different
    // detection replaced by an alldiff over the z_i; the linear index element detection read only
    // the constraints not replaced, so it turned each z_i and its element into a table over x_i,
    // y_i and v_i and left the alldiff over free variables: the pairs (x_i, y_i) give z_i in
    // {4, 5} only, so five distinct z_i cannot exist, but a solution was reported
    StringBuilder model =
        new StringBuilder("array [1..12] of int: A = [10,11,12,13,14,15,16,17,18,19,20,21];\n");
    for (int i = 1; i <= 5; i++) {
      model.append("var 1..6: x" + i + " :: output_var;\nvar 0..1: y" + i + " :: output_var;\n");
      model.append("var 1..12: z" + i + ";\nvar 0..30: v" + i + ";\n");
    }
    for (int i = 1; i <= 5; i++) {
      model.append("constraint int_lin_eq([1,3,-1],[x" + i + ",y" + i + ",z" + i + "],0);\n");
      model.append("constraint array_int_element(z" + i + ",A,v" + i + ");\n");
      model.append("constraint jacop_table_int([x" + i + ",y" + i + "],[1,1,4,0,2,1,5,0]);\n");
      for (int j = 1; j < i; j++) {
        model.append("constraint int_ne(z" + j + ",z" + i + ");\n");
      }
    }
    model.append("solve satisfy;\n");
    String out = run(model.toString(), "--lcg", "off")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void countStepCostBoundCountsTheNegativeCostsOfTheCountsLeft() throws IOException {
    // the least cost of the step costs of the counts of [v0, v1, v2] was searched by branch and
    // bound cut at the cost of the counts chosen so far, which the later steps can lower with a
    // negative cost: the bound was found as -1 instead of -3, obj >= -2, while v0 = 2 gives -4
    String model =
        "var {1,2,3,9}: v0;\n"
            + "var 1..2: v1 :: output_var;\n"
            + "var 1..1: v2;\n"
            + "var 0..3: v3;\n"
            + "var bool: v4;\n"
            + "var -1..1: v5 :: output_var;\n"
            + "var 0..3: v6 :: output_var;\n"
            + "var bool: v7;\n"
            + "var -2..1: v8;\n"
            + "var -6..5: obj :: output_var;\n"
            + "constraint jacop_count([v0,v1,v2],2,v3);\n"
            + "constraint int_le_reif(v3,0,v4);\n"
            + "constraint jacop_if_then_else_int([v4,true],[1,-1],v5);\n"
            + "constraint jacop_count([v0,v1,v2],1,v6);\n"
            + "constraint int_le_reif(v6,2,v7);\n"
            + "constraint jacop_if_then_else_int([v7,true],[-2,1],v8);\n"
            + "constraint int_lin_eq([1,1,-1],[v5,v8,obj],1);\n"
            + "constraint int_lin_le([2,1],[v2,v1],3);\n"
            + "solve minimize obj;\n";
    String out = run(model, "--lcg", "off")[0];
    assertTrue(out.contains("obj = -4;\n----------\n=========="), out);
  }

  @Test
  void untouchedOutputVariablesAreLabelledBelowTheCompletionSearch() throws IOException {
    // the completion search of the hidden b0, b2 was a child of the search of the output float uf,
    // which no constraint touches: for b1 = false the completion fails, and the bisection of uf was
    // re-explored down to its precision for each failure (no end, UNKNOWN under -t); an untouched
    // integer of a large domain ran out of time the same way, and under -a every solution was
    // reported once per assignment of the completion when the free variables were below it
    String hidden =
        "var bool: b0;\n" + "var bool: b1;\n" + "var bool: b2;\n" + "var bool: b4 :: output_var;\n";
    String tail =
        "constraint bool_eq_reif(b1,b2,b2);\n"
            + "constraint array_bool_and([b0],false);\n"
            + "solve :: bool_search([b1], first_fail, indomain_min, complete) satisfy;\n";
    String floats = hidden + "var 0.0..2.5: uf :: output_var;\n" + tail;
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(floats, "--lcg", lcg, "-t", "5000")[0];
      assertTrue(out.contains("b4 = false;\nuf = 4.547473508864641E-12;\n----------\n"), out);
    }
    String ints = hidden + "var 1..400000000: ui :: output_var;\n" + tail;
    String out = run(ints, "--lcg", "off", "-t", "5000")[0];
    assertTrue(out.contains("b4 = false;\nui = 1;\n----------\n"), out);
    String few =
        "var bool: b0;\n"
            + "var bool: b1;\n"
            + "var bool: b2;\n"
            + "var 1..2: ui :: output_var;\n"
            + "var 1..2: uj :: output_var;\n"
            + "constraint bool_eq_reif(b1,b2,b2);\n"
            + "constraint array_bool_and([b0],false);\n"
            + "solve :: seq_search([bool_search([b1], input_order, indomain_min, complete),"
            + " int_search([ui], input_order, indomain_min, complete)]) satisfy;\n";
    out = run(few, "-a", "--lcg", "off", "-t", "5000")[0];
    assertTrue(
        out.contains(
            "ui = 1;\nuj = 1;\n----------\nui = 1;\nuj = 2;\n----------\nui = 2;\nuj = 1;\n"
                + "----------\nui = 2;\nuj = 2;\n----------\n==========\n"),
        out);
    // without a search annotation of its own (restart_none only) the first search of the slots is
    // the main search, so the free variables come after the completion there too
    String restart =
        "var bool: b0 :: output_var;\n"
            + "var -1..0: x1 :: output_var;\n"
            + "var bool: b4;\n"
            + "var bool: b5;\n"
            + "constraint int_le_reif(x1,-1,b4);\n"
            + "constraint bool_or(b4,b5,true);\n"
            + "solve :: restart_none satisfy;\n";
    out = run(restart, "-a", "--lcg", "off")[0];
    assertTrue(
        out.contains(
            "b0 = false;\nx1 = -1;\n----------\nb0 = true;\nx1 = -1;\n----------\nb0 = false;\n"
                + "x1 = 0;\n----------\nb0 = true;\nx1 = 0;\n----------\n==========\n"),
        out);
  }

  @Test
  void diffnPairsUnderLcgTakeNegativeLengthsAsDiffnDoes() throws IOException {
    // under LCG fixed search a strict diffn of few sparse rectangles became the pairwise
    // disjunctions, which let a rectangle of length -1 lie apart, while Diffn (without LCG) removes
    // negative lengths: the pairs gave solutions and Diffn none
    String model =
        "var 1..3: y0 :: output_var;\n"
            + "var -1..1: dy0 :: output_var;\n"
            + "var 0..1: y1 :: output_var;\n"
            + "var 1..3: dy1 :: output_var;\n"
            + "constraint jacop_diff2_strict([2,0], [y0,y1], [0,-1], [dy0,dy1]);\n"
            + "solve :: int_search([y0,dy0,dy1,y1], input_order, indomain_min, complete)"
            + " satisfy;\n";
    String off = run(model, "--lcg", "off", "-a")[0];
    String on = run(model, "--lcg", "on", "-a")[0];
    assertTrue(off.contains("=====UNSATISFIABLE====="), off);
    assertTrue(on.contains("=====UNSATISFIABLE====="), on);
  }

  @Test
  void indexFunctionsReadNoElementThatTheLinearIndexElementDetectionReplaced() throws IOException {
    // k = p + d is read only by its definition and two elements, which the linear index element
    // detection replaced by a table over p, d, a and b, dropping k; the index function detection
    // then read the replaced elements as functions of k and rewrote p = a * b as a sum over the
    // values of k, now free: b = -2 forces k = 1, a = -1 and p = 2, but p = -3 was reported
    String model =
        "var 1..3: k;\n"
            + "var -1..3: a;\n"
            + "var -2..3: b :: output_var;\n"
            + "var -6..9: p :: output_var;\n"
            + "var -8..9: d :: output_var;\n"
            + "constraint array_int_element(k,[-1,3,-1],a);\n"
            + "constraint array_int_element(k,[-2,1,3],b);\n"
            + "constraint int_times(a,b,p);\n"
            + "constraint int_lin_eq([1,-1,-1],[k,p,d],0);\n"
            + "constraint int_eq(b,-2);\n"
            + "constraint int_ne(p,2);\n"
            + "solve satisfy;\n";
    String out = run(model, "--lcg", "off")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void zeroSumKeepsAnOutputSumWhenAllSolutionsAreSearched() throws IOException {
    // s = x + y is used otherwise only by b -> s <= 0, so the zero-sum detection dropped the sum
    // and gave the output s its value from x and y when printing; all solutions are told apart by
    // the printed variables, of which s was then none, so -a printed s = 0 only
    String model =
        "var 0..2: x;\n"
            + "var 0..1: y;\n"
            + "var 0..3: s :: output_var;\n"
            + "var bool: b;\n"
            + "var bool: c;\n"
            + "constraint int_lin_eq([1,1,-1],[x,y,s],0);\n"
            + "constraint int_le_imp(s,0,b);\n"
            + "constraint bool_clause([b,c],[]);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    for (int v = 0; v <= 3; v++) {
      assertTrue(out.contains("s = " + v + ";\n"), out);
    }
  }

  @Test
  void zeroSumDropsAnOutputSumOfAnOptimisationPrintingItsSolutions() throws IOException {
    // -a on an optimisation prints its improving solutions, each with a better objective, so a
    // dropped output sum loses none of them; keeping the sum there, as for -a on a satisfaction,
    // made XCSP 2024 SameQueensKnights-b-65 end at 16-21 instead of 103-111 within 120 s under -f
    String model =
        "var 0..2: x :: output_var;\n"
            + "var 0..1: y;\n"
            + "var 0..3: s :: output_var;\n"
            + "var bool: b;\n"
            + "var bool: c;\n"
            + "constraint int_lin_eq([1,1,-1],[x,y,s],0);\n"
            + "constraint int_le_imp(s,0,b);\n"
            + "constraint bool_clause([b,c],[]);\n"
            + "solve maximize x;\n";
    String one = run(model, "-s", "--lcg", "off")[0];
    String all = run(model, "-a", "-s", "--lcg", "off")[0];
    assertEquals(stat(one, "propagators"), stat(all, "propagators"), all);
    assertTrue(all.contains("x = 2;\ns = 2;\n----------\n=========="), all);
  }

  @Test
  void minOfSumsTakesNoSumThatTheLinearIndexElementDetectionReplaced() throws IOException {
    // z = x + k also defines the index k = z - x of an element, which the linear index element
    // detection replaced by a table over x, z and v, dropping k; the merge of sums into minimums
    // then took the replaced z = x + k as its part, posted min(x + k, w) over the free k and
    // dropped z: v = 5 and x = 0 force k = 1, z = 1 and m = 1, but m = 2 was reported
    String model =
        "var 0..2: x :: output_var;\n"
            + "var 1..3: k;\n"
            + "var 1..5: z;\n"
            + "var 0..5: v :: output_var;\n"
            + "var 0..9: w :: output_var;\n"
            + "var 0..9: m :: output_var;\n"
            + "constraint array_int_element(k,[5,0,3],v);\n"
            + "constraint int_lin_eq([1,1,-1],[x,k,z],0);\n"
            + "constraint int_min(z,w,m);\n"
            + "constraint int_eq(v,5);\n"
            + "constraint int_eq(x,0);\n"
            + "constraint int_ne(m,1);\n"
            + "constraint int_eq(w,9);\n"
            + "solve satisfy;\n";
    String out = run(model, "--lcg", "off")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void disjunctiveListsDifferKeepsABooleanThatADeclarationEquates() throws IOException {
    // b1 = (x1 != x2) occurs only in its definition and one clause of lists that differ, but the
    // output o is declared equal to it; the clauses became an AllDifferentLists and b1 was dropped
    // with its definition, so o was printed false where x1 < x2 forces it true (UNSAT under LCG)
    String model =
        "var 1..2: x1 :: output_var;\n"
            + "var 1..2: y1 :: output_var;\n"
            + "var 1..2: x2 :: output_var;\n"
            + "var 1..2: y2 :: output_var;\n"
            + "var 1..2: x3 :: output_var;\n"
            + "var 1..2: y3 :: output_var;\n"
            + "var bool: b1;\n"
            + "var bool: b2;\n"
            + "var bool: b3;\n"
            + "var bool: b4;\n"
            + "var bool: b5;\n"
            + "var bool: b6;\n"
            + "var bool: o :: output_var = b1;\n"
            + "constraint int_ne_reif(x1,x2,b1);\n"
            + "constraint int_ne_reif(y1,y2,b2);\n"
            + "constraint bool_clause([b1,b2],[]);\n"
            + "constraint int_ne_reif(x1,x3,b3);\n"
            + "constraint int_ne_reif(y1,y3,b4);\n"
            + "constraint bool_clause([b3,b4],[]);\n"
            + "constraint int_ne_reif(x2,x3,b5);\n"
            + "constraint int_ne_reif(y2,y3,b6);\n"
            + "constraint bool_clause([b5,b6],[]);\n"
            + "constraint int_lt(x1,x2);\n"
            + "solve satisfy;\n";
    for (String[] options : new String[][] {{"--lcg", "off"}, {"--lcg", "on"}}) {
      String out = run(model, options)[0];
      assertTrue(out.contains("o = true;\n"), out);
    }
  }

  @Test
  void partialCopiesKeepACopyWhoseDefaultLiteralADeclarationEquates() throws IOException {
    // z2 = b ? x : 2 is a copy of z1, so it became an alias of z1 and its three constraints were
    // skipped, which left c2 free; but o2 is declared equal to c2, and not b forces c2 while x <= 1
    // excludes b /\ c2, so o2 = not b: -a printed four solutions instead of two
    String model =
        "var -2..1: x;\n"
            + "var bool: b :: output_var;\n"
            + "var -2..2: z1;\n"
            + "var -2..2: z2;\n"
            + "var bool: c1;\n"
            + "var bool: c2;\n"
            + "var bool: o1 :: output_var = c1;\n"
            + "var bool: o2 :: output_var = c2;\n"
            + "constraint int_eq_imp(z1,x,b);\n"
            + "constraint int_eq_imp(z1,2,c1);\n"
            + "constraint bool_clause([c1,b],[]);\n"
            + "constraint int_eq_imp(z2,x,b);\n"
            + "constraint int_eq_imp(z2,2,c2);\n"
            + "constraint bool_clause([c2,b],[]);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(2, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("b = false;\no1 = true;\no2 = true;\n"), out);
    assertTrue(out.contains("b = true;\no1 = false;\no2 = false;\n"), out);
  }

  @Test
  void indexFunctionClausesKeepALiteralThatADeclarationEquates() throws IOException {
    // q -> i - y <= -1 cannot hold (i >= 0 > y + 1), so the clause p \/ q forces p and q is
    // false; the clause was unfolded over the values of k and its comparisons were not posted,
    // which left q free although the output o is declared equal to it: -a printed o = true too
    String model =
        "var 1..3: k :: output_var;\n"
            + "var bool: e;\n"
            + "var 0..1: i;\n"
            + "var -2..-1: y;\n"
            + "var bool: p;\n"
            + "var bool: q;\n"
            + "var bool: o :: output_var = q;\n"
            + "constraint int_eq_reif(k,1,e);\n"
            + "constraint bool2int(e,i);\n"
            + "constraint int_le_imp(i,0,p);\n"
            + "constraint int_lin_le_imp([1,-1],[i,y],-1,q);\n"
            + "constraint bool_clause([p,q],[]);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(2, out.split("----------", -1).length - 1, out);
    assertFalse(out.contains("o = true;"), out);
  }

  @Test
  void untouchedOutputVariablesAreLabelledInTheirOrder() throws IOException {
    // the output variables that no constraint touches were collected in a hash set, so the order in
    // which -a enumerated them followed identity hash codes; it is the order of the outputs again
    StringBuilder model = new StringBuilder("var bool: b0;\nvar 1..2: x :: output_var;\n");
    for (int i = 0; i < 3; i++) {
      model.append("var 1..2: p").append(i).append(";\n");
    }
    // (eleven of them, more assignments than the search leaves where the model puts them)
    for (int i = 0; i < 11; i++) {
      model.append("var 1..2: u").append(i).append(" :: output_var;\n");
    }
    model.append(
        "constraint int_ne_reif(p0,p1,b0);\nconstraint int_ne_reif(p0,p2,b0);\n"
            + "constraint int_ne_reif(p1,p2,b0);\nconstraint int_ne(x,p2);\n"
            + "solve :: int_search([x], input_order, indomain_min, complete) satisfy;\n");
    StringBuilder expected = new StringBuilder();
    for (int k = 0; k < 64; k++) {
      expected.append("x = 1;\n");
      for (int i = 0; i < 11; i++) {
        expected.append("u").append(i).append(" = ").append(1 + (k >> (10 - i) & 1)).append(";\n");
      }
      expected.append("----------\n");
    }
    for (int round = 0; round < 3; round++) {
      String out = run(model.toString(), "-n", "64", "--lcg", "off")[0];
      assertTrue(out.contains(expected), out);
    }
  }

  @Test
  void constantRestartsThatRepeatTheirRunEnd() throws IOException {
    // restart_constant without learning ran the same run again and again: the default search takes
    // the same decisions in each run, so a tree larger than the limit was never searched to its end
    // (UNKNOWN under -t, no end without it); the limit now grows when a run repeats the last one
    String unsat =
        "var bool: b0 :: output_var;\n"
            + "var bool: b1;\n"
            + "var bool: b2;\n"
            + "var bool: b3 :: output_var;\n"
            + "var bool: b4;\n"
            + "var 0..1: x0;\n"
            + "var {0,2,3}: x1 :: output_var;\n"
            + "var {1,3}: u :: output_var;\n"
            + "var bool: al :: output_var = b4;\n"
            + "constraint bool_clause([],[b4,b3]);\n"
            + "constraint bool_clause([],[b4,b2]);\n"
            + "constraint bool_clause([],[b4,b1]);\n"
            + "constraint bool_clause([],[b3,b2]);\n"
            + "constraint bool_clause([],[b3,b1]);\n"
            + "constraint bool_clause([],[b2,b1]);\n"
            + "constraint bool_clause([b4,b3,b2,b1],[]);\n"
            + "constraint bool_clause([b1],[b4,b0]);\n"
            + "constraint bool_lin_eq([1,2,2],[b4,b1,b2],3);\n"
            + "constraint bool_lin_eq([3,3,1,3],[b3,b0,b1,b2],3);\n"
            + "solve :: restart_constant(16) satisfy;\n";
    String out =
        run(
            unsat,
            "--lcg",
            "off",
            "--lp",
            "off",
            "--presolve",
            "off",
            "--symmetry",
            "off",
            "-t",
            "10000")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    String optimum =
        "var bool: b0;\n"
            + "var bool: b1 :: output_var;\n"
            + "var bool: b2;\n"
            + "var 2..2: u :: output_var;\n"
            + "var bool: ub :: output_var;\n"
            + "var set of 0..0: us :: output_var;\n"
            + "var 0.0..2.5: uf :: output_var;\n"
            + "constraint bool_xor(b1,b0,b0);\n"
            + "constraint array_bool_or([b0],b0);\n"
            + "solve :: restart_constant(1) maximize b1;\n";
    out = run(optimum, "--lcg", "off", "-t", "3000")[0];
    assertTrue(out.contains("b1 = false;\n") && out.contains("----------\n=========="), out);
  }

  @Test
  void freeSearchBranchesOnUntouchedVariablesLast() throws IOException {
    // free search branched on the set u0, which no constraint touches, before the hidden h1, h2
    // whose search fails for h1 = false: every value of u0 repeated that failure (1M nodes,
    // TIME-OUT); the untouched variables now come after the others
    String model =
        "var bool: h0;\n"
            + "var bool: h1;\n"
            + "var bool: h2;\n"
            + "var set of 1..16: u0 :: output_var;\n"
            + "var 1..4: y :: output_var;\n"
            + "constraint bool_eq_reif(h1,h2,h2);\n"
            + "constraint int_le_reif(y,2,h1);\n"
            + "solve maximize y;\n";
    String out = run(model, "--lcg", "off", "-t", "3000")[0];
    assertTrue(out.contains("y = 2;\n----------\n=========="), out);
  }

  @Test
  void restartSearchWithoutAnnotationLabelsUntouchedVariablesLast() throws IOException {
    // the restart search over all variables labelled u2, which no constraint touches, before the
    // hidden h1, h2 whose search always fails: each of the 400,000,000 values of u2 searched that
    // failure again, and the model ended UNKNOWN; the untouched variables now come last
    String model =
        "var bool: b0 :: output_var;\n"
            + "var 1..3: x0;\n"
            + "var 0..1: x1 :: output_var;\n"
            + "var -1..0: x2 :: output_var;\n"
            + "var bool: h0;\n"
            + "var bool: h1;\n"
            + "var bool: h2;\n"
            + "var {2,4}: u0 :: output_var;\n"
            + "var bool: u1 :: output_var;\n"
            + "var 1..400000000: u2 :: output_var;\n"
            + "array [1..2] of var int: oa :: output_array([1..2]) = [1,1];\n"
            + "var 3..3: kc :: output_var;\n"
            + "constraint bool_eq_reif(h1,h2,h2);\n"
            + "constraint array_bool_and([h0],false);\n"
            + "constraint bool_eq(h1,false);\n"
            + "solve :: restart_constant(29) maximize kc;\n";
    String out = run(model, "--lcg", "off", "-t", "3000")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void allSolutionsUnderPresolveEnumerateAnOutputThatIsAView() throws IOException {
    // presolve substitutes x = 2 - y, so the output x is a view of the hidden y that no constraint
    // touches directly; it was labelled below the completion search, which fixes y and stops at
    // its first solution, so b = 1 (y <= 1) printed x = 2 only and x = 1 was lost
    String model =
        "var 0..2: x :: output_var;\n"
            + "var 0..2: y;\n"
            + "var bool: b;\n"
            + "constraint int_lin_eq([1,1],[x,y],2);\n"
            + "constraint int_le_reif(y,1,b);\n"
            + "solve :: bool_search([b],input_order,indomain_max,complete) satisfy;\n";
    String out = run(model, "-a", "--presolve", "on", "--lcg", "off")[0];
    for (int v = 0; v <= 2; v++) {
      assertTrue(out.contains("x = " + v + ";\n"), out);
    }
  }

  @Test
  void allSolutionsUnderPresolveEnumerateAnOutputThatIsTheBaseOfAView() throws IOException {
    // presolve substitutes y = 2 * x, so the hidden y is a view of the output x, and x itself has
    // no constraint; x was labelled below the completion search, which fixes y and so x and stops
    // at its first solution, so b = 1 (y <= 2) printed x = 0 only and x = 1 was lost
    String model =
        "var 0..2: x :: output_var;\n"
            + "var 0..4: y;\n"
            + "var bool: b;\n"
            + "constraint int_lin_eq([2,-1],[x,y],0);\n"
            + "constraint int_le_reif(y,2,b);\n"
            + "solve :: bool_search([b],input_order,indomain_max,complete) satisfy;\n";
    String out = run(model, "-a", "--presolve", "on", "--lcg", "off")[0];
    for (int v = 0; v <= 2; v++) {
      assertTrue(out.contains("x = " + v + ";\n"), out);
    }
  }

  @Test
  void eachFloatSearchOfASequenceSplitsToItsOwnPrecision() throws IOException {
    // each float_search sets its precision when it starts and a child search of another precision
    // left its own in force: under a coarse master the master's variables were no longer singleton
    // when it recorded its solution (RuntimeException "Variable is not grounded in the solution"),
    // and under a fine master the master went on splitting, and bounding its cost, at the coarse
    // precision of the child (obj -5.0912 printed, below the optimum -5.0833 at f0 = -5/6)
    String coarseFirst =
        "var -1.5..1.0: f0 :: output_var;\n"
            + "var 0.0..1.0: f1 :: output_var;\n"
            + "constraint float_le(f1, f0);\n"
            + "solve :: seq_search([float_search([f0], 0.01, input_order, indomain_split, complete),"
            + " float_search([f1], 0.0001, input_order, indomain_split, complete)]) satisfy;\n";
    String out = run(coarseFirst, "--lcg", "off")[0];
    assertTrue(out.contains("----------"), out);
    String fineFirst =
        "var -1.0..0.0: f0 :: output_var;\n"
            + "var 0.0..1.0: f1 :: output_var;\n"
            + "var -10.0..10.0: a0;\n"
            + "var -1000.0..1000.0: obj :: output_var;\n"
            + "constraint float_times(f0, f0, a0);\n"
            + "constraint float_lin_eq([5.0,3.0,-1.0], [f0,a0,obj], 3.0);\n"
            + "solve :: seq_search([float_search([f0], 1e-06, input_order, indomain_reverse_split,"
            + " complete), float_search([f1], 0.05, input_order, indomain_split, complete)])"
            + " minimize obj;\n";
    out = run(fineFirst, "--lcg", "off")[0];
    assertTrue(out.contains("obj = -5.08333"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void floatOptimumOfASequenceIsProvedToItsFinestPrecision() throws IOException {
    // the bisection of the cost proved the optimum to the precision in force after a run, the one
    // of the outermost float search (0.05): "==========" with obj = -4.878 against the optimum
    // -5.0833 at f0 = -5/6, although the second float search splits f0 to 1e-6
    String model =
        "var -1.0..0.0: f0 :: output_var;\n"
            + "var -10.0..10.0: a0;\n"
            + "var -1000.0..1000.0: obj :: output_var;\n"
            + "constraint float_times(f0, f0, a0);\n"
            + "constraint float_lin_eq([5.0,3.0,-1.0], [f0,a0,obj], 3.0);\n"
            + "solve :: seq_search([float_search([f0], 0.05, input_order, indomain_reverse_split,"
            + " complete), float_search([f0], 1e-06, smallest, indomain_reverse_split, complete)])"
            + " minimize obj;\n";
    String out = run(model, "--lcg", "off")[0];
    assertTrue(out.contains("obj = -5.0833"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void floatVariablesWithExponentRangesAreSolvedInOneThread() throws IOException {
    // the portfolio keeps floats in one thread since FloatDomain's precision is static, but it
    // found float variables only by a range with a fraction: with var -10e-1..3e0 the threads ran
    // and one, at the root, took a box 0.1 wide for a solution at the precision 0.1 that another
    // thread's float_search had just set, and printed k = 9 as optimal (k = 8 with one thread)
    String model =
        "var -10e-1..3e0: x0 :: output_var;\n"
            + "var -10e-1..2e0: x1 :: output_var;\n"
            + "var -10e-1..10e-1: x2 :: output_var;\n"
            + "var -2e0..2e0: x3 :: output_var;\n"
            + "var 0..30: k :: output_var;\n"
            + "var 0e0..300e-1: fk;\n"
            + "var -10e0..10e0: t;\n"
            + "constraint int2float(k, fk);\n"
            + "constraint float_lin_le([2.0,1.0],[x1,x0],2.88);\n"
            + "constraint float_lin_le([1.0,0.5,0.5,3.0],[x1,x2,x3,x0],-0.14);\n"
            + "constraint float_lin_le([0.5,2.0,3.0,3.0],[x2,x1,x3,x0],2.14);\n"
            + "constraint float_lin_le([1.0,-6.0,-6.0,-6.0],[fk,x0,x3,x1],0.0);\n"
            + "constraint float_times(x2,x0,t);\n"
            + "constraint float_le(t,0.48);\n"
            + "solve :: seq_search([int_search([k],input_order,indomain_max,complete),"
            + " float_search([x2], 0.001, input_order, indomain_reverse_split, complete),"
            + " float_search([x3], 0.1, input_order, indomain_split, complete),"
            + " float_search([x1], 1.0e-7, input_order, indomain_split, complete),"
            + " float_search([x0], 0.001, input_order, indomain_split, complete)]) maximize k;\n";
    String out = run(model, "-p", "2", "--lcg", "off")[0];
    assertTrue(out.contains("%% -p ignored: the model has float variables"), out);
    assertTrue(out.contains("k = 8;"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void callMainReturnsAtAMissingModelFile() throws IOException {
    // callMain promises to solve without exiting the JVM, but a model file that was not found, or
    // no argument at all, ran System.exit(1): a Java program solving several models in turn ended
    // there, and so did the test run
    Path missing = tmp.resolve("no-such-model.fzn");
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    int missingStatus;
    int emptyStatus;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      missingStatus = new Fz2jacop().callMain(new String[] {missing.toString()});
      emptyStatus = new Fz2jacop().callMain(new String[0]);
    } finally {
      System.setOut(originalOut);
    }
    String printed = out.toString(StandardCharsets.UTF_8);
    assertEquals(1, missingStatus, printed);
    assertEquals(1, emptyStatus, printed);
    assertTrue(printed.contains("File " + missing + " not found."), printed);
    assertTrue(printed.contains("fz2jacop: no model file specified"), printed);
    // the next model is solved as in a fresh JVM
    assertTrue(
        run("var 1..3: x :: output_var;\nconstraint int_eq(x, 2);\nsolve satisfy;\n")[0].contains(
            "x = 2;"));
  }

  @Test
  void cliqueDecompositionConstrainsEveryNodeOfC() throws IOException {
    // the decomposition took its nodes from the smallest and largest edge ends, so a node of c
    // outside them (an isolated last node) got no non-edge clause and joined any clique
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/graph/fzn_clique_decomposed.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(text.contains("set of int: nodes = index_set(c)"), text);
    assertTrue(text.contains("forall (i in nodes, j in nodes where i < j)"), text);
    assertFalse(text.contains("lb_array(a)"), text);
    // the FlatZinc it emits for clique([|1,2|2,3|], c) with c over nodes 1..4, maximising |c|
    String model =
        "array [1..4] of var bool: c :: output_array([1..4]);\n"
            + "var 0..4: n :: output_var;\n"
            + "constraint bool_clause([],[c[1],c[3]]);\n"
            + "constraint bool_clause([],[c[1],c[4]]);\n"
            + "constraint bool_clause([],[c[2],c[4]]);\n"
            + "constraint bool_clause([],[c[3],c[4]]);\n"
            + "constraint bool_lin_eq([1,1,1,1],c,n);\n"
            + "solve maximize n;\n";
    String out = run(model)[0];
    assertTrue(out.contains("n = 2;"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void nvalueReifOfAnEmptyArrayCountsZeroValues() throws IOException {
    // fzn_nvalue_reif declared its count t as var 1..card(index_set(x)), which is empty for an
    // empty x: nvalue(n, []) \/ c had no solution at all instead of n = 0 or c
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_nvalue_reif.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(text.contains("var 0..card(index_set(x)): t"), text);
    // the FlatZinc the library emits for nvalue_reif(n, [], b) /\ (b \/ c)
    String model =
        "var 0..0: t;\n"
            + "var 0..2: n :: output_var;\n"
            + "var bool: b;\n"
            + "var bool: c :: output_var;\n"
            + "constraint jacop_nvalue(t,[]);\n"
            + "constraint int_eq_reif(n,t,b);\n"
            + "constraint bool_clause([b,c],[]);\n"
            + "solve satisfy;\n";
    for (String[] options : new String[][] {{"-a", "--lcg", "off"}, {"-a", "--lcg", "on"}}) {
      String out = run(model, options)[0];
      assertEquals(4, out.split("----------", -1).length - 1, out);
      assertTrue(out.contains("n = 0;\nc = false;\n"), out);
    }
  }

  @Test
  void tableLibraryDecidesATableOfNoVariableByItsRows() throws IOException {
    // array1d of a table with no column is empty whatever its number of rows, so
    // table([], array2d(1..2, 1..0, [])) reached jacop_table_int([], []), the empty table: the
    // model was unsatisfiable (and the reified table false) although the empty tuple is a row
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file :
        List.of(
            "fzn_table_int.mzn",
            "fzn_table_int_reif.mzn",
            "fzn_table_bool.mzn",
            "fzn_table_bool_reif.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      int calls = text.split("jacop_table_[a-z_]+\\(x, array1d\\(t\\)", -1).length - 1;
      int guards = text.split("if length\\(x\\) = 0 then ", -1).length - 1;
      assertEquals(calls, guards, file);
    }
    // the reified table with a variable keeps its meaning
    String model =
        "var 1..2: x :: output_var;\n"
            + "var bool: b :: output_var;\n"
            + "constraint jacop_table_int_reif([x],[2],b);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(2, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("x = 2;\nb = true;\n"), out);
  }

  @Test
  void amongReifOfAnEmptyArrayCountsNoVariable() throws IOException {
    // fzn_among_reif and among_var_reif sized their count by max - min of index_set(x), and the
    // minimum of an empty index set is undefined in MiniZinc, so among(n, [], v) in a reified
    // context failed instead of meaning n = 0
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file : List.of("fzn_among_reif.mzn", "among_var.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      assertFalse(text.contains("int: l = min(index_set(x))"), file);
    }
    // the FlatZinc the library emits for among_reif(n, [], {1}, b) /\ (b \/ c)
    String model =
        "var 0..0: ni;\n"
            + "var 0..2: n :: output_var;\n"
            + "var bool: b;\n"
            + "var bool: c :: output_var;\n"
            + "constraint jacop_among([],{1},ni);\n"
            + "constraint int_eq_reif(ni,n,b);\n"
            + "constraint bool_clause([b,c],[]);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(4, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("n = 0;\nc = false;\n"), out);
  }

  @Test
  void untouchedOutputVariablesOfFewAssignmentsKeepTheirPlace() throws IOException {
    // an untouched output of few values costs the completion little when it stays above it, so it
    // stays where the outputs put it and -a prints the solutions in the order it always had (u
    // first), with presolve as without it; labelled below the completion it came last
    String model =
        "var bool: b0;\nvar 1..2: u :: output_var;\nvar 1..3: x :: output_var;\nvar 1..2: p;\n"
            + "constraint int_le_reif(x, 1, b0);\nconstraint int_ne(x, p);\n"
            + "solve :: bool_search([b0], input_order, indomain_min, complete) satisfy;\n";
    String expected =
        "u = 1;\nx = 2;\n----------\nu = 1;\nx = 3;\n----------\nu = 2;\nx = 2;\n----------\n"
            + "u = 2;\nx = 3;\n----------\nu = 1;\nx = 1;\n----------\nu = 2;\nx = 1;\n----------\n"
            + "==========\n";
    for (String presolve : new String[] {"off", "on", "check"}) {
      String out = run(model, "-a", "--lcg", "off", "--presolve", presolve)[0];
      assertTrue(out.contains(expected), presolve + ": " + out);
    }
  }

  @Test
  void hexadecimalAndOctalIntLiteralsAreReadAsTheirValues() throws IOException {
    // FlatZinc int literals may be 0x hexadecimal or 0o octal; declared domains read them, but a
    // literal in a constraint argument was parsed as decimal and rejected as outside the range
    String model =
        "var 0..0x1F: x :: output_var;\n"
            + "constraint int_lin_le([0x2],[x],0o12);\n"
            + "constraint int_ne(x,0x5);\n"
            + "constraint int_ne(x,0o4);\n"
            + "constraint int_le(-0x1,x);\n"
            + "solve maximize x;\n";
    String out = run(model)[0];
    assertTrue(out.contains("x = 3;\n----------\n=========="), out);
  }

  @Test
  void allSolutionsWithoutAnnotationDecideTheConstraintsBeforeUntouchedOutputs()
      throws IOException {
    // every unfixed output (a Boolean, an integer, a float) is touched by no constraint and the
    // hidden p0..p2 cannot all differ: free search under -a fixed the outputs first and bisected
    // the float again above every failure of the hidden variables, so the tiny model ended UNKNOWN
    String model =
        "var bool: b1;\nvar 1..3: x0 :: output_var;\nvar 1..2: p0;\nvar 1..2: p1;\n"
            + "var 1..2: p2;\nvar bool: b2;\nvar bool: u0 :: output_var;\n"
            + "var 0..2: u1 :: output_var;\nvar 0.0..2.5: u2 :: output_var;\n"
            + "constraint int_ne(p0,p1);\nconstraint int_ne(p0,p2);\nconstraint int_ne(p1,p2);\n"
            + "constraint jacop_table_int([b1,x0],[1,3]);\nconstraint int_ne_reif(p2,1,b2);\n"
            + "solve satisfy;\n";
    for (String[] options :
        new String[][] {
          {"-a", "--lcg", "off"}, {"-n", "2", "--lcg", "off"}, {"-a", "--lcg", "on"}
        }) {
      String[] args = Arrays.copyOf(options, options.length + 2);
      args[options.length] = "-t";
      args[options.length + 1] = "3000";
      String out = run(model, args)[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), Arrays.toString(options) + ": " + out);
    }
    // with a completion: each of the 2 * 3 * 1201 output assignments once
    String sat =
        model
            .replace("var 1..2: p2;", "var 1..3: p2;")
            .replace("var 0.0..2.5: u2", "var 0..1200: u2");
    String out = run(sat, "-a", "--lcg", "off", "-t", "10000")[0];
    List<String> solutions = Arrays.asList(out.split("----------\n", -1));
    assertEquals(7206, solutions.size() - 1, out.substring(0, Math.min(out.length(), 400)));
    assertEquals(7206, new HashSet<>(solutions.subList(0, 7206)).size());
    assertTrue(out.endsWith("==========\n"), out.substring(Math.max(0, out.length() - 200)));
  }

  @Test
  void allSolutionsOfARestartSearchWithoutAnnotationDecideTheConstraintsFirst() throws IOException {
    // a restart annotation without a search, -a and every unfixed output untouched: the outputs
    // were labelled above the completion, and the restarts searched the huge u0 and the float u1
    // again for each failure of the hidden p0..p3, which cannot all differ
    String model =
        "var bool: b0;\nvar 1..3: p0;\nvar 1..3: p1;\nvar 1..3: p2;\nvar 1..3: p3;\n"
            + "var 1..400000000: u0 :: output_var;\nvar 0.0..2.5: u1 :: output_var;\n"
            + "constraint int_ne(p0,p1);\nconstraint int_ne(p0,p2);\nconstraint int_ne(p0,p3);\n"
            + "constraint int_ne(p1,p2);\nconstraint int_ne(p1,p3);\nconstraint int_ne(p2,p3);\n"
            + "constraint int_ne_reif(p1,3,b0);\n"
            + "constraint jacop_table_int([p0,b0],[2,0,2,1,2,0,3,1]);\n"
            + "solve :: restart_constant(31) minimize p1;\n";
    for (String all : new String[] {"-a", "-n"}) {
      String[] args =
          all.equals("-a")
              ? new String[] {"-a", "--lcg", "off", "-t", "3000"}
              : new String[] {"-n", "2", "--lcg", "off", "-t", "3000"};
      String out = run(model, args)[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), all + ": " + out);
    }
  }

  @Test
  void aSearchDeeperThanTheStackEndsUnknown() throws IOException {
    // every decision of the search succeeds and takes the search one recursion deeper, more than
    // the small stack of the thread holds: the stack overflow ended the run with no status line
    // and exit status 1, as if the model were rejected
    String out =
        runOnSmallStack(deepSearchModel(DEEP_SEARCH_VARIABLES), "--lcg", "off", "-t", "10000")[0];
    assertTrue(out.contains("%% Stack overflow exception error"), out);
    assertTrue(out.endsWith("=====UNKNOWN=====\n"), out);
    assertEquals(0, lastStatus);
  }

  /**
   * The heap runs out in the search after a solution: o = 2 fixes x by propagation, o = 1 leaves
   * the all-different x to a search whose trail of holes outgrows the 64 MB heap. The run printed
   * only the message and exited with status 1, losing the solution kept back; it ends as at a
   * time-out, with that solution and no completion line.
   */
  @Test
  void anOutOfMemoryErrorInTheSearchPrintsTheKeptSolution()
      throws IOException, InterruptedException {
    int n = 3000;
    StringBuilder model = new StringBuilder();
    model.append("var 1..2: o :: output_var;\nvar bool: c;\n");
    model.append("array [1..").append(n).append("] of var 1..").append(n).append(": x;\n");
    model.append("constraint int_eq_reif(o,2,c);\n");
    for (int i = 1; i <= n; i++) {
      model.append("constraint int_eq_imp(x[").append(i).append("],").append(i).append(",c);\n");
    }
    model.append("constraint jacop_alldiff(x);\n");
    model.append(
        "solve :: seq_search([int_search([o], input_order, indomain_max, complete),"
            + " int_search(x, input_order, indomain_middle, complete)]) minimize o;\n");
    Path fzn = tmp.resolve("oom.fzn");
    Files.writeString(fzn, model);
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "-Xmx64m",
            "-XX:+UseSerialGC",
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.Fz2jacop",
            "--lcg",
            "off",
            fzn.toString());
    pb.redirectErrorStream(true);
    Process p = pb.start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    boolean ended = p.waitFor(120, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    assertTrue(ended, out);
    assertTrue(out.contains("%% Out of memory error"), out);
    assertTrue(out.contains("o = 2;\n----------\n"), out);
    assertFalse(out.contains("=========="), out);
    assertFalse(out.contains("=====UNSATISFIABLE====="), out);
    assertEquals(0, p.exitValue(), out);
  }

  /**
   * The local search of a scheduling model takes half of the time left: once the time-out has
   * passed, half of the millisecond left was a time limit of 0, which local search reads as none,
   * and it ran until its patience ran out (5 s by default, here 10 minutes), 5 s past -t 5 on the
   * rcpsp instances of upTo5sec in process.
   */
  @Test
  void localSearchStopsWhenTheTimeOutHasPassed() throws IOException {
    int[] d = {3, 10, 2, 5, 2, 8, 8, 8, 7, 4, 2, 8, 1, 7, 7};
    String r1 = "2,5,1,4,0,2,0,0,0,5,4,0,3,5,1";
    String r2 = "6,11,0,8,3,12,7,7,8,3,5,3,10,3,12";
    int[][] before = {
      {0, 3}, {1, 11}, {2, 14}, {3, 4}, {4, 13}, {5, 13}, {7, 10}, {9, 10}, {9, 11}, {9, 12},
      {10, 11}, {10, 14}
    };
    StringBuilder model = new StringBuilder();
    StringJoiner starts = new StringJoiner(",");
    StringJoiner durations = new StringJoiner(",");
    for (int i = 0; i < d.length; i++) {
      model.append("var 0..82: s").append(i).append(" :: output_var;\n");
      starts.add("s" + i);
      durations.add(Integer.toString(d[i]));
    }
    model.append("var 0..82: ms :: output_var;\n");
    model.append(
        "constraint jacop_cumulative([%s],[%s],[%s],5);\n".formatted(starts, durations, r1));
    model.append(
        "constraint jacop_cumulative([%s],[%s],[%s],12);\n".formatted(starts, durations, r2));
    for (int[] p : before) {
      model.append("constraint int_lin_le([1,-1],[s%d,s%d],%d);\n".formatted(p[0], p[1], -d[p[0]]));
    }
    for (int i = 0; i < d.length; i++) {
      model.append("constraint int_lin_le([1,-1],[s%d,ms],%d);\n".formatted(i, -d[i]));
    }
    model.append("solve minimize ms;\n");
    Path fzn = tmp.resolve("rcpsp.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    // the time-out passes as the search starts: a millisecond is left from then on
    boolean[] late = {false};
    Options opt =
        new Options(
            new String[] {
              "-f",
              "--lcg",
              "on",
              "--free-config",
              "ls-patience=600000",
              "-t",
              "60000",
              fzn.toString()
            }) {
          @Override
          public int getRemainingTimeOut() {
            late[0] |=
                StackWalker.getInstance()
                    .walk(s -> s.anyMatch(f -> f.getMethodName().equals("executeLcgSearch")));
            return late[0] ? 1 : super.getRemainingTimeOut();
          }
        };
    String out = assertTimeoutPreemptively(Duration.ofSeconds(60), () -> runInThisJvm(opt, fzn));
    assertTrue(out.contains("----------"), out);
  }

  @Test
  void linearOverlapDetectorStopsAtTheTimeOut() throws IOException, ParseException {
    // the factoring of common sub-sums stops at its work limit, about 10 s, and did not look at
    // the time-out: two rows of 100,000 common terms ran 9 s past -t 1000
    int n = 5000;
    StringBuilder model = new StringBuilder();
    StringJoiner vars = new StringJoiner(",");
    StringJoiner a = new StringJoiner(",");
    StringJoiner b = new StringJoiner(",");
    for (int i = 0; i < n; i++) {
      model.append("var 0..3: x").append(i).append(";\n");
      vars.add("x" + i);
      a.add(Integer.toString(1 + i % 7));
      b.add(Integer.toString(2 + i % 5));
    }
    model.append("constraint int_lin_le([%s],[%s],%d);\n".formatted(a, vars, 3 * n));
    model.append("constraint int_lin_le([%s],[%s],%d);\n".formatted(b, vars, 4 * n));
    model.append("solve satisfy;\n");
    Path fzn = tmp.resolve("overlap.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    CheckCountingOptions opt =
        new CheckCountingOptions(new String[] {"-t", "60000", fzn.toString()});
    try (java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
      Parser parser = new Parser(input);
      parser.setOptions(opt);
      parser.cc.setOptions(opt);
      SimpleNode tree = parsedItems(parser);
      opt.armed = true;
      // the scans of the two constraints pass, the factoring of the rows does not
      opt.passAfter = 4;
      LinearOverlapDetector detector = new LinearOverlapDetector(parser.cc.support);
      assertThrows(ModelTimeOut.class, () -> detector.detect(tree));
    }
  }

  @Test
  void coveringDominanceKeepsTheLowerBoundOfTheObjective() throws IOException {
    // 120 columns of costs 1..120 in one clause: every column but the first is dominated by it, so
    // column dominance fixed 119 of them to 0, although the cost must be at least 5 (its domain,
    // or a constraint): only the column of cost 1 was left, and the model was unsatisfiable
    StringBuilder decl = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    StringJoiner xs = new StringJoiner(",");
    StringJoiner ys = new StringJoiner(",");
    StringJoiner cs = new StringJoiner(",");
    for (int i = 0; i < 120; i++) {
      decl.append("var bool: x").append(i).append(";\nvar 0..1: y").append(i).append(";\n");
      cons.append("constraint bool2int(x").append(i).append(",y").append(i).append(");\n");
      xs.add("x" + i);
      ys.add("y" + i);
      cs.add(Integer.toString(i + 1));
    }
    cons.append("constraint bool_clause([").append(xs).append("],[]);\n");
    cons.append("constraint int_lin_eq([%s,-1],[%s,cost],0);\n".formatted(cs, ys));
    String inDomain = decl + "var 5..100000: cost :: output_var;\n" + cons;
    String byConstraint =
        decl + "var 0..100000: cost :: output_var;\n" + cons + "constraint int_le(5,cost);\n";
    for (String model : List.of(inDomain, byConstraint)) {
      String out = run(model + "solve minimize cost;\n", "--lcg", "on")[0];
      assertTrue(out.contains("cost = 5;\n----------\n=========="), out);
    }
  }

  @Test
  void fixedOptimisationTasteCutByTheTimeOutProvesNoOptimum() throws IOException {
    // fixed search without a solution tastes the search without learning; kept, it found
    // solutions and ran into the time-out before the end of its tree, and the run still ended
    // with ========== as if it had proved the optimum. Seven pigeons whose first must take the
    // last hole, then a permutation of 13 under a weighted sum that branch and bound does not
    // close in a few seconds
    int n = 7;
    int m = 13;
    StringBuilder model = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    StringJoiner order = new StringJoiner(",");
    StringJoiner nonZero = new StringJoiner(",");
    for (int v = 1 - n; v <= n - 1; v++) {
      if (v != 0) {
        nonZero.add(Integer.toString(v));
      }
    }
    for (int i = 1; i <= n; i++) {
      model.append("var 1..%d: p%d :: output_var;\n".formatted(i == 1 ? n : n - 1, i));
      order.add("p" + i);
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        model.append("var {%s}: d%d_%d;\n".formatted(nonZero, i, j));
        cons.append("constraint int_lin_eq([1,-1,-1],[p%d,p%d,d%d_%d],0);\n".formatted(i, j, i, j));
      }
    }
    StringJoiner xs = new StringJoiner(",");
    StringJoiner ws = new StringJoiner(",");
    for (int i = 0; i < m; i++) {
      model.append("var 1..%d: x%d :: output_var;\n".formatted(m, i));
      for (int j = 0; j < i; j++) {
        cons.append("constraint int_ne(x%d,x%d);\n".formatted(j, i));
      }
      xs.add("x" + i);
      order.add("x" + i);
      ws.add(Integer.toString(1 + (7 * i + 3) % 29));
    }
    model.append("var 0..1000000: obj :: output_var;\n").append(cons);
    model.append("constraint int_lin_eq([%s,1000,-1],[%s,p1,obj],0);\n".formatted(ws, xs));
    model.append(
        "solve :: int_search([%s],input_order,indomain_min,complete) minimize obj;\n"
            .formatted(order));
    String out =
        run(
            model.toString(),
            "--lcg",
            "on",
            "--lp",
            "off",
            "-t",
            "3000",
            "--free-config",
            "lcg-fixed-at=0.0001,lcg-fixed-ratio=-1")[0];
    assertTrue(out.contains("----------"), out);
    assertFalse(out.contains("=========="), out);
  }

  @Test
  void setUnionTakesNoReifiedLiteralThatATabulatedGroupDropped() throws IOException {
    // b <-> x = 0 belongs to a group with a modulo that the intension table detection replaced by
    // a table over x and y, leaving b without constraints; the set union detection still took b
    // for the literal [x = 0] of the singleton {x}, so 0 in U no longer forced x = 0
    StringBuilder model = new StringBuilder();
    model.append("var 0..1: x :: output_var;\nvar 1..3: y :: output_var;\n");
    model.append("var 0..3: m;\nvar bool: b;\nvar bool: b2;\n");
    for (int i = 2; i <= 8; i++) {
      model.append("var 2..9: e").append(i).append(";\n");
    }
    for (int i = 1; i <= 8; i++) {
      model.append("var set of 0..9: S").append(i).append(";\n");
    }
    for (int i = 1; i <= 6; i++) {
      model.append("var set of 0..9: T").append(i).append(";\n");
    }
    model.append("var set of 0..9: U :: output_var;\n");
    model.append("constraint int_mod(y, 2, m);\nconstraint int_eq_reif(m, 0, b2);\n");
    model.append("constraint int_eq_reif(x, 0, b);\nconstraint bool_clause([b, b2], []);\n");
    for (int i = 1; i <= 8; i++) {
      model.append("constraint set_card(S").append(i).append(", 1);\n");
      model.append("constraint set_in(").append(i == 1 ? "x" : "e" + i);
      model.append(", S").append(i).append(");\n");
    }
    String previous = "S1";
    for (int i = 2; i <= 8; i++) {
      String union = i == 8 ? "U" : "T" + (i - 1);
      model.append("constraint set_union(").append(previous).append(", S").append(i);
      model.append(", ").append(union).append(");\n");
      previous = union;
    }
    model.append("constraint set_in(0, U);\nsolve satisfy;\n");
    for (String lcg : new String[] {"off", "on"}) {
      String out = run(model.toString(), "--lcg", lcg)[0];
      assertTrue(out.contains("x = 0;\n"), out);
    }
  }

  @Test
  void clausalModelImposesNoValueTheStoreGaveADroppedVariable() throws IOException {
    // the forced intension table detection drops x and its literals b3, b4, b10 with the group of
    // x; the channel of the implications b3 -> x = -1, b10 -> x = 1 stays over them, a component
    // that the component split fixes to x = -1, b3 = b10 = 0, which the CNF of the whole model
    // then imposed: b3 \/ b4 and b4 <-> x = 1 made it unsatisfiable, and the model was UNSAT
    String model =
        "var {-1, 1}: x;\nvar bool: b3;\nvar bool: b4;\nvar bool: b5 :: output_var;\n"
            + "var bool: b6 :: output_var;\nvar bool: b8 :: output_var;\nvar bool: b10;\n"
            + "var bool: o :: output_var = b5;\n"
            + "constraint int_eq_imp(x, -1, b3);\nconstraint int_eq_reif(x, 1, b4);\n"
            + "constraint bool_clause([b3, b4], []);\nconstraint int_ne_reif(x, -1, b6);\n"
            + "constraint bool_xor(b5, b6, b8);\nconstraint int_eq_imp(x, 1, b10);\n"
            + "solve satisfy;\n";
    System.setProperty("org.jacop.fz.intensionTable", "force");
    try {
      String out = run(model, "--lcg", "on")[0];
      assertTrue(out.contains("----------"), out);
    } finally {
      System.clearProperty("org.jacop.fz.intensionTable");
    }
  }

  // x and y are printed, hs is not: the annotation decides hs between them, and every value of hs
  // completes the same assignments of y
  private static final String HIDDEN_BETWEEN_OUTPUTS =
      """
      var 1..2: x :: output_var;
      var 1..3: y :: output_var;
      var 0..2: hs;
      constraint int_lt(x,y);
      solve :: int_search([x,hs], input_order, indomain_min, complete) satisfy;
      """;

  private static final String HIDDEN_BETWEEN_OUTPUTS_ALL =
      "x = 1;\ny = 2;\n----------\nx = 1;\ny = 3;\n----------\nx = 2;\ny = 3;\n----------\n"
          + "==========\n";

  @Test
  void allSolutionsPrintEachOutputOnceWhenTheAnnotationDecidesHiddenVariables() throws IOException {
    // depth-first search printed x = 1, y = 2 and x = 1, y = 3 once for each value of hs: 9 lines
    // for 3 assignments, where LCG enumeration printed 3
    String[] out = run(HIDDEN_BETWEEN_OUTPUTS, "-a", "-s");
    assertTrue(out[0].startsWith(HIDDEN_BETWEEN_OUTPUTS_ALL), out[0]);
    assertTrue(out[0].contains("%%%mzn-stat: solutions=3\n"), out[0]);
    assertEquals(HIDDEN_BETWEEN_OUTPUTS_ALL, run(HIDDEN_BETWEEN_OUTPUTS, "-a", "--lcg", "on")[0]);
    assertEquals(HIDDEN_BETWEEN_OUTPUTS_ALL, run(HIDDEN_BETWEEN_OUTPUTS, "-a", "-f")[0]);
    // hs decided first: every assignment comes back once per value of hs
    String first = HIDDEN_BETWEEN_OUTPUTS.replace("[x,hs]", "[hs,x]");
    assertEquals(HIDDEN_BETWEEN_OUTPUTS_ALL, run(first, "-a")[0]);
    // no output: one solution
    String none = HIDDEN_BETWEEN_OUTPUTS.replace(" :: output_var", "");
    assertEquals("----------\n==========\n", run(none, "-a")[0]);
  }

  @Test
  void severalSolutionsAreDistinctWhenTheAnnotationDecidesHiddenVariables() throws IOException {
    // y is not printed: -n 3 printed x = 0 three times, once for each value of y
    String model =
        """
        var 0..2: x :: output_var;
        var 0..2: y;
        constraint int_lin_le([1,1],[x,y],3);
        solve :: int_search([x,y], input_order, indomain_min, complete) satisfy;
        """;
    String three = "x = 0;\n----------\nx = 1;\n----------\nx = 2;\n----------\n";
    assertEquals(three, run(model, "-n", "3")[0]);
    // more asked for than there are: all of them, and the search is complete
    assertEquals(three + "==========\n", run(model, "-n", "5")[0]);
    assertEquals(three + "==========\n", run(model, "-n", "5", "--lcg", "on")[0]);
  }

  @Test
  void presolvedSearchPrintsEachOutputOnceWhenTheAnnotationDecidesHiddenVariables()
      throws IOException {
    // presolve searches copies of the variables, as the default engine does under --presolve on
    String model =
        """
        var 1..2: x :: output_var;
        var 1..3: y :: output_var;
        var 0..2: hs;
        var 0..2: g;
        constraint int_lt(x,y);
        constraint int_le(hs,g);
        constraint int_lin_le([1,1],[x,g],3);
        solve :: int_search([hs,x], input_order, indomain_min, complete) satisfy;
        """;
    String all = HIDDEN_BETWEEN_OUTPUTS_ALL;
    assertEquals(all, run(model, "-a", "--presolve", "on")[0]);
    assertEquals(all, run(model, "-a", "--presolve", "off")[0]);
    assertEquals(
        "x = 1;\ny = 2;\n----------\nx = 1;\ny = 3;\n----------\n",
        run(model, "-n", "2", "--presolve", "on")[0]);
  }

  @Test
  void allSolutionsOfASearchWithARestartAnnotationPrintEachOutputOnce() throws IOException {
    // the restart annotation in the sequence does not restart a search for all solutions
    String model =
        HIDDEN_BETWEEN_OUTPUTS.replace(
            ":: int_search([x,hs], input_order, indomain_min, complete)",
            ":: seq_search([int_search([x,hs], input_order, indomain_min, complete),"
                + " restart_luby(10)])");
    assertEquals(HIDDEN_BETWEEN_OUTPUTS_ALL, run(model, "-a")[0]);
    // free search runs the annotation's restarts and enumerates each output once
    String restarts = HIDDEN_BETWEEN_OUTPUTS.replace("complete)", "complete) :: restart_luby(10)");
    assertEquals(HIDDEN_BETWEEN_OUTPUTS_ALL, run(restarts, "-a", "-f")[0]);
  }

  @Test
  void onlyAnAnnotationOverHiddenVariablesKeepsTheOutputsPrinted() throws IOException {
    // an annotation over printed variables: nothing is kept, and the statistics have no keys
    String printed = HIDDEN_BETWEEN_OUTPUTS.replace("[x,hs]", "[x,y]");
    String[] out = run(printed, "-a", "--search-statistics");
    assertTrue(out[0].contains(HIDDEN_BETWEEN_OUTPUTS_ALL), out[0]);
    assertFalse(out[0].contains("peakOutputKeys"), out[0]);
    // nor over a hidden variable that printed variables define (defines_var)
    String defined =
        """
        var 1..2: x :: output_var;
        var 1..3: y :: output_var;
        var 2..5: d;
        constraint int_lt(x,y);
        constraint int_lin_eq([1,-1,-1],[d,x,y],0) :: defines_var(d);
        solve :: int_search([d,x,y], input_order, indomain_min, complete) satisfy;
        """;
    out = run(defined, "-a", "--search-statistics");
    assertEquals(
        HIDDEN_BETWEEN_OUTPUTS_ALL,
        out[0]
            .lines()
            .filter(line -> !line.startsWith("%") && !line.isEmpty())
            .collect(Collectors.joining("\n", "", "\n")),
        out[0]);
    assertFalse(out[0].contains("peakOutputKeys"), out[0]);
    // hidden variables decided once the outputs are fixed: their other values are not searched,
    // and no key is kept
    String last =
        """
        var 0..2: x :: output_var;
        var 0..2: y;
        var 0..3: z;
        constraint int_lin_le([1,1,1],[x,y,z],4);
        solve :: int_search([x,y,z], input_order, indomain_min, complete) satisfy;
        """;
    out = run(last, "-a", "--search-statistics");
    assertTrue(
        out[0].contains("x = 0;\n----------\nx = 1;\n----------\nx = 2;\n----------\n=========="),
        out[0]);
    assertTrue(out[0].contains("%%%mzn-stat: peakOutputKeys=0\n"), out[0]);
    assertTrue(out[0].contains("%%%mzn-stat: repeatedOutputs=0\n"), out[0]);
    // a hidden variable decided first: the keys of the solutions below it are kept
    out = run(HIDDEN_BETWEEN_OUTPUTS.replace("[x,hs]", "[hs,x]"), "-a", "--search-statistics");
    assertTrue(out[0].contains("%%%mzn-stat: peakOutputKeys=3\n"), out[0]);
    assertTrue(out[0].contains("%%%mzn-stat: repeatedOutputs=6\n"), out[0]);
  }

  @Test
  void valuePrecedenceKeepsAnOptimumTheMaximumObjectiveCanTake() throws IOException {
    // relabelling the colours in the order of their first use lowers the largest one, which the
    // objective defined as the maximum must then take: z in 3..5 (or {1, 3, 4, 5}) cannot take 2,
    // and value precedence over 1..5 made the model UNSAT instead of z = 3
    for (String dom : new String[] {"3..5", "{1,3,4,5}"}) {
      String model =
          "var 1..5: x1 :: output_var;\nvar 1..5: x2 :: output_var;\n"
              + "var "
              + dom
              + ": z :: output_var;\nconstraint int_ne(x1, x2);\n"
              + "constraint jacop_maximum(z, [x1, x2]);\nsolve minimize z;\n";
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "--symmetry", "on", "--lcg", lcg)[0];
        assertTrue(out.contains("z = 3;\n----------\n=========="), out);
      }
    }
  }

  @Test
  void lateCountDominanceKeepsTheOptimumOfTheSymmetryBreakingOrder() throws IOException {
    // three identical tasks on one machine, of which one can be on time: the dominance rule of
    // LateCount kept the first task on time whenever another one was, and the lex-leader
    // constraints of the symmetric tasks (s1 >= s2 >= s3 under indomain_max, s3 <= s2 <= s1 in the
    // order of the annotation) put another one first: no schedule with one task on time remained,
    // and the optimum 2 became 3
    String head =
        "var 0..10: s1 :: output_var;\nvar 0..10: s2 :: output_var;\nvar 0..10: s3 :: output_var;\n"
            + "var bool: b1;\nvar bool: b2;\nvar bool: b3;\nvar 0..1: y1;\nvar 0..1: y2;\n"
            + "var 0..1: y3;\nvar 0..3: z :: output_var;\n"
            + "constraint jacop_cumulative([s1,s2,s3],[2,2,2],[1,1,1],1);\n"
            + "constraint int_le_reif(1, s1, b1);\nconstraint int_le_reif(1, s2, b2);\n"
            + "constraint int_le_reif(1, s3, b3);\nconstraint bool2int(b1, y1);\n"
            + "constraint bool2int(b2, y2);\nconstraint bool2int(b3, y3);\n"
            + "constraint int_lin_eq([1,1,1,-1],[y1,y2,y3,z],0);\n";
    for (String search :
        new String[] {
          "int_search([s1,s2,s3], input_order, indomain_max, complete)",
          "int_search([s3,s2,s1], input_order, indomain_min, complete)"
        }) {
      String model = head + "solve :: " + search + " minimize z;\n";
      String out = run(model, "--symmetry", "on")[0];
      assertTrue(out.contains("z = 2;\n----------\n=========="), out);
    }
  }

  @Test
  void searchOverEveryVariablePrintsTheFixedOutputOnce() throws IOException {
    // no annotation and x fixed at the root: the search of the default variables decided g and h,
    // and -a printed x = 1 once for each of their six assignments
    String model =
        """
        var 1..2: x :: output_var;
        var 1..3: h;
        var 1..3: g;
        constraint int_le(x,1);
        constraint int_le(g,h);
        solve satisfy;
        """;
    String once = "x = 1;\n----------\n==========\n";
    assertEquals(once, run(model, "-a", "--default-search", "input", "--lcg", "off")[0]);
    assertEquals(once, run(model, "-n", "3", "-cs", "--lcg", "off")[0]);
    // without output, the empty assignment once
    String none = model.replace(" :: output_var", "");
    assertEquals("----------\n==========\n", run(none, "-n", "3", "-cs", "--lcg", "off")[0]);
  }

  @Test
  void annotationOverAPrintedIntegerOfABooleanKeepsNoOutputKey() throws IOException {
    // e is printed and is bool2int of b, which stands for e in the search: the annotation names
    // only a printed variable, yet every solution kept a key and the statistics had the counters
    String model =
        """
        var 0..1: e :: output_var;
        var bool: b;
        var 0..1: x :: output_var;
        constraint bool2int(b,e);
        solve :: int_search([e],input_order,indomain_min,complete) satisfy;
        """;
    for (String presolve : new String[] {"off", "on"}) {
      String[] out =
          run(model, "-a", "-s", "--search-statistics", "--lcg", "off", "--presolve", presolve);
      assertTrue(
          out[0].contains(
              "e = 0;\nx = 0;\n----------\ne = 0;\nx = 1;\n----------\ne = 1;\nx = 0;\n"
                  + "----------\ne = 1;\nx = 1;\n----------\n"),
          out[0]);
      assertTrue(out[0].contains("\n==========\n"), out[0]);
      assertFalse(out[0].contains("peakOutputKeys"), out[0]);
    }
  }

  @Test
  void valuePrecedenceComesFirstInTheLexLeaderOrderOfTheAnnotation() throws IOException {
    // swapping the values 1 and 2 also swaps the counts c1, c2 and d1, d2; the annotation ranks
    // the counts first, and the lex-leader constraint of the exchange of (x1, c) with (w1, d) in
    // that order wanted x1 = 2 while the precedence chain over x1, w1 wanted x1 = 1: UNSAT
    String model =
        "var 1..2: x1 :: output_var;\nvar 1..2: w1 :: output_var;\n"
            + "var 0..1: c1;\nvar 0..1: c2;\nvar 0..1: d1;\nvar 0..1: d2;\n"
            + "constraint jacop_gcc([x1], [c1, c2], 1);\n"
            + "constraint jacop_gcc([w1], [d1, d2], 1);\n"
            + "constraint int_ne(x1, w1);\n"
            + "solve :: int_search([c1, d1, c2, d2, x1, w1], input_order, indomain_min, complete)"
            + " satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "--symmetry", "on", "--lcg", lcg)[0];
      assertTrue(out.contains("----------"), out);
    }
  }

  @Test
  void valuePrecedenceWithTheModelsLexLeaderComparesItsVariablesFirst() throws IOException {
    // the model's own lex-leader constraint of the exchange of (x1, c) with (w1, d) compares the
    // counts first, which swapping the values 1 and 2 moves: with it the precedence chain over
    // x1, w1 (x1 = 1) left no solution of x1 = 2, the only one
    String model =
        "var 1..2: x1 :: output_var;\nvar 1..2: w1 :: output_var;\n"
            + "var 0..1: c1;\nvar 0..1: c2;\nvar 0..1: d1;\nvar 0..1: d2;\n"
            + "constraint jacop_gcc([x1], [c1, c2], 1);\n"
            + "constraint jacop_gcc([w1], [d1, d2], 1);\n"
            + "constraint int_ne(x1, w1);\n"
            + "constraint jacop_lex_lesseq_int([c1, d1, c2, d2, x1, w1], [d1, c1, d2, c2, w1, x1]);\n"
            + "solve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "--symmetry", "on", "--lcg", lcg)[0];
      assertTrue(out.contains("x1 = 2;\nw1 = 1;\n----------"), out);
    }
  }

  @Test
  void portfolioThreadWithoutSymmetryBreakingKeepsItsCoveringClausesToItself() throws IOException {
    // set covering with identical and dominated columns: the lcg-lits thread's symmetry search
    // runs out of time and posts nothing, and covering dominance fixes columns the other thread's
    // lex-leader constraints keep; the clauses learnt under those fixings counted as clauses of the
    // shared model and the given thread proved 16 or 17 optimal (3 of 8 runs), the optimum is 14
    String model;
    try (java.io.InputStream in =
        FlatzincFrontEndTest.class.getResourceAsStream("covering-portfolio.fzn")) {
      model = new String(in.readAllBytes(), StandardCharsets.UTF_8);
    }
    java.util.function.LongSupplier clock = SymmetryBreaking.clock;
    String min = System.getProperty("org.jacop.fz.coveringDominance.min");
    try {
      System.setProperty("org.jacop.fz.coveringDominance.min", "1");
      // in the lcg-lits thread each reading of the clock is 1000 s after the one before
      java.util.concurrent.atomic.AtomicLong late = new java.util.concurrent.atomic.AtomicLong();
      SymmetryBreaking.clock =
          () ->
              "jacop-portfolio-lcg-lits".equals(Thread.currentThread().getName())
                  ? late.getAndAdd(1_000_000_000_000L)
                  : System.nanoTime();
      for (int k = 0; k < 8; k++) {
        String out = run(model, "-p", "2", "--symmetry", "on", "--lcg", "on", "-t", "60000")[0];
        if (out.contains("==========")) {
          assertTrue(out.contains("obj = 14;\n"), out);
        }
      }
    } finally {
      SymmetryBreaking.clock = clock;
      if (min == null) {
        System.clearProperty("org.jacop.fz.coveringDominance.min");
      } else {
        System.setProperty("org.jacop.fz.coveringDominance.min", min);
      }
    }
  }

  @Test
  void aModelSolvedTwiceInOneJvmSearchesTheSameTree() throws IOException {
    // the ids of variables created without one counted in the JVM, and LCG orders the Boolean
    // variables by id: the second run in the same JVM took 41 nodes and another solution, the
    // first 46, as every run of its own JVM
    String model = Files.readString(Path.of("src/test/fz/mznlib", "hook_cumulatives_opt.fzn"));
    String[] args = {"-f", "-s", "--lcg", "on", "--symmetry", "on"};
    String first = withoutTimes(run(model, args)[0]);
    for (int k = 0; k < 3; k++) {
      assertEquals(first, withoutTimes(run(model, args)[0]));
    }
  }

  private static String withoutTimes(String out) {
    return out.lines()
        .filter(l -> !(l.startsWith("%%%mzn-stat:") && l.matches("(?i).*(time|mem).*=.*")))
        .collect(java.util.stream.Collectors.joining("\n"));
  }

  @Test
  void lazyClauseGenerationRunsUnderATurkishDefaultLocale() throws IOException {
    // the branching name "activity" upper-cased in the Turkish locale is "ACT\u0130V\u0130TY"
    // (dotted capital I), which is no Branching constant: every LCG run stopped with an error
    String model =
        "var 1..10: x :: output_var;\nvar 1..10: y :: output_var;\n"
            + "constraint int_lin_le([1, 1], [x, y], 12);\nconstraint int_ne(x, y);\n"
            + "solve maximize x;\n";
    Locale locale = Locale.getDefault();
    try {
      Locale.setDefault(Locale.forLanguageTag("tr-TR"));
      for (String free : new String[] {"-s", "-f"}) {
        String out = run(model, "--lcg", "on", free)[0];
        assertTrue(out.contains("x = 10;\ny = 1;\n----------\n=========="), out);
      }
    } finally {
      Locale.setDefault(locale);
    }
  }

  @Test
  void statisticsPrintTheirTimeWithADecimalPointInEveryDefaultLocale() throws IOException {
    // the time statistic was formatted in the default locale: "time=0,170" in Polish or German
    String model = "var 1..3: x :: output_var;\nconstraint int_ne(x, 2);\nsolve satisfy;\n";
    Locale locale = Locale.getDefault();
    try {
      Locale.setDefault(Locale.forLanguageTag("pl-PL"));
      String out = run(model, "-s")[0];
      assertTrue(Pattern.compile("%%%mzn-stat: time=[0-9]+\\.[0-9]{3} ").matcher(out).find(), out);
    } finally {
      Locale.setDefault(locale);
    }
  }

  @Test
  void freeSearchPrintsTheObjectiveOfTheBestSolutionAfterLocalSearch() throws IOException {
    // local search printed makespans 499 and 493 and then ended on a worse schedule, whose cost
    // 682 LCG took as its incumbent: the solution printed was 493, the objective statistic 682
    String model = Files.readString(Path.of("src/test/fz/regression/rcpsp_j3033_2.fzn"));
    String out =
        run(model, "--lcg", "on", "-f", "--free-config", "fixed-first=0", "-s", "-t", "20000")[0];
    assertTrue(out.contains("objective = 493;\n") && out.contains("----------\n=========="), out);
    assertTrue(out.contains("%%%mzn-stat: objective=493\n"), out);
  }

  @Test
  void amongAHugeSetIsCompiledWithoutListingTheSet() throws IOException {
    // the clausal compiler of LCG listed the set's 10^9 values: out of memory, =====UNKNOWN=====
    String model =
        "var 0..3: x :: output_var;\nvar 0..3: y;\nvar 0..1: n;\n"
            + "constraint jacop_among([x, y], 0..1000000000, n);\nsolve satisfy;\n";
    assertTrue(run(model, "--lcg", "on")[0].endsWith("=====UNSATISFIABLE=====\n"));
    // the set's values in the variables' domains count
    String some =
        "var 0..3: x :: output_var;\nvar 0..3: y :: output_var;\nvar 0..2: n;\n"
            + "constraint jacop_among([x, y], {1, 3, 5, 1000000000}, n);\n"
            + "constraint int_eq(n, 2);\nsolve satisfy;\n";
    assertEquals(
        solveAll(some),
        new TreeSet<>(solveAllInOrder(some, "--lcg", "on")),
        "LCG -a against the default");
    assertEquals(4, solveAll(some).size());
  }

  @Test
  void countStepCostBoundBeyondIntIsLeftOut() throws IOException {
    // the least cost -2.4e9 of the counted terms was cast to int for the domain of their sum:
    // it wrapped to a positive singleton and the model was reported unsatisfiable
    String model =
        "var 1..1: x1 :: output_var;\nvar 1..2: x2 :: output_var;\nvar 1..2: x3 :: output_var;\n"
            + "var 0..3: c;\nvar bool: b;\nvar -500000000..-400000000: y;\n"
            + "var 400000000..450000000: z;\nvar -536870909..536870909: obj :: output_var;\n"
            + "constraint jacop_count([x1, x2, x3], 1, c);\nconstraint int_le_reif(c, 0, b);\n"
            + "constraint jacop_if_then_else_int([b, true], [-500000000, -400000000], y);\n"
            + "constraint int_lin_eq([6, 6, -1], [y, z, obj], 0);\nsolve minimize obj;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "--lcg", lcg)[0];
      assertTrue(out.contains("obj = 0;\n----------\n=========="), out);
    }
  }

  @Test
  void countersOfCountValuesDeclaredWithoutBoundsKeepTheSearchComplete() throws IOException {
    // the counters of count_values, declared var int, were narrowed to JaCoP's range without a
    // bound
    // that kept them within it, so the only solution of hakank_farm_puzzle was printed without
    // ========== (and a maximum count without its proof)
    String model =
        "var {2,4}: a;\nvar {2,4}: b;\nvar {2,4}: c;\nvar int: n0;\nvar int: n2;\nvar int: n4;\n"
            + "array [1..3] of var int: x :: output_array([1..3]) = [a,b,c];\n"
            + "array [1..3] of var int: n :: output_array([1..3]) = [n0,n2,n4];\n"
            + "constraint int_lin_eq([1,1,1],[a,b,c],10);\n"
            + "constraint jacop_count_values(x,[0,2,4],n);\n";
    String all = run(model + "solve satisfy;\n", "-n", "1000")[0];
    assertEquals(3, all.split("----------", -1).length - 1, all);
    assertTrue(all.endsWith("----------\n==========\n"), all);
    String max = run(model + "solve maximize n4;\n")[0];
    assertTrue(max.endsWith("n = array1d(1..3, [0, 1, 2]);\n----------\n==========\n"), max);
  }

  @Test
  void presolveKeepsTheNarrowingOfUndeclaredBoundsOutOfTheOptimalityClaim() throws IOException {
    // k = 1 needs y = x * x >= 536800000 with x mod 5 = 3: x = 23173 gives y = 536987929, beyond
    // JaCoP's range, so the narrowed search finds only k = 0. The copy of the tables made for the
    // presolved store dropped the record of the narrowing, and k = 0 was printed with ==========
    String model =
        "var 0..30000: x :: output_var;\nvar int: y;\nvar 0..4: r;\nvar 0..1: k :: output_var;\n"
            + "var bool: b;\nconstraint int_times(x,x,y);\n"
            + "constraint int_le_reif(536800000,y,b);\nconstraint bool2int(b,k);\n"
            + "constraint int_mod(x,5,r);\nconstraint int_eq(r,3);\nsolve maximize k;\n";
    for (String presolve : List.of("off", "on")) {
      String out = run(model, "--presolve", presolve)[0];
      assertTrue(out.contains("k = 0;\n----------\n"), out);
      assertFalse(out.contains("=========="), "--presolve " + presolve + ":\n" + out);
    }
    // a narrowing that the rows show harmless still lets presolve prove the optimum
    String bounded =
        "var int: y :: output_var;\nvar 0..10: x :: output_var;\nvar 0..10: z :: output_var;\n"
            + "constraint int_lin_le([1,-1],[x,y],0);\nconstraint int_lin_le([1,-1],[z,y],-3);\n"
            + "constraint int_lin_le([-1,-1],[x,z],-12);\nsolve minimize y;\n";
    String out = run(bounded, "--presolve", "on")[0];
    assertTrue(out.contains("y = 8;") && out.endsWith("----------\n==========\n"), out);
  }

  @Test
  void floatRowsOverImagesOfIntegersBoundTheirNarrowedDomains() throws IOException {
    // mip3: B, C and D are declared var int and bounded only by float rows over their int2float
    // images; the optimum 36 was printed without ==========
    String mip3 =
        "var int: B :: output_var;\nvar int: C :: output_var;\nvar int: D :: output_var;\n"
            + "var float: fb;\nvar float: fc;\nvar float: fd;\nvar float: obj;\n"
            + "constraint int2float(D,fd);\nconstraint int2float(B,fb);\nconstraint int2float(C,fc);\n"
            + "constraint float_lin_le([2.0,2.0,1.0],[fc,fb,fd],30.0);\n"
            + "constraint float_lin_le([2.0,1.5,3.0],[fc,fb,fd],25.0);\n"
            + "constraint float_lin_le([1.0,2.0,1.0],[fc,fb,fd],20.0);\n"
            + "constraint int_le(0,B);\nconstraint int_le(0,C);\nconstraint int_le(0,D);\n"
            + "constraint float_lin_eq([1.0,3.0,3.0,-1.0],[fc,fb,fd,obj],0.0);\n"
            + "solve maximize obj;\n";
    String out = run(mip3)[0];
    assertTrue(out.endsWith("B = 8;\nC = 0;\nD = 4;\n----------\n==========\n"), out);
    // rows that bound x only beyond the range, or not at all, prove nothing: x = 600000000,
    // unbounded, x + fz <= 10 with fz a float variable of its own, a reified row
    String x = "var int: x :: output_var;\nvar float: fx;\nconstraint int2float(x,fx);\n";
    for (String rows :
        List.of(
            "constraint int_le(0,x);\nconstraint float_lin_le([2.0],[fx],1.2e9);\n",
            "constraint float_lin_le([-1.0],[fx],5.0);\n",
            "var float: fz;\nconstraint int_le(0,x);\n"
                + "constraint float_lin_le([1.0,1.0],[fx,fz],10.0);\n",
            "var bool: b;\nconstraint int_le(0,x);\n"
                + "constraint float_lin_le_reif([1.0],[fx],10.0,b);\n")) {
      for (String presolve : List.of("off", "on")) {
        String o = run(x + rows + "solve maximize x;\n", "--presolve", presolve)[0];
        assertFalse(o.contains("=========="), rows + o);
      }
    }
    assertTrue(
        run(
            x
                + "constraint int_le(0,x);\nconstraint float_lin_le([1.0],[fx],10.5);\n"
                + "solve maximize x;\n")[0]
            .endsWith("x = 10;\n----------\n==========\n"));
  }

  @Test
  void aFactorThatMattersOnlyThroughAProductWithANonNegativeFactorKeepsTheOptimum()
      throws IOException {
    // shortest_path1: c is declared var int, at least 0, and occurs only as a factor of f * c = p
    // with f >= 0; the optimum was printed without ==========
    String head =
        "var int: c;\nvar int: p;\nvar int: z :: output_var;\n"
            + "constraint int_le(0,c);\nconstraint int_times(f,c,p);\n";
    // int_ne keeps z <= 1 consistent for the bounds of the rows, so only the rule proves z = 2
    String rest =
        "constraint int_ne(g,1);\nconstraint int_lin_eq([1,1,-1],[p,g,z],0);\nsolve minimize z;\n";
    List<String> positives =
        List.of(
            "var 0..1: f;\nvar 1..5: g;\n" + head + rest,
            "var int: f;\nvar 1..5: g;\n"
                + head
                + "constraint int_le(0,f);\nconstraint int_le(f,1);\n"
                + rest);
    for (String model : positives) {
      for (String presolve : List.of("off", "on")) {
        assertTrue(
            run(model, "--presolve", presolve)[0].endsWith("z = 2;\n----------\n==========\n"),
            model);
      }
    }
    // near misses whose true optimum lies beyond the clamp: no optimality claim
    List<String> nearMisses =
        List.of(
            // the other factor may be negative
            "var -1..1: f;\n"
                + head
                + "constraint int_lin_eq([1,-1],[p,z],0);\nsolve minimize z;\n",
            // c occurs elsewhere
            "var 0..1: f;\nvar int: m;\n"
                + head
                + "constraint int_max(c,f,m);\nconstraint int_lin_eq([1,-1,-1],[p,m,z],0);\nsolve minimize z;\n",
            // maximisation
            "var 0..1: f;\n" + head + "constraint int_lin_eq([1,-1],[p,z],0);\nsolve maximize z;\n",
            // negative coefficient of the product in the objective
            "var 0..1: f;\n"
                + head
                + "constraint int_lin_eq([-1,-1],[p,z],0);\nsolve minimize z;\n",
            // the product is forced beyond the clamp by another constraint
            "var 0..1: f;\nvar 0..1000000: q :: output_var;\n"
                + head
                + "constraint int_lin_le([-1,1],[p,q],-536870000);\n"
                + "constraint int_lin_eq([1,-2,-1],[p,q,z],0);\nsolve minimize z;\n");
    for (String model : nearMisses) {
      for (String presolve : List.of("off", "on")) {
        assertFalse(run(model, "--presolve", presolve)[0].contains("=========="), model);
      }
    }
  }

  @Test
  void regularImposeStopsAtTheTimeOut() throws IOException {
    // the layered graph of one regular constraint over 10,000 positions of an automaton of 200
    // states took 7 s to build at its impose, which did not look at -t 1000 (9 s in all)
    java.util.Random random = new java.util.Random(1);
    int length = 10_000;
    int states = 200;
    int symbols = 8;
    StringBuilder model = new StringBuilder();
    StringJoiner xs = new StringJoiner(",");
    for (int i = 0; i < length; i++) {
      model.append("var 1..").append(symbols).append(": x").append(i).append(";\n");
      xs.add("x" + i);
    }
    StringJoiner d = new StringJoiner(",");
    for (int k = 0; k < states * symbols; k++) {
      d.add(Integer.toString(random.nextInt(10) < 6 ? 1 + random.nextInt(states) : 0));
    }
    model.append(
        "constraint jacop_regular([%s],%d,%d,[%s],1,1..%d,1);\n"
            .formatted(xs, states, symbols, d, states));
    model.append("solve satisfy;\n");
    long start = System.nanoTime();
    String out = run(model.toString(), "-t", "1000")[0];
    long millis = (System.nanoTime() - start) / 1_000_000;
    assertTrue(out.contains("=====UNKNOWN=====\n%% =====TIME-OUT====="), out);
    assertTrue(millis < 5000, millis + " ms");
  }

  @Test
  void noLcgSolverIsSetUpOnceTheTimeOutHasPassed() throws IOException, ParseException {
    // the probes and hints before LCG can take the time-out; the set-up of the solver after them
    // (the clauses of its graphs, LNS, the core-guided phase) then took seconds more on large
    // models, for a search that stops at once
    Path fzn = tmp.resolve("lcglate.fzn");
    Files.writeString(
        fzn,
        "var 0..9: x :: output_var;\nvar 0..9: y :: output_var;\n"
            + "constraint int_lin_le([1,1],[x,y],12);\nsolve maximize x;\n",
        StandardCharsets.UTF_8);
    for (boolean late : new boolean[] {false, true}) {
      // the time-out passes for the check before the solver is set up, and only there
      Options opt =
          new Options(
              new String[] {
                "-t", "60000", "-f", "--lcg", "on", "--free-config", "fixed-first=0", fzn.toString()
              }) {
            @Override
            public boolean timeOutPassed() {
              return late
                  && StackWalker.getInstance()
                      .walk(f -> f.skip(1).findFirst())
                      .map(f -> f.getMethodName().equals("executeLcgSearch"))
                      .orElse(false);
            }
          };
      ByteArrayOutputStream bytes = new ByteArrayOutputStream();
      PrintStream originalOut = System.out;
      try (PrintStream capture = new PrintStream(bytes, true, StandardCharsets.UTF_8);
          java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
        System.setOut(capture);
        Parser parser = new Parser(input);
        parser.setOptions(opt);
        parser.model();
      } finally {
        System.setOut(originalOut);
      }
      String out = bytes.toString(StandardCharsets.UTF_8).replace("\r\n", "\n");
      if (late) {
        assertTrue(out.contains("%% =====TIME-OUT====="), out);
        assertFalse(out.contains("=========="), out);
      } else {
        assertTrue(out.contains("x = 9;\ny = "), out);
        assertTrue(out.contains("=========="), out);
      }
    }
  }

  @Test
  void mddLinearSumForgetsTheDiagramsOfAFinishedModel() throws InterruptedException {
    // the structure of each diagram was kept in a static map by the identity of its arrays and
    // never removed; keyed weakly by one array of the diagram while the graph of its
    // ExtensionalSupportMdd is shared by another, each map kept the key of the other alive: every
    // mdd of every model solved in the JVM stayed in memory (180 kB per run of mdd_a10)
    // (the other arrays go when the maps drop the entries of the collected key, at their next use)
    java.lang.ref.WeakReference<int[]> sources = mddLinearSumOnce();
    for (int i = 0; i < 100 && sources.get() != null; i++) {
      System.gc();
      Thread.sleep(5);
    }
    assertNull(sources.get());
  }

  private static java.lang.ref.WeakReference<int[]> mddLinearSumOnce() {
    org.jacop.core.Store store = new org.jacop.core.Store();
    org.jacop.core.IntVar[] x = {
      new org.jacop.core.IntVar(store, "x", 0, 1), new org.jacop.core.IntVar(store, "y", 0, 1)
    };
    // x + y = 1 over 0..1: root 1 -> 2 (x = 0) or 3 (x = 1), 2 -> terminal (y = 1), 3 -> (y = 0)
    int[] level = {1, 2, 2};
    int[] from = {1, 1, 2, 3};
    org.jacop.core.IntDomain[] label = {
      new org.jacop.core.IntervalDomain(0, 0),
      new org.jacop.core.IntervalDomain(1, 1),
      new org.jacop.core.IntervalDomain(1, 1),
      new org.jacop.core.IntervalDomain(0, 0)
    };
    int[] to = {2, 3, 0, 0};
    assertEquals(
        Long.valueOf(1), org.jacop.fz.constraints.MddLinearSum.sum(x, level, from, label, to));
    store.impose(new org.jacop.constraints.ExtensionalSupportMdd(x, level, from, label, to));
    assertTrue(store.consistency());
    return new java.lang.ref.WeakReference<>(from);
  }

  /**
   * A run of -s that an exception ends (here the output stream, which throws on the solution) left
   * its shutdown hook registered: in a JVM that went on, the hook kept the parser, its store and
   * its solver for the life of the JVM, and ran when the JVM exited (printing the stale statistics
   * of that run when it had not answered yet).
   */
  @Test
  void anExceptionThatEndsARunRemovesItsShutdownHook() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("hook.fzn");
    Files.writeString(fzn, "var 1..3: x :: output_var;\nsolve satisfy;\n");
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "--add-opens",
            "java.base/java.lang=ALL-UNNAMED",
            "-cp",
            System.getProperty("java.class.path"),
            ThrowingOutputRun.class.getName(),
            fzn.toString());
    pb.redirectErrorStream(true);
    Process p = pb.start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    boolean ended = p.waitFor(60, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    assertTrue(ended, out);
    assertTrue(out.contains("%% thrown: "), out);
    assertTrue(out.contains("%% hooks left: 0\n"), out);
    assertFalse(out.substring(out.indexOf("%% hooks left")).contains("mzn-stat"), out);
  }

  /** Solves a model with -s into an output stream that throws, then returns from main. */
  static final class ThrowingOutputRun {
    private ThrowingOutputRun() {}

    public static void main(String[] args) throws ReflectiveOperationException {
      PrintStream saved = System.out;
      System.setOut(
          new PrintStream(
              new OutputStream() {
                @Override
                public void write(int b) {
                  throw new IllegalStateException("output closed");
                }
              },
              true));
      try {
        new Fz2jacop().callMain(new String[] {"-s", args[0]});
      } catch (RuntimeException e) {
        saved.println("%% thrown: " + e.getMessage());
      } finally {
        System.setOut(saved);
      }
      Field hooks = Class.forName("java.lang.ApplicationShutdownHooks").getDeclaredField("hooks");
      hooks.setAccessible(true);
      long left;
      synchronized (Class.forName("java.lang.ApplicationShutdownHooks")) {
        left =
            ((Map<?, ?>) hooks.get(null))
                .keySet().stream().filter(h -> h instanceof RunWhenShuttingDown).count();
      }
      saved.println("%% hooks left: " + left);
    }
  }

  /**
   * The check of LCG after the search without learning first (fixed-first) is a virtual thread that
   * wakes after a delay; -n stops LCG by throwing from its solution listener, and the thread was
   * interrupted only when LCG returned normally: it woke after the run, stopped the old solver and
   * printed into whatever ran next in the JVM. The model: o = 2 is found at once, o = 1 only after
   * the search without learning thrashes over 2^24 nodes, which LCG cuts after one conflict.
   */
  @Test
  void theFixedFirstCheckEndsWithARunThatMinusNStops() throws IOException, InterruptedException {
    StringBuilder model = new StringBuilder();
    StringBuilder ws = new StringBuilder();
    model.append("var 1..2: o :: output_var;\nvar bool: b;\nvar 0..1: z :: output_var;\n");
    model.append("var 0..1: p;\nvar 0..1: q;\nvar bool: r1;\nvar bool: r2;\nvar bool: zb;\n");
    for (int i = 0; i < 22; i++) {
      model.append("var 0..1: w").append(i).append(";\n");
      ws.append(",w").append(i);
    }
    model.append("constraint int_eq_reif(o,1,b);\nconstraint int_eq_reif(z,1,zb);\n");
    model.append("constraint int_ne_reif(p,q,r1);\nconstraint int_eq_reif(p,q,r2);\n");
    model.append("constraint bool_clause([r1,zb],[b]);\nconstraint bool_clause([r2,zb],[b]);\n");
    model.append("solve :: seq_search([int_search([o],input_order,indomain_max,complete),");
    model.append("int_search([z").append(ws).append(",p,q],input_order,indomain_min,complete)])");
    model.append(" minimize o;\n");
    String[] first =
        run(
            model.toString(),
            "--lcg",
            "on",
            "-debug",
            "-n",
            "2",
            "-t",
            "20000",
            "--free-config",
            "fixed-first-lcg-min=200");
    assertTrue(first[0].contains("o = 1;"), first[0]);
    assertTrue(first[0].contains("% fixed search first: 1 solutions"), first[0]);
    // what the JVM prints after the run, past the delay of the check (at most 3 * 100 ms)
    ByteArrayOutputStream after = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(after, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      Thread.sleep(1000);
    } finally {
      System.setOut(originalOut);
    }
    assertEquals("", after.toString(StandardCharsets.UTF_8));
  }

  /**
   * -i (print float domains as intervals) is a static setting of FloatDomain that the search sets
   * when it starts: what a run printed before its search (the -debug lines of the default float
   * search) still came out as intervals after a run with -i in the same JVM.
   */
  @Test
  void aRunAfterARunWithMinusIPrintsFloatsAsValues() throws IOException {
    String model = "var 0.0..1.0: x :: output_var;\nconstraint float_eq(x,0.5);\nsolve satisfy;\n";
    String before = run(model, "-debug")[0];
    String interval = run(model, "-i")[0];
    assertTrue(interval.contains("x = 0.5..0.5;"), interval);
    String after = run(model, "-debug")[0];
    assertTrue(before.contains("[x = 0.5]"), before);
    assertTrue(after.contains("[x = 0.5]"), after);
    assertFalse(after.contains("0.5..0.5"), after);
  }

  /**
   * A model that fails while it is translated, next to a declared domain narrowed to JaCoP's range
   * that the rows show harmless (s is in no constraint), printed UNKNOWN although a search that
   * completes without a solution on the same narrowing prints UNSATISFIABLE: the pigeonholes below
   * printed UNSATISFIABLE without symmetry breaking and UNKNOWN with it (the default when LCG is
   * off), whose value precedence refutes them while the model is translated. A narrowing that the
   * failure may come from still gives UNKNOWN.
   */
  @Test
  void aFailureWhileTranslatingNextToAHarmlessNarrowingIsUnsatisfiable() throws IOException {
    String narrowed = "var 0..2000000000: s :: output_var;\n";
    StringBuilder holes = new StringBuilder(narrowed);
    holes.append("array [1..4] of var 1..3: p :: output_array([1..4]);\n");
    for (int i = 1; i <= 4; i++) {
      for (int j = i + 1; j <= 4; j++) {
        holes.append("constraint int_ne(p[").append(i).append("], p[").append(j).append("]);\n");
      }
    }
    holes.append("solve satisfy;\n");
    String root =
        narrowed
            + "var 1..1: a;\nvar 1..1: b :: output_var;\nconstraint int_ne(a,b);\nsolve satisfy;\n";
    for (String model : List.of(holes.toString(), root)) {
      for (String symmetry : List.of("off", "on")) {
        String out = run(model, "--lcg", "off", "--symmetry", symmetry)[0];
        assertTrue(out.endsWith("=====UNSATISFIABLE=====\n"), symmetry + "\n" + model + out);
      }
    }
    // s = 600000000 is a solution beyond the narrowed domain
    String cut = narrowed + "constraint int_lin_le([-1],[s],-600000000);\nsolve satisfy;\n";
    String out = run(cut, "--lcg", "off")[0];
    assertTrue(out.contains("=====UNKNOWN====="), out);
  }

  /**
   * -a under free search (a model without annotation, no LCG) deepens the stack of the search by a
   * refuted value per solution, and after each solution FreeSearch.skipUnprojected scanned the
   * whole stack: the 200,000 solutions of one variable took 68 s (50,000: 4.6 s), quadratic, and 1
   * s with --default-search input. The variable outside the output is still not enumerated.
   */
  @Test
  void allSolutionsOfFreeSearchOverOneVariableTakeLinearTime() {
    String[] out =
        assertTimeoutPreemptively(
            Duration.ofSeconds(30),
            () ->
                run(
                    "var 1..200000: x :: output_var;\nvar 1..1000: y;\nsolve satisfy;\n",
                    "-a",
                    "--lcg",
                    "off"));
    assertEquals(200_000, out[0].split("----------", -1).length - 1);
    assertTrue(out[0].endsWith("x = 200000;\n----------\n==========\n"), out[0].substring(0, 100));
  }

  /**
   * A run killed by SIGTERM without -s (MiniZinc and the competition scripts end a solver so at the
   * time limit) printed nothing, although without -a the solutions it found are kept back to be
   * printed at its end: it now prints what the watchdog prints at the time-out, the kept solution
   * and TIME-OUT, once and without statistics.
   */
  @Test
  void aRunKilledWithoutStatisticsPrintsItsKeptSolution() throws Exception {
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
    model.append("solve maximize obj;\n");
    Path fzn = tmp.resolve("killed.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    Path javaBin = Path.of(System.getProperty("java.home"), "bin", "java");
    String out = "";
    // later kills only when the run had no solution yet (a slow machine)
    for (long delay : new long[] {2500, 6000}) {
      ProcessBuilder pb =
          new ProcessBuilder(
              javaBin.toString(),
              "-cp",
              System.getProperty("java.class.path"),
              "org.jacop.fz.Fz2jacop",
              "--lcg",
              "off",
              fzn.toString());
      pb.redirectError(tmp.resolve("killed.err").toFile());
      // a file, not a pipe: destroy() closes the pipe before the hook has written to it
      pb.redirectOutput(tmp.resolve("killed.out").toFile());
      Process p = pb.start();
      boolean ended = p.waitFor(delay, TimeUnit.MILLISECONDS);
      assertFalse(ended, "the run ended before it was killed");
      p.destroy(); // SIGTERM
      assertTrue(p.waitFor(30, TimeUnit.SECONDS));
      out = Files.readString(tmp.resolve("killed.out")).replace("\r\n", "\n");
      if (!out.isEmpty() && !out.startsWith("=====UNKNOWN=====")) {
        break;
      }
    }
    assertTrue(
        out.endsWith("----------\n%% =====TIME-OUT=====\n"),
        () -> {
          try {
            return Files.readString(tmp.resolve("killed.err"));
          } catch (IOException e) {
            return e.toString();
          }
        });
    assertEquals(1, out.split("----------", -1).length - 1, out);
    assertTrue(out.startsWith("x0 = "), out);
    assertTrue(out.contains("\nobj = "), out);
    assertFalse(out.contains("%%%mzn-stat"), out);
    assertFalse(out.contains("=========="), out);
  }

  @Test
  void noOptionalStepAtTheRootStartsOnceTheTimeOutHasPassed() throws IOException, ParseException {
    // the dominance nogoods, the cost network and the linear relaxation after presolve took a
    // second past -t 2000 on 500 variable elements, for a search that stops at once
    Path fzn = tmp.resolve("rootlate.fzn");
    Files.writeString(
        fzn,
        """
        var 0..9: x :: output_var;
        var 0..9: y :: output_var;
        var 0..100: obj :: output_var;
        constraint int_lin_le([3,5],[x,y],27);
        constraint int_lin_eq([4,7,-1],[x,y,obj],0);
        solve maximize obj;
        """,
        StandardCharsets.UTF_8);
    for (boolean late : new boolean[] {false, true}) {
      // the time-out passes only for the checks of the steps at the root
      Options opt =
          new Options(
              new String[] {
                "-t",
                "60000",
                "-s",
                "--search-statistics",
                "--lp",
                "on",
                "--lcg",
                "off",
                fzn.toString()
              }) {
            @Override
            public boolean timeOutPassed() {
              return late
                  && StackWalker.getInstance()
                      .walk(f -> f.skip(1).findFirst())
                      .map(f -> f.getMethodName().equals("rootSteps"))
                      .orElse(false);
            }
          };
      ByteArrayOutputStream bytes = new ByteArrayOutputStream();
      PrintStream originalOut = System.out;
      try (PrintStream capture = new PrintStream(bytes, true, StandardCharsets.UTF_8);
          java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
        System.setOut(capture);
        Parser parser = new Parser(input);
        parser.setOptions(opt);
        parser.model();
      } finally {
        System.setOut(originalOut);
      }
      String out = bytes.toString(StandardCharsets.UTF_8).replace("\r\n", "\n");
      // the search still runs: here it has the time to prove the optimum
      assertTrue(out.contains("obj = 37;\n----------\n"), out);
      assertTrue(out.contains("\n==========\n"), out);
      assertEquals(!late, out.contains("%%%mzn-stat: lpCalls="), out);
    }
  }

  @Test
  void theBinPackingOfTheCostIsFoundInLinearTime() {
    // the hint of bin completion read the constraints of the cost from every constraint on it:
    // 16,000 rows s_i + d_i <= makespan took 4.4 s past -t 1000 under -f
    Store store = new Store();
    IntVar cost = new IntVar(store, "cost", 0, 10);
    for (int i = 0; i < 40_000; i++) {
      store.impose(new org.jacop.constraints.XlteqY(new IntVar(store, 0, 10), cost));
    }
    assertTimeoutPreemptively(Duration.ofSeconds(5), () -> assertNull(Solve.binPackingNear(cost)));
    IntVar[] items = {new IntVar(store, 0, 2), new IntVar(store, 0, 2)};
    IntVar[] loads = {new IntVar(store, 0, 9), new IntVar(store, 0, 9), new IntVar(store, 0, 9)};
    org.jacop.constraints.binpacking.Binpacking packing =
        new org.jacop.constraints.binpacking.Binpacking(items, loads, new int[] {3, 4});
    store.impose(packing);
    store.impose(new org.jacop.constraints.XlteqY(items[0], cost));
    assertSame(packing, Solve.binPackingNear(cost));
  }

  /**
   * The copy of the tables into the store derived by presolve keeps the built-ins of on_restart:
   * without them status() was a free variable of the presolved store and took 2, although it is
   * START (1) in the only run, and restart neighbourhoods were not imposed.
   */
  @Test
  void presolveKeepsTheOnRestartBuiltIns() throws IOException {
    String model =
        """
        var 0..9: pa;
        var 0..9: pb :: output_var;
        var 0..9: pc :: output_var;
        var 1..5: st :: output_var;
        constraint int_lin_eq([1,1],[pa,pb],5);
        constraint int_lin_le([1,1],[pc,pb],5);
        constraint jacop_on_restart_status(st);
        constraint int_ne(st,1);
        solve satisfy;
        """;
    for (String mode : new String[] {"off", "on", "check"}) {
      String out = run(model, "--presolve", mode)[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), mode + "\n" + out);
    }
  }

  /**
   * A seq_search below a priority_search applies the LDS of its own sub-search, so the search is
   * not complete: lds(0) finds only y = 1 here, which was printed with ==========, although the
   * optimum is y = 3.
   */
  @Test
  void aPrioritySearchOverAnLdsSearchProvesNoOptimum() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_le(x, y);
        solve :: priority_search([x],[seq_search([int_search([x,y],input_order,indomain_min,\
        lds(0))])],input_order,complete) maximize y;
        """;
    String out = run(model, "--lcg", "off")[0];
    assertTrue(out.contains("y = 1;"), out);
    assertFalse(out.contains("=========="), out);
  }

  /**
   * The restart calculator limits every search of a chain, the annotation's and the completion of
   * y, and its one child listener kept that of the completion only: the credit search of the
   * annotation lost the consistency listener that counts its depth and failed with an index of -2
   * in its credit arrays.
   */
  @Test
  void aCreditSearchUnderRestartsKeepsItsListener() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_le(x, y);
        solve :: int_search([x],input_order,indomain_min,credit(2,bbs(1))) \
        :: restart_constant(2) maximize y;
        """;
    String[] out = run(model, "--lcg", "off", "-t", "2000");
    assertFalse(
        out[0].contains("out of bound") || out[1].contains("out of bound"), out[0] + out[1]);
    assertTrue(out[0].contains("y = 3;"), out[0]);
  }

  /**
   * A priority_search whose only sub-search is empty searches nothing; next to a restart annotation
   * it was kept and PrioritySearch failed with an IndexOutOfBoundsException.
   */
  @Test
  void anEmptyPrioritySearchNextToARestartAnnotationSearchesTheRest() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var bool: b :: output_var;
        solve :: priority_search([x],[bool_search([],input_order,indomain_min,complete)],\
        largest,complete) :: restart_luby(27) satisfy;
        """;
    String[] out = run(model, "--lcg", "off", "-t", "3000");
    assertTrue(out[0].contains("x = 1;\nb = false;\n----------"), out[0] + out[1]);
  }

  /**
   * A power with a negative exponent is defined except at 0 ((-2)^-1 = 0, 1^-n = 1, (-1)^-n = +-1):
   * the load functions took every negative exponent as undefined, so the bin packing cost bound
   * left out the loads 0 here and the optimum -2 of loads 2 and 0 was cut to 2.
   */
  @Test
  void aLoadCostWithANegativeExponentKeepsTheLoadsWhereItIsDefined() throws IOException {
    String model =
        """
        var 1..2: b0 :: output_var;
        var 1..2: b1 :: output_var;
        var 0..2: l0;
        var 0..2: l1;
        var -1..1: e0;
        var -1..1: e1;
        var -2..1: t0;
        var -2..1: t1;
        var -4..2: obj :: output_var;
        constraint jacop_bin_packing([b0,b1],[l0,l1],[1,1],1);
        constraint int_lin_eq([1,-1],[l0,e0],1) :: defines_var(e0);
        constraint int_lin_eq([1,-1],[l1,e1],1) :: defines_var(e1);
        constraint int_pow(-2,e0,t0) :: defines_var(t0);
        constraint int_pow(-2,e1,t1) :: defines_var(t1);
        constraint int_lin_eq([1,1,-1],[t0,t1,obj],0) :: defines_var(obj);
        solve minimize obj;
        """;
    for (String[] options : new String[][] {{"--lcg", "on"}, {"--lcg", "off"}, {"-f"}}) {
      String out = run(model, options)[0];
      assertTrue(
          out.contains("obj = -2;\n----------\n=========="),
          String.join(" ", options) + ": " + out);
    }
  }

  /**
   * The intension table detector drops the element and the reification below, whose variables are
   * internal and leave every pair v0, v1 a solution, and frees x8, x9 and b. The difference cycles
   * detector still read them and posted its redundant constraint over the freed variables, where it
   * was the only constraint: presolve, which treats it as redundant, eliminated x9 and b with it,
   * and --presolve check rejected the solution it wrote back.
   */
  @Test
  void differenceCyclesReadNoConstraintAnIntensionTableDropped() throws IOException {
    String model =
        """
        var {1,3}: v0 :: output_var;
        var {-3,-2,-1}: v1 :: output_var;
        var -3..3: x8 :: var_is_introduced :: is_defined_var;
        var 1..3: x9 :: var_is_introduced :: is_defined_var;
        var bool: b :: var_is_introduced;
        constraint array_var_int_element(x9,[v0,v0,v1],x8) :: defines_var(x8);
        constraint int_le_reif(x8,v0,b);
        solve satisfy;
        """;
    for (String lcg : new String[] {"off", "on"}) {
      String out = run(model, "--presolve", "check", "--lcg", lcg)[0];
      assertTrue(out.contains("v0 = 1;\nv1 = -3;\n----------"), lcg + "\n" + out);
    }
  }

  /**
   * The successors of the symmetric tour below reach their costs through t = s + 1, and int_le(t1,
   * t3) constrains them through t. The TSP edge elimination checked that each s occurs only in the
   * circuit and in one more constraint (here the equation), but not that t occurs only there and in
   * its element, so it took the tour as pure and removed the arcs of the optimum 3 under the side
   * constraint: the solver proved 5 optimal.
   */
  @Test
  void tspEdgeEliminationSeesASideConstraintOnAnAliasOfASuccessor() throws IOException {
    String model =
        """
        var {1,2,3,4,5}: s0;
        var {0,2,3,4}: s1;
        var {0,1,3,4,5}: s2;
        var {0,1,2,4,5}: s3;
        var {0,1,2,3,5}: s4;
        var {0,2,3,4}: s5;
        array [1..6] of var int: succ:: output_array([0..5]) = [s0,s1,s2,s3,s4,s5];
        var 0..3: d0;
        var 1..6: t0:: is_defined_var;
        var 0..3: d1;
        var 1..6: t1:: is_defined_var;
        var 0..3: d2;
        var 1..6: t2:: is_defined_var;
        var 0..3: d3;
        var 1..6: t3:: is_defined_var;
        var 0..3: d4;
        var 1..6: t4:: is_defined_var;
        var 0..3: d5;
        var 1..6: t5:: is_defined_var;
        var -5..23: len:: output_var;
        constraint int_lin_eq([1,-1],[t0,s0],1):: defines_var(t0);
        constraint array_int_element(t0,[0,0,3,0,2,1],d0);
        constraint int_lin_eq([1,-1],[t1,s1],1):: defines_var(t1);
        constraint array_int_element(t1,[0,0,1,0,0,3],d1);
        constraint int_lin_eq([1,-1],[t2,s2],1):: defines_var(t2);
        constraint array_int_element(t2,[3,1,0,2,0,0],d2);
        constraint int_lin_eq([1,-1],[t3,s3],1):: defines_var(t3);
        constraint array_int_element(t3,[0,0,2,0,3,3],d3);
        constraint int_lin_eq([1,-1],[t4,s4],1):: defines_var(t4);
        constraint array_int_element(t4,[2,0,0,3,0,3],d4);
        constraint int_lin_eq([1,-1],[t5,s5],1):: defines_var(t5);
        constraint array_int_element(t5,[1,3,0,3,3,0],d5);
        constraint jacop_circuit_offset(succ,0);
        constraint int_lin_eq([1,1,1,1,1,1,-1],[d0,d1,d2,d3,d4,d5,len],0);
        constraint int_le(t1,t3);
        solve minimize len;
        """;
    for (String kOpt : new String[] {"false", "true"}) {
      System.setProperty("org.jacop.fz.tspKOpt", kOpt);
      try {
        String out = run(model, "--lcg", "off")[0];
        assertTrue(out.contains("=========="), kOpt + "\n" + out);
        assertTrue(out.startsWith("len = 3;", out.lastIndexOf("len = ")), kOpt + "\n" + out);
      } finally {
        System.clearProperty("org.jacop.fz.tspKOpt");
      }
    }
  }

  /**
   * A float variable within the precision is a singleton, but propagation still narrows it. The
   * negated row that rb = false rewrote the reification to was imposed on such variables and not
   * attached to them, so it never ran again: the search accepted a box on which the row held
   * everywhere with rb = false, and --presolve check found that the parent rejects it.
   */
  @Test
  void aReificationRewrittenOnFloatsWithinPrecisionKeepsChecking() throws IOException {
    String model =
        """
        var float: y0 :: output_var;
        var -10.0..14.0: y1 :: output_var;
        var 1.0..4.5: y2 :: output_var;
        var float: o :: output_var;
        var bool: rb :: output_var;
        constraint float_lin_le([-3.0,-1.0,-2.0], [y0,y1,y2], -3.5);
        constraint float_lin_eq([2.0,-2.0,1.0], [y0,y1,y2], -15.0);
        constraint float_lin_eq([1.0,0.0,-1.0,0.0], [o,y0,y1,y2], 0.0);
        constraint float_lin_le_reif([-3.0,-1.0,-2.0], [y0,y1,y2], -3.5, rb);
        solve :: seq_search([float_search([o,y0,y1,y2], 1e-06, anti_first_fail, indomain_split, \
        complete)]) maximize o;
        """;
    String[] out = run(model, "--presolve", "check", "-t", "10000");
    assertTrue(out[0].contains("rb = true;\n----------\n=========="), out[0] + out[1]);
    assertFalse(out[1].contains("violates"), out[1]);
  }

  /**
   * float_lin_eq with its own reification forces rb = true. With rb = false tried first, the
   * negated row removed only exact points, and the search accepted a box within the precision of
   * the equality with rb = false (and --presolve check rejected it in the parent). The narrow
   * domain of y0 keeps the subtree of rb = false, which has no solution, small.
   */
  @Test
  void aFloatEqualityWithItsReificationIsTrue() throws IOException {
    String model =
        """
        var -5.0..-4.9999999999: y0 :: output_var;
        var float: y1 :: output_var;
        var -0.5..16.5: y2 :: output_var;
        var bool: rb :: output_var;
        constraint float_lin_eq([0.5,-1.0,0.0], [y0,y1,y2], 2.2);
        constraint float_lin_eq_reif([0.5,-1.0,0.0], [y0,y1,y2], 2.2, rb);
        solve satisfy;
        """;
    String[] out = run(model, "-t", "10000");
    assertTrue(out[0].contains("rb = true;"), out[0] + out[1]);
    out = run(model, "--presolve", "check", "-t", "10000");
    assertTrue(out[0].contains("rb = true;"), out[0] + out[1]);
  }

  /**
   * A float row with its own reification: under rb = false the row and its strict negation lie on
   * one line, and propagation moved the bounds by a few ulps per pass for about 10^15 passes, so
   * the search never got past the third node and printed UNKNOWN at the time-out.
   */
  @Test
  void aFloatRowWithItsReificationIsSolvedQuickly() throws IOException {
    String model =
        """
        var -2.5..1.75: y0 :: output_var;
        var float: y1 :: output_var;
        var bool: rb :: output_var;
        constraint float_lin_le([-1.0,-0.5], [y0,y1], -6.5);
        constraint float_lin_le_reif([-1.0,-0.5], [y0,y1], -6.5, rb);
        solve satisfy;
        """;
    String[] out = run(model, "-t", "20000");
    assertTrue(out[0].contains("----------"), out[0] + out[1]);
  }

  /**
   * A comment after the solve item that mentions solve: the portfolio took the satisfaction model
   * for an optimisation, so that -a -p 2 printed its first solution only, without the line that
   * ends the search.
   */
  @Test
  void aCommentAfterTheSolveItemKeepsAllSolutionsOfAPortfolio() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..3: y :: output_var;
        constraint int_lt(x, y);
        solve satisfy;
        % the solve item above
        """;
    String[] out = run(model, "-a", "-p", "2");
    assertEquals(3, out[0].split("----------", -1).length - 1, out[0]);
    assertTrue(out[0].endsWith("==========\n"), out[0]);
  }

  /**
   * A variable declared without bounds and equal to a bounded one (var int: y = x): the reasoning
   * on domains narrowed to JaCoP's range did not read the equality of the declaration, took y for
   * cut off, and -a ended without "==========" and the minimisation of y without it too.
   */
  @Test
  void aVariableWithoutBoundsEqualToABoundedOneEndsTheSearch() throws IOException {
    String model =
        """
        var -5..5: x;
        var int: y :: output_var = x;
        var 1..1: z :: output_var;
        solve satisfy;
        """;
    String[] out = run(model, "-a", "--lcg", "off");
    assertEquals(11, out[0].split("----------", -1).length - 1, out[0]);
    assertTrue(out[0].endsWith("==========\n"), out[0]);
    out = run(model.replace("solve satisfy", "solve minimize y"));
    assertTrue(out[0].contains("y = -5;"), out[0]);
    assertTrue(out[0].endsWith("==========\n"), out[0]);
  }

  /**
   * --format of 10 or more asked String.format for a negative number of digits after the point, and
   * --format 0 for infinitely many: both runs ended with an error instead of the solution.
   */
  @Test
  void aFloatFormatOfTenOrZeroPrintsTheSolution() throws IOException {
    String model =
        """
        var 0.0..100.0: y :: output_var;
        constraint float_lin_eq([4.0],[y],50.0);
        solve satisfy;
        """;
    String[] out = run(model, "--format", "10");
    assertTrue(out[0].contains("y = 13;"), out[0] + out[1]);
    out = run(model, "--format", "0");
    assertTrue(out[0].contains("y = 12.5;"), out[0] + out[1]);
  }

  /**
   * An array of bool variables whose value names bool parameters (a scalar or an element of a
   * parameter array): the parameters were read as the integers 0 and 1, and output_array printed
   * them as numbers, which is no bool in the solution.
   */
  @Test
  void boolParametersInAnOutputArrayArePrintedAsBools() throws IOException {
    String model =
        """
        bool: p = true;
        array [1..2] of bool: q = [false, true];
        var bool: x :: output_var;
        array [1..4] of var bool: b :: output_array([0..1,1..2]) = [p, q[1], x, q[2]];
        constraint bool_eq(x, false);
        solve satisfy;
        """;
    String[] out = run(model);
    assertTrue(
        out[0].contains("b = array2d(0..1, 1..2, [true, false, false, true]);"), out[0] + out[1]);
  }

  /**
   * A float variable declared equal to a float parameter or to an element of a float parameter
   * array: the declaration was taken for a constant, whose value was then read only from a float
   * literal, so the run ended with "Not supported scalar in parameter".
   */
  @Test
  void aFloatVariableDeclaredEqualToAFloatParameterIsPrinted() throws IOException {
    String model =
        """
        float: p = 2.5;
        array [1..2] of float: q = [0.5, -1.25];
        var float: y :: output_var = p;
        var -3.0..3.0: z :: output_var = q[2];
        solve satisfy;
        """;
    String[] out = run(model);
    assertTrue(out[0].contains("y = 2.5;"), out[0] + out[1]);
    assertTrue(out[0].contains("z = -1.25;"), out[0] + out[1]);
  }

  /**
   * nvalue_reif (jacop_nvalue with int_eq_reif) on domains that span nearly all of JaCoP's range:
   * the LCG explanation of Values stepped over the holes of a removed range one value at a time, so
   * each explanation took a second and the 18 solutions about 15 s.
   */
  @Test
  void nvalueExplanationsSkipTheHolesOfWideDomains() throws IOException {
    String model =
        """
        var {-536870909,0,536870909}: x1 :: output_var;
        var {-536870909,0,536870909}: x2 :: output_var;
        var 1..2: n :: output_var;
        var bool: b :: output_var;
        var 0..2: t;
        constraint jacop_nvalue(t, [x1,x2]);
        constraint int_eq_reif(n, t, b);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "--lcg", "on", "-t", "5000");
    assertTrue(out[0].strip().endsWith("=========="), out[0] + out[1]);
    assertEquals(18, out[0].split("----------", -1).length - 1, out[0]);
  }

  /**
   * count_var_reif on variables whose domains span nearly all of JaCoP's range: the LCG reasons of
   * the bounds that moved over the holes of a domain stepped through them one value at a time
   * (AtomicTrail.skippedBound and addSkippedHoles), so the 96 solutions took about 20 s.
   */
  @Test
  void skippedBoundsJumpOverTheHolesOfWideDomains() throws IOException {
    String model =
        """
        var {-65,536870908}: x1 :: output_var;
        var {-65,-39,65,90}: x2 :: output_var;
        var {-176,-65,536870908}: y :: output_var;
        var {-65,536870908}: x3 :: output_var;
        var {3,5}: n :: output_var;
        var bool: b :: output_var;
        constraint jacop_count_var_reif([x1,536870908,x2,x3], y, n, b);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "--lcg", "on", "-t", "5000");
    assertTrue(out[0].strip().endsWith("=========="), out[0] + out[1]);
    assertEquals(96, out[0].split("----------", -1).length - 1, out[0]);
  }

  /**
   * Elements whose index variable spans JaCoP's range: TableVariableElimination counted and read
   * the rows of each element over every value of the index's domain instead of the positions of the
   * array, about a second per element.
   */
  @Test
  void elementRowsReadThePositionsOfTheArrayNotTheIndexDomain() throws IOException {
    StringBuilder model = new StringBuilder("var 0..9: v :: output_var;\n");
    for (int k = 0; k < 6; k++) {
      model.append("var int: i").append(k).append(" :: output_var;\n");
    }
    for (int k = 0; k < 6; k++) {
      model.append("constraint array_int_element(i").append(k).append(", [");
      model.append(k).append(",7,").append(9 - k).append("], v);\n");
    }
    model.append("solve satisfy;\n");
    long start = System.nanoTime();
    String[] out = run(model.toString());
    long millis = (System.nanoTime() - start) / 1_000_000;
    assertTrue(out[0].contains("v = 7;"), out[0] + out[1]);
    assertTrue(millis < 3000, millis + " ms");
  }

  /**
   * A fixed input_order search over var int variables under LCG with a time limit: the taste of the
   * search without learning listed every root value of each annotated variable, 2^30 ints for a var
   * int, and ran out of memory, so a satisfiable model ended UNKNOWN.
   */
  @Test
  void fixedTreeOrderKeepsTheDomainsNotTheirValues() throws IOException {
    String model =
        """
        var -536870909..536870909: y :: output_var;
        var int: a :: output_var;
        var int: b :: output_var;
        var int: c :: output_var;
        var bool: p :: output_var;
        constraint int_lin_eq([1,-1,-1,-1],[y,a,b,c],0);
        solve :: int_search([p,y,a,b,c], input_order, indomain_min, complete) satisfy;
        """;
    String[] out = run(model, "--lcg", "on", "-t", "3000");
    assertTrue(out[0].contains("----------"), out[0] + out[1]);
  }

  /**
   * LCG default search on wide domains whose every conflict learns a unit: the symmetry cut x4 <=
   * x5 and the sum exclude x5 = min only together, so each conflict learned x5 > min and backjumped
   * to the root, where the restart check was skipped. No restart came, the default branching never
   * handed over to the others at a restart, and 2^28 such conflicts stood before the solution.
   */
  @Test
  void unitConflictsAtTheRootStillRestart() throws IOException {
    String model =
        """
        var {-6,-5,100000000}: x1 :: output_var;
        var bool: b2 :: output_var;
        var -536870909..536870909: y3 :: output_var;
        var -536870909..536870909: x4 :: output_var;
        var -536870909..536870909: x5 :: output_var;
        constraint int_eq_reif(x1,536870909,b2);
        constraint int_lin_eq([1,-1,-1],[y3,x4,x5],0);
        solve satisfy;
        """;
    String[] out = run(model, "--lcg", "on", "--symmetry", "on", "-t", "5000");
    assertTrue(out[0].contains("----------"), out[0] + out[1]);
  }

  /**
   * Elements whose index is a var int: IndexDisjunctionDetector listed the 2^30 values of the index
   * in an array before it found that one of them lies outside the arrays, and ran out of memory.
   */
  @Test
  void indexDisjunctionLeavesAWideIndexBeforeListingItsValues() throws IOException {
    String model =
        """
        var 0..5: a1; var 0..5: a2; var 0..5: a3;
        var 0..5: b1; var 0..5: b2; var 0..5: b3;
        var int: k;
        var 0..5: r1;
        var 0..5: r2;
        var 0..9: z :: output_var;
        constraint array_var_int_element(k, [a1,a2,a3], r1);
        constraint array_var_int_element(k, [b1,b2,b3], r2);
        constraint int_lin_le([1,-1],[r1,r2],-1);
        constraint int_le(z, 3);
        solve satisfy;
        """;
    String[] out = run(model, "-t", "10000");
    assertTrue(out[0].contains("z = 0;"), out[0] + out[1]);
  }

  /**
   * A chain of set unions of singletons over a sparse upper bound of two values at the ends of
   * JaCoP's range: the channel of SetUnionDetector had one variable per value between them, 2^30,
   * and ran out of memory.
   */
  @Test
  void setUnionLeavesASparseWideUpperBound() throws IOException {
    StringBuilder model = new StringBuilder();
    StringBuilder constraints = new StringBuilder();
    String lub = "{-536870909,536870909}";
    int n = 10;
    for (int i = 0; i < n; i++) {
      model.append("var ").append(lub).append(": e").append(i).append(";\n");
      model.append("var set of ").append(lub).append(": s").append(i);
      model.append(" :: var_is_introduced;\n");
      constraints.append("constraint set_card(s").append(i).append(",1);\n");
      constraints.append("constraint set_in(e").append(i).append(",s").append(i).append(");\n");
    }
    String previous = "s0";
    for (int i = 1; i < n; i++) {
      String u = i == n - 1 ? "u" : "t" + i;
      model.append("var set of ").append(lub).append(": ").append(u);
      model.append(i == n - 1 ? " :: output_var;\n" : " :: var_is_introduced;\n");
      constraints.append("constraint set_union(").append(previous).append(",s").append(i);
      constraints.append(",").append(u).append(");\n");
      previous = u;
    }
    constraints.append("constraint set_card(u,2);\nsolve satisfy;\n");
    String[] out = run(model.toString() + constraints, "-t", "10000");
    assertTrue(out[0].contains("u = {-536870909, 536870909};"), out[0] + out[1]);
  }

  /**
   * jacop_alldistinct over a variable of JaCoP's whole range: Alldistinct listed the union of the
   * domains, 2^30 values, and ran out of memory; Alldiff takes its place over such wide domains.
   */
  @Test
  void alldistinctOverWideDomainsIsPostedAsAlldiff() throws IOException {
    String model =
        """
        var 1..2: a :: output_var;
        var 1..2: b :: output_var;
        var -536870909..536870909: c :: output_var;
        var 1..2: d :: output_var;
        constraint jacop_alldistinct([a,b,c,d]);
        solve satisfy;
        """;
    String[] out = run(model, "-t", "10000");
    assertTrue(out[0].contains("=====UNSATISFIABLE====="), out[0] + out[1]);
  }

  /**
   * A count of three variables of at least 5 (or of -1) fails whatever the domains: the model is
   * unsatisfiable even though the domains declared without bounds were narrowed to JaCoP's range,
   * which made a failure while the model was built print UNKNOWN.
   */
  @Test
  void countAboveTheArrayLengthIsUnsatisfiableOverUnboundedDomains() throws IOException {
    String[] counts = {
      "jacop_atleast([a,b,c],2,5)",
      "jacop_atmost([a,b,c],2,-1)",
      "jacop_count([a,b,c],2,4)",
      "jacop_count_var([a,b,c],b,-1)",
      "jacop_among([a,b,c],{1,2},5)"
    };
    for (String count : counts) {
      String model =
          "var int: a :: output_var;\nvar int: b;\nvar int: c;\nconstraint "
              + count
              + ";\nsolve satisfy;\n";
      String[] out = run(model, "-t", "10000");
      assertTrue(out[0].contains("=====UNSATISFIABLE====="), count + "\n" + out[0] + out[1]);
    }
  }

  /**
   * The narrowing of z1 to JaCoP's range fixes x0 to 0, so presolve makes the objective z0 = x0 +
   * x1 and x1 one variable. The check that the narrowing cut no better solution was asked about x1,
   * the last of the two, instead of the objective, and claimed the optimum 5 while x0 = 2 gives 7.
   */
  @Test
  void presolveMergingTheObjectiveKeepsTheClampCheckOnTheObjective() throws IOException {
    String model =
        """
        var {-1,0,2}: x0 :: output_var;
        var 4..5: x1 :: output_var;
        var 3..7: z0 :: output_var :: is_defined_var;
        var -945474048..2122683392: z1 :: var_is_introduced :: is_defined_var;
        constraint int_plus(x0,x1,z0) :: defines_var(z0);
        constraint int_lin_eq([1048576,1000000000,16777216,-1],[x1,x0,z0,z1],0) :: defines_var(z1);
        constraint int_ne(z0,6);
        solve maximize z0;
        """;
    String[] out = run(model, "--presolve", "on", "-t", "10000");
    assertTrue(out[0].contains("z0 = 5;"), out[0] + out[1]);
    assertFalse(out[0].contains("=========="), out[0] + out[1]);
  }

  /**
   * The narrowing of w = z0 + 10^9 x0 to JaCoP's range fixes x0 to 0, so presolve makes w and the
   * objective z0 one variable, and w, narrowed on the worse side of the objective, counted as the
   * objective itself: the optimum 5 was claimed while x0 = 1 gives 2.
   */
  @Test
  void presolveMergingANarrowedVariableWithTheObjectiveClaimsNoOptimum() throws IOException {
    String model =
        """
        var 0..1: x0 :: output_var;
        var 0..5: x1 :: output_var;
        var 0..5: x2 :: output_var;
        var 0..25: p :: output_var;
        var 0..10: z0 :: output_var;
        var 0..2000000000: w :: output_var;
        constraint int_lin_eq([1,1000000000,-1],[z0,x0,w],0);
        constraint int_lin_le([-1,-5],[z0,x0],-5);
        constraint int_lin_eq([1,1,-1],[x1,x2,z0],0);
        constraint int_times(x1,x2,p);
        constraint int_ne(p,6);
        constraint int_ne(p,0);
        solve minimize z0;
        """;
    String[] out = run(model, "--presolve", "on", "-t", "10000");
    assertTrue(out[0].contains("z0 = 5;"), out[0] + out[1]);
    assertFalse(out[0].contains("=========="), out[0] + out[1]);
  }

  /**
   * z = x1 * x0 is declared beyond JaCoP's range and posted saturated, so the narrowing cuts no
   * solution; the clausal compilation of the satisfaction model encoded the product over the
   * narrowed domain of z, where no pair of factors fits, and JaSAT proved it unsatisfiable.
   */
  @Test
  void saturatedProductIsNotCompiledIntoClausesOverItsNarrowedDomain() throws IOException {
    String model =
        """
        var {-536870909,-536870906}: x0 :: output_var;
        var {-2,3}: x1 :: output_var;
        var -1610612727..1073741818: z :: var_is_introduced :: is_defined_var;
        constraint int_times(x1,x0,z) :: defines_var(z);
        solve satisfy;
        """;
    String[] out = run(model, "--lcg", "on", "-t", "10000");
    assertFalse(out[0].contains("UNSATISFIABLE"), out[0] + out[1]);
    assertTrue(out[0].contains("----------"), out[0] + out[1]);
  }

  /**
   * A set variable declared over elements beyond JaCoP's range (or as var set of int) is created
   * over the elements within it; the rows of the model, which show the narrowing of integer
   * variables harmless, say nothing about sets, so a failure caused by a cut element was printed as
   * UNSATISFIABLE and an enumeration that lost solutions as complete.
   */
  @Test
  void narrowedSetVariableProvesNoUnsatisfiabilityNorCompleteness() throws IOException {
    String[] interval = {
      """
      var set of -1200000000..1200000000: s :: output_var;
      constraint set_card(s, 2);
      constraint set_in(1200000000, s);
      solve satisfy;
      """,
      """
      var set of int: s :: output_var;
      constraint set_in(1200000000, s);
      solve satisfy;
      """,
      """
      array [1..2] of var set of int: a :: output_array([1..2]);
      constraint set_in(1200000000, a[2]);
      solve satisfy;
      """
    };
    for (String model : interval) {
      String[] out = run(model, "-t", "10000");
      assertFalse(out[0].contains("UNSATISFIABLE"), model + out[0] + out[1]);
    }
    String all =
        """
        var set of -1200000000..1200000000: s :: output_var;
        constraint set_in(5, s);
        constraint set_subset(s, {-1200000000, 5, 1200000000});
        solve satisfy;
        """;
    String[] out = run(all, "-a", "-t", "10000");
    assertTrue(out[0].contains("----------"), out[0] + out[1]);
    assertFalse(out[0].contains("=========="), out[0] + out[1]);
  }

  /**
   * The constant set -1100000000..1100000000 has more elements than an int holds: its size wrapped
   * to a negative cardinality, and s, a subset of it with two elements, was found unsatisfiable.
   */
  @Test
  void constantSetWithMoreElementsThanAnIntHoldsKeepsItsSubsets() throws IOException {
    String model =
        """
        var set of 1..3: s :: output_var;
        constraint set_subset(s, -1100000000..1100000000);
        constraint set_card(s, 2);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "-t", "10000");
    assertFalse(out[0].contains("UNSATISFIABLE"), out[0] + out[1]);
    assertEquals(3, out[0].split("----------", -1).length - 1, out[0] + out[1]);
  }

  /**
   * set_le read every element of both sets: the constant set -1100000000..1100000000 asked for
   * arrays of more than 2^31 elements and the run ran out of memory. A wide order now only compares
   * the smallest first set with the largest second one, which still rejects t = {}.
   */
  @Test
  void setLeOverAWideConstantSetDoesNotReadEveryElement() throws IOException {
    String model =
        """
        var set of 1..3: t :: output_var;
        constraint set_le(-1100000000..1100000000, t);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "-t", "10000");
    assertTrue(out[0].contains("=========="), out[0] + out[1]);
    assertEquals(7, out[0].split("----------", -1).length - 1, out[0] + out[1]);
  }

  /**
   * set_lt required the second set to have between 1 and MAX_INT elements, so a constant set of
   * more than 536870909 elements made the model unsatisfiable; s = {} is before it.
   */
  @Test
  void setLtBeforeAConstantSetOfMoreThanMaxIntElements() throws IOException {
    String model =
        """
        var set of 1..3: s :: output_var;
        constraint set_lt(s, -500000000..500000000);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "-t", "10000");
    assertTrue(out[0].contains("s = {};"), out[0] + out[1]);
    assertEquals(1, out[0].split("----------", -1).length - 1, out[0] + out[1]);
  }

  /**
   * The lexicographically smallest value of a set was cut at JaCoP's smallest integer, so the
   * constant {-600000000, 5} looked like {5}, and set_le_reif claimed {0} before it.
   */
  @Test
  void setLeReifComparesElementsBelowJacopsRange() throws IOException {
    String model =
        """
        var bool: r :: output_var;
        var set of 0..1: s :: output_var;
        constraint set_le_reif(s, {-600000000, 5}, r);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "-t", "10000");
    assertEquals(4, out[0].split("----------", -1).length - 1, out[0] + out[1]);
    assertEquals(1, out[0].split("r = true;", -1).length - 1, out[0] + out[1]);
    assertTrue(out[0].contains("r = true;\ns = {};"), out[0] + out[1]);
  }

  /**
   * set_symdiff went through two auxiliary sets over JaCoP's range, which could not hold the
   * element -600000000 of a constant: {-600000000, 1} symdiff s = {-600000000, 2} was unsatisfiable
   * although s = {1, 2} solves it.
   */
  @Test
  void setSymdiffKeepsElementsOfConstantsBeyondJacopsRange() throws IOException {
    String model =
        """
        var set of 1..3: s :: output_var;
        constraint set_symdiff({-600000000, 1}, s, {-600000000, 2});
        solve satisfy;
        """;
    String[] out = run(model, "-a", "-t", "10000");
    assertTrue(out[0].contains("s = 1..2;"), out[0] + out[1]);
    assertEquals(1, out[0].split("----------", -1).length - 1, out[0] + out[1]);
  }

  /**
   * all_disjoint gave every element of the upper bounds a dual variable, so the constant set
   * -1100000000..3 ran out of memory; wide sets are now kept apart pairwise.
   */
  @Test
  void allDisjointWithAWideConstantSetKeepsTheSetsApartPairwise() throws IOException {
    String model =
        """
        var set of {2, 5}: s :: output_var;
        constraint jacop_all_disjoint([-1100000000..3, s]);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "-t", "10000");
    assertTrue(out[0].contains("s = {};") && out[0].contains("s = 5..5;"), out[0] + out[1]);
    assertEquals(2, out[0].split("----------", -1).length - 1, out[0] + out[1]);
  }

  /**
   * Under LCG, the explanation of the reified set_superset read every element of the constant
   * -1100000000..-268435455 at each conflict, and listing the eight solutions took half a minute.
   */
  @Test
  void lcgExplainsAReifiedRelationOnAWideConstantSetQuickly() throws IOException {
    String model =
        """
        var set of {-536870909, 268435455, 536870908}: s0 :: output_var;
        var set of {536870908}: s1 :: output_var;
        constraint set_superset_reif(-1100000000..-268435455, s1, false);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "--lcg", "on", "-t", "5000");
    assertTrue(out[0].contains("=========="), out[0] + out[1]);
    assertEquals(8, out[0].split("----------", -1).length - 1, out[0] + out[1]);
  }

  /**
   * jacop_sum_set gave every element of the upper bound of the set a weight, so the constant set
   * -1100000000..5 ran out of memory; the sum is now taken over the weighted elements only.
   */
  @Test
  void sumSetOverAWideConstantSetSumsTheWeightedElements() throws IOException {
    String model =
        """
        var 0..10: t :: output_var;
        constraint jacop_sum_set([2, 5, 7], [3, 4, 1], -1100000000..5, t);
        solve satisfy;
        """;
    String[] out = run(model, "-a", "-t", "10000");
    assertTrue(out[0].contains("t = 7;\n----------\n=========="), out[0] + out[1]);
  }

  /**
   * Common subexpression elimination keyed each element constraint by the tokens of its whole
   * array, so n elements over one table of m entries made n * m tokens and kept them in the keys of
   * a round: with n = m = 8000 and -p 2 the two threads filled a 2 GB heap and the run ended 14 s
   * after its time-out. Each distinct array is now one token.
   */
  @Test
  void commonSubexpressionsKeyAnElementTableOnce() throws IOException, ParseException {
    int n = 2000;
    StringBuilder model = new StringBuilder("array [1.." + n + "] of int: c = [");
    for (int i = 0; i < n; i++) {
      model.append(i == 0 ? "" : ",").append((i * 7919) % 2001 - 1000);
    }
    model.append("];\n");
    for (int i = 0; i < n; i++) {
      model.append("var 1..").append(n).append(": y").append(i).append(";\n");
      model.append("var -1000..1000: z").append(i).append(";\n");
    }
    for (int i = 0; i < n; i++) {
      model.append("constraint array_int_element(y").append(i).append(", c, z").append(i);
      model.append(");\n");
    }
    model.append("solve satisfy;\n");
    Path fzn = tmp.resolve("cseelements.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    com.sun.management.ThreadMXBean bean =
        (com.sun.management.ThreadMXBean) java.lang.management.ManagementFactory.getThreadMXBean();
    // a first run loads and compiles the classes, then a run without and one with the elimination
    long[] allocated = new long[3];
    String old = System.getProperty("org.jacop.fz.cse");
    try {
      for (int cse = 0; cse < 3; cse++) {
        System.setProperty("org.jacop.fz.cse", cse == 1 ? "false" : "true");
        long before = bean.getCurrentThreadAllocatedBytes();
        String out = runInThisJvm(new Options(new String[] {"-t", "60000", fzn.toString()}), fzn);
        allocated[cse] = bean.getCurrentThreadAllocatedBytes() - before;
        assertTrue(out.contains("----------"), out);
      }
    } finally {
      if (old == null) {
        System.clearProperty("org.jacop.fz.cse");
      } else {
        System.setProperty("org.jacop.fz.cse", old);
      }
    }
    // the tokens of every array were 2000 * 2000 boxed values and references, about 70 MB
    long extra = allocated[2] - allocated[1];
    assertTrue(extra < 20_000_000L, extra + " bytes more with common subexpressions");
  }

  /**
   * The memory kept back to print the answer after an out of memory error was a fixed 8 MB, taken
   * at the start of every run: under -Xmx10m a one-variable model ended with an uncaught
   * OutOfMemoryError and no answer, and under -Xmx12m it printed the out of memory message and
   * UNKNOWN. The reserve is a share of the heap, and a run without room for it goes without.
   */
  @Test
  void aSmallHeapStillSolvesASmallModel() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("small.fzn");
    Files.writeString(fzn, "var 1..3: x :: output_var;\nsolve satisfy;\n");
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    for (String heap : new String[] {"-Xmx10m", "-Xmx12m"}) {
      ProcessBuilder pb =
          new ProcessBuilder(
              java.toString(),
              heap,
              "-XX:+UseSerialGC",
              "-cp",
              System.getProperty("java.class.path"),
              "org.jacop.fz.Fz2jacop",
              fzn.toString());
      pb.redirectErrorStream(true);
      Process p = pb.start();
      String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
      boolean ended = p.waitFor(60, TimeUnit.SECONDS);
      if (!ended) {
        p.destroyForcibly();
      }
      assertTrue(ended, heap + " " + out);
      assertTrue(out.contains("x = 1;\n----------\n"), heap + " " + out);
      assertFalse(out.contains("Out of memory"), heap + " " + out);
      assertEquals(0, p.exitValue(), heap + " " + out);
    }
  }

  /**
   * The capacity of bin_packing_capa was the upper bound of the load variable, which JaCoP's
   * integer range cut to 536870909: with a capacity of 2^31 - 1 two items of about 5e8 could no
   * longer share the bin, and -a reported the model unsatisfiable. A capacity above what the items
   * can weigh is no constraint; a load that can pass the range is noted, so that the search claims
   * neither completeness nor unsatisfiability.
   */
  @Test
  void binPackingCapacityBeyondTheIntegerRange() throws IOException {
    String out =
        run(
            """
            var 536870908..536870909: x1 :: output_var;
            var 536870908..536870909: x2 :: output_var;
            var 536870908..536870908: x3 :: output_var;
            constraint jacop_bin_packing_capacity([x1,x2,x3], [2147483647,268435456],\
             [536870908,2,536870909], 536870908);
            solve satisfy;
            """,
            "-a")[0];
    // the solutions put two items of about 5e8 into the first bin, a load beyond the range
    assertFalse(out.contains("=====UNSATISFIABLE====="), out);
    assertFalse(out.contains("=========="), out);

    out =
        run(
            """
            var 1..1: x1 :: output_var;
            var 1..1: x2 :: output_var;
            var 1..1: x3 :: output_var;
            constraint jacop_bin_packing_capacity([x1,x2,x3], [2147483647],\
             [400000000,400000000,400000000], 1);
            solve satisfy;
            """,
            "-a")[0];
    assertFalse(out.contains("=====UNSATISFIABLE====="), out);

    // a capacity beyond the range that the items cannot reach is no constraint
    out =
        run(
            """
            var 1..2: x1 :: output_var;
            var 1..2: x2 :: output_var;
            constraint jacop_bin_packing_capacity([x1,x2], [2147483647,1], [300000000,1], 1);
            solve satisfy;
            """,
            "-a")[0];
    assertEquals(2, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("=========="), out);
  }

  /**
   * A float row whose weighted sum may pass the largest double threw an ArithmeticException when
   * posted, and the run ended with an overflow note and no status although x = y = 0 is a solution.
   */
  @Test
  void floatRowWhoseSumPassesTheLargestDoubleIsSolved() throws IOException {
    String out =
        run(
            """
            var -1e300..1e300: x :: output_var;
            var -1e300..1e300: y :: output_var;
            constraint float_lin_eq([1e200,1.0],[x,y],0.0);
            solve satisfy;
            """)[
            0];
    assertTrue(out.contains("----------"), out);
  }

  /**
   * float_pow moved the exact power 2^2 = 4 one ulp outward on both sides, so its ceiling could be
   * 4 or 5 and its floor 3 or 4: each of x = -2 and x = 2 printed two solutions, one of them wrong.
   */
  @Test
  void floatPowOfAnIntegerIsExactUnderCeilAndFloor() throws IOException {
    for (String rounding : new String[] {"float_ceil", "float_floor"}) {
      String out =
          run(
              """
              var -2..2: x :: output_var;
              var -1000.0..1000.0: f;
              var -100000.0..100000.0: t;
              var -200000..200000: y :: output_var;
              constraint int2float(x, f);
              constraint float_pow(f, 2.0, t);
              constraint %s(t, y);
              solve :: int_search([x, y], input_order, indomain_min, complete) satisfy;
              """
                  .formatted(rounding),
              "-a")[0];
      assertEquals(5, out.split("----------", -1).length - 1, out);
      assertFalse(out.contains("y = 5;") || out.contains("y = 3;"), out);
    }
  }

  /**
   * float_sin, float_cos, float_tan and float_atan moved the exact value at 0 one ulp outward, so
   * the ceiling of sin(0) could be 1 and the floor of cos(0) 0: two solutions for x = 0.
   */
  @Test
  void trigonometricFunctionsAtZeroAreExactUnderCeilAndFloor() throws IOException {
    String[][] cases = {
      {"float_sin", "float_ceil", "0"},
      {"float_sin", "float_floor", "0"},
      {"float_tan", "float_ceil", "0"},
      {"float_atan", "float_floor", "0"},
      {"float_cos", "float_floor", "1"}
    };
    for (String[] c : cases) {
      String out =
          run(
              """
              var 0..0: x :: output_var;
              var -10.0..10.0: f;
              var -10.0..10.0: t;
              var -10..10: y :: output_var;
              constraint int2float(x, f);
              constraint %s(f, t);
              constraint %s(t, y);
              solve :: int_search([x, y], input_order, indomain_min, complete) satisfy;
              """
                  .formatted(c[0], c[1]),
              "-a")[0];
      assertEquals(1, out.split("----------", -1).length - 1, c[0] + " " + c[1] + "\n" + out);
      assertTrue(out.contains("y = " + c[2] + ";"), out);
    }
  }

  /**
   * float_asin, float_acos, float_asinh and float_atanh moved the exact value asin(0) = acos(1) =
   * asinh(0) = atanh(0) = 0 one ulp outward, so its ceiling could be 1 and its floor -1.
   */
  @Test
  void inverseTrigonometricFunctionsAtTheirZeroAreExactUnderCeilAndFloor() throws IOException {
    String[][] cases = {
      {"float_asin", "float_ceil", "0"},
      {"float_asin", "float_floor", "0"},
      {"float_acos", "float_ceil", "1"},
      {"float_acos", "float_floor", "1"},
      {"float_asinh", "float_ceil", "0"},
      {"float_atanh", "float_floor", "0"}
    };
    for (String[] c : cases) {
      String out =
          run(
              """
              var %s..%s: x :: output_var;
              var -10.0..10.0: f;
              var -10.0..10.0: t;
              var -10..10: y :: output_var;
              constraint int2float(x, f);
              constraint %s(f, t);
              constraint %s(t, y);
              solve :: int_search([x, y], input_order, indomain_min, complete) satisfy;
              """
                  .formatted(c[2], c[2], c[0], c[1]),
              "-a")[0];
      assertEquals(1, out.split("----------", -1).length - 1, c[0] + " " + c[1] + "\n" + out);
      assertTrue(out.contains("y = 0;"), out);
    }
  }

  /**
   * The search of maximum clique models branched only on the vertices, in place of the default
   * search of the model, so an output variable that no constraint touches was printed unassigned.
   */
  @Test
  void maximumCliqueSearchAssignsTheOtherOutputVariables() throws IOException {
    StringBuilder m = new StringBuilder();
    m.append("var 1..3: y :: output_var;\n");
    m.append("var set of 1..2: s :: output_var;\n");
    StringBuilder sum = new StringBuilder();
    for (int i = 0; i < 10; i++) {
      m.append("var 0..1: x").append(i).append(" :: output_var;\n");
      sum.append(i > 0 ? "," : "").append("x").append(i);
    }
    m.append("var 0..10: z :: output_var :: is_defined_var;\n");
    for (int i = 0; i < 10; i++) {
      m.append("constraint int_lin_le([1,1],[x%d,x%d],1);\n".formatted(i, (i + 1) % 10));
    }
    m.append(
        "constraint int_lin_eq([1,1,1,1,1,1,1,1,1,1,-1],[%s,z],0) :: defines_var(z);\n"
            .formatted(sum));
    m.append("solve maximize z;\n");
    String out = run(m.toString(), "-debug")[0];
    assertTrue(out.contains("maximum clique search"), out);
    assertTrue(out.contains("z = 5;"), out);
    assertTrue(out.matches("(?s).*\\ny = [123];.*"), out);
    assertTrue(out.matches("(?s).*\\ns = (\\{\\}|1|2|1\\.\\.2);.*"), out);
  }

  /**
   * A parallel portfolio reads the model once before its threads start; an out of memory error
   * there was not caught, and the run ended with a stack trace, no answer and exit status 1, where
   * one thread prints the out of memory message and UNKNOWN.
   */
  @Test
  void aPortfolioOutOfMemoryWhileReadingTheModelAnswersUnknown()
      throws IOException, InterruptedException {
    StringBuilder model = new StringBuilder();
    int n = 10000;
    for (int i = 0; i < n; i++) {
      model.append("var 0..1000: x").append(i).append(i == 0 ? " :: output_var;\n" : ";\n");
    }
    for (int i = 0; i + 1 < n; i++) {
      model.append("constraint int_le(x").append(i).append(",x").append(i + 1).append(");\n");
    }
    model.append("solve satisfy;\n");
    Path fzn = tmp.resolve("portfolio-oom.fzn");
    Files.writeString(fzn, model);
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "-Xmx12m",
            "-XX:+UseSerialGC",
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.Fz2jacop",
            "-p",
            "2",
            fzn.toString());
    pb.redirectErrorStream(true);
    Process p = pb.start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    boolean ended = p.waitFor(60, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    assertTrue(ended, out);
    assertTrue(out.contains("%% Out of memory error"), out);
    assertTrue(out.contains("=====UNKNOWN=====\n"), out);
    assertFalse(out.contains("Exception in thread"), out);
    assertEquals(0, p.exitValue(), out);
  }

  /**
   * weighted_subcircuits posted an Alldistinct on the successors at once, over their declared
   * domains: with var int successors it allocated arrays of 2^30 values and the run ended out of
   * memory. The successors' all different is posted with the others, which take Alldiff over wide
   * domains, and the model has the solutions it has with successors in 1..3.
   */
  @Test
  void weightedSubcircuitsOverWideSuccessorsDoesNotRunOutOfMemory()
      throws IOException, InterruptedException {
    String model =
        """
        array [1..9] of int: d = [0,1,2,1,0,1,2,1,0];
        var -536870909..536870909: n1 :: output_var;
        var -536870909..536870909: n2 :: output_var;
        var -536870909..536870909: n3 :: output_var;
        var 0..1: t1 :: output_var;
        var 0..1: t2 :: output_var;
        var 0..1: t3 :: output_var;
        var 0..100: tc :: output_var;
        var 0..100: c :: output_var;
        constraint jacop_weighted_subcircuits([n1,n2,n3],[t1,t2,t3],d,[tc],c,1);
        solve satisfy;
        """;
    String expected = run(model.replace("-536870909..536870909", "1..3"), "-a")[0];
    assertEquals(6, expected.split("----------", -1).length - 1, expected);
    Path fzn = tmp.resolve("wide-weighted-subcircuits.fzn");
    Files.writeString(fzn, model);
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "-Xmx256m",
            "-XX:+UseSerialGC",
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.Fz2jacop",
            "-a",
            fzn.toString());
    pb.redirectErrorStream(true);
    Process p = pb.start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    boolean ended = p.waitFor(60, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    assertTrue(ended, out);
    assertFalse(out.contains("Out of memory"), out);
    assertEquals(solutionSet(expected), solutionSet(out), out);
    assertTrue(out.contains("==========\n"), out);
  }

  private static Set<String> solutionSet(String out) {
    Set<String> solutions = new HashSet<>();
    String[] blocks = out.replace("\r\n", "\n").split("----------\n", -1);
    for (int i = 0; i < blocks.length - 1; i++) {
      String b = blocks[i];
      solutions.add(b.substring(b.indexOf("n1 = ")));
    }
    return solutions;
  }

  /**
   * The bin packing cliques (org.jacop.fz.binPackingCliques=vector) post an Alldistinct over the
   * bins of conflicting items, built over the declared domains of the bins: over var int bins it
   * allocated arrays of 2^30 values and the run ended out of memory. Over such bins the implied
   * cliques are left out.
   */
  @Test
  void binPackingCliquesOverWideBinsDoNotRunOutOfMemory() throws IOException, InterruptedException {
    String model =
        """
        var -536870909..536870909: b1 :: output_var;
        var -536870909..536870909: b2 :: output_var;
        var -536870909..536870909: b3 :: output_var;
        var 0..10: l1;
        var 0..10: l2;
        var 0..10: l3;
        var 0..10: m1;
        var 0..10: m2;
        var 0..10: m3;
        constraint jacop_bin_packing([b1,b2,b3],[l1,l2,l3],[6,6,6],1);
        constraint jacop_bin_packing([b1,b2,b3],[m1,m2,m3],[1,2,6],1);
        solve satisfy;
        """;
    Path fzn = tmp.resolve("wide-bins.fzn");
    Files.writeString(fzn, model);
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "-Xmx256m",
            "-XX:+UseSerialGC",
            "-Dorg.jacop.fz.binPackingCliques=vector",
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.Fz2jacop",
            "-a",
            fzn.toString());
    pb.redirectErrorStream(true);
    Process p = pb.start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    boolean ended = p.waitFor(60, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    assertTrue(ended, out);
    assertFalse(out.contains("Out of memory"), out);
    // the three items of size 6 take the three bins, one each
    assertEquals(6, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("==========\n"), out);
  }

  /**
   * float_pow with a negative constant exponent was posted as z * x^n = 1 with x^n bounded by
   * 1e150, so 1e100^-2 = 1e-200 (x and z well inside the model's range) was reported UNSAT.
   */
  @Test
  void floatPowerWithNegativeExponentKeepsAnIntermediatePowerBeyondTheFloatRange()
      throws IOException {
    String out =
        run(
            """
            var 0.0..1.0e150: x :: output_var;
            var 0.0..1.0e150: z :: output_var;
            constraint float_eq(x, 1.0e100);
            constraint float_pow(x, -2.0, z);
            solve satisfy;
            """)[
            0];
    // 1.0e100 is not its double: x is one of the doubles next to the decimal
    Matcher x = Pattern.compile("x = ([^;]*);").matcher(out);
    assertTrue(x.find(), out);
    assertEquals(1.0e100, Double.parseDouble(x.group(1)), 1.0e85, out);
    assertTrue(out.contains("----------"), out);
  }

  // ChanceTable and ProbMdd reject a p that is one of their decisions; chance_table(x, ..., p) with
  // p among x, or a constant p equal to a constant of x (one dictionary variable), stopped the run
  @Test
  void aChanceTableOrProbMddProbabilityAmongItsDecisionsIsCopied()
      throws IOException, ParseException {
    String vars = "var 0..2: a :: output_var;\nvar 0..3: b :: output_var;\n";
    // p = 2 * [a in {0, 1}]
    String table = "constraint jacop_chance_table([a,%s],[1],[1],[2],[0,1],[1],[1],[2],%s);\n";
    assertEquals(3, allSolutions(vars + table.formatted("b", "b") + "solve satisfy;\n"));
    assertEquals(
        2,
        allSolutions(
            vars + table.formatted("2", "2") + "constraint int_eq(b, 0);\n" + "solve satisfy;\n"));
    // p = [a in {0, 1}] with scale 1
    String mdd = "constraint jacop_prob_mdd([a,%s],[1],[1],[1],[2],[0,1],[0,0],1,%s);\n";
    assertEquals(
        2,
        allSolutions(
            vars + mdd.formatted("1", "1") + "constraint int_eq(b, 0);\n" + "solve satisfy;\n"));
    assertEquals(3, allSolutions(vars + mdd.formatted("b", "b") + "solve satisfy;\n"));
  }

  // ChanceTable takes no variable of more than 2^20 values; chance_table over a variable of a wide
  // domain (an unbounded var int) stopped the run, and the front end now clamps it to the range of
  // its tuple values
  @Test
  void aChanceTableOverAWideVariableIsSolved() throws IOException, ParseException {
    // scenario 1: y in {0, 1}, weight 2; scenario 2: (y, y) in {(1, 1), (2, 2), (3, 3)}, weight 3
    String model =
        """
        var -2000000..2000000: y :: output_var;
        var 0..10: p :: output_var;
        constraint jacop_chance_table([y,y],[1,2],[1,1,2],[2,3],[0,1,1,1,2,2,3,3],[1,1],[1,2],
                                      [2,3],p);
        constraint int_eq(p, %d);
        solve satisfy;
        """;
    assertEquals(1, allSolutions(model.formatted(5)));
    assertEquals(1, allSolutions(model.formatted(2)));
    assertEquals(2, allSolutions(model.formatted(3)));
    assertEquals(0, allSolutions(model.formatted(4)));
  }

  /**
   * Both threads of a portfolio that divide one depth-first search overflow their stacks: each
   * thread's message went to its captured output, and the portfolio printed UNKNOWN alone, where
   * one thread prints the stack overflow line before it.
   */
  @Test
  void aPortfolioWhoseThreadsOverflowTheirStacksPrintsTheStackOverflowLine()
      throws IOException, InterruptedException {
    // the threads of the portfolio take the stack size of the JVM, so it runs in a JVM of its own
    // with a small one, deeper than which every decision of the search takes it
    Path fzn = tmp.resolve("deep.fzn");
    Files.writeString(fzn, deepSearchModel(DEEP_SEARCH_VARIABLES), StandardCharsets.UTF_8);
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    ProcessBuilder pb =
        new ProcessBuilder(
            java.toString(),
            "-Xss" + (SMALL_STACK >> 10) + "k",
            "-cp",
            System.getProperty("java.class.path"),
            "org.jacop.fz.Fz2jacop",
            "--lcg",
            "off",
            "-t",
            "120000",
            "-p",
            "2",
            "--free-config",
            "portfolio-dfs-split=2",
            fzn.toString());
    pb.redirectError(tmp.resolve("deep.err").toFile());
    Process p = pb.start();
    String out =
        new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8).replace("\r\n", "\n");
    boolean ended = p.waitFor(120, TimeUnit.SECONDS);
    if (!ended) {
      p.destroyForcibly();
    }
    assertTrue(ended, out);
    assertTrue(out.contains("%% Stack overflow exception error"), out);
    assertTrue(out.endsWith("=====UNKNOWN=====\n"), out);
    assertEquals(0, p.exitValue(), out);
  }

  /**
   * Each thread of a portfolio read the options again and repeated every message about them on
   * stderr: a wrong option was reported once per thread and once more by the run.
   */
  @Test
  void aPortfolioReportsAWrongOptionOnce() throws IOException {
    String model = "var 1..3: x :: output_var;\nconstraint int_ne(x, 2);\nsolve minimize x;\n";
    for (String threads : new String[] {"2", "4"}) {
      String[] out = run(model, "-p", threads, "--symmetry", "xx", "--presolve-rounds", "0");
      assertTrue(out[0].contains("x = 1;\n----------\n=========="), out[0]);
      for (String message :
          new String[] {
            "%% Symmetry mode xx not known; ignored",
            "%% Presolve rounds must be at least 1; 0 ignored"
          }) {
        assertEquals(1, out[1].split(Pattern.quote(message), -1).length - 1, out[1]);
      }
    }
  }

  /**
   * The threads of a portfolio printed their warnings about the model on stdout into their captured
   * output, which keeps only status and statistics lines: the portfolio dropped the warning that
   * one thread prints about a warm start value outside its domain, and the comment on the
   * constraint that failed as the model was built.
   */
  @Test
  void aPortfolioPrintsTheWarningsAboutTheModelOnce() throws IOException {
    String warm =
        "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\nconstraint int_lt(x,y);\n"
            + "solve :: warm_start([x,y],[7,3]) minimize y;\n";
    String warning = "% Warning: warm_start value 7 is not in domain of x::{1..2}; ignored\n";
    String failing =
        "var 1..3: x :: output_var;\nvar 0..9: y :: output_var;\n"
            + "constraint int_lin_eq([5,1],[x,y],2);\nsolve satisfy;\n";
    String problem = "%% problem detected for int_lin_eq\n";
    for (String threads : new String[] {"1", "2", "4"}) {
      String out = run(warm, "-p", threads)[0];
      assertEquals(1, out.split(Pattern.quote(warning), -1).length - 1, out);
      assertTrue(out.startsWith(warning), out);
      assertTrue(out.endsWith("y = 2;\n----------\n==========\n"), out);
      out = run(failing, "-p", threads)[0];
      assertEquals(problem + "=====UNSATISFIABLE=====\n", out, out);
    }
  }

  /**
   * Each thread of a portfolio printed its warnings about the model on stderr: a domain narrowed to
   * JaCoP's range and an unsupported search annotation were reported once per thread, where one
   * thread reports them once.
   */
  @Test
  void aPortfolioPrintsTheWarningsAboutTheModelOnStderrOnce() throws IOException {
    String narrowed =
        "var 1..3: x :: output_var;\nvar 0..2000000000: y :: output_var;\n"
            + "constraint int_lin_le([1,1],[x,y],1500000000);\nsolve maximize x;\n";
    String clamped = "%% Warning: 1 variable domain reaches beyond JaCoP's integer range";
    String search =
        "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\nconstraint int_lt(x,y);\n"
            + "solve :: bogus_search([x,y]) minimize y;\n";
    String ignored = "%% Warning: Not supported search annotation: \"bogus_search\"; ignored";
    for (String threads : new String[] {"1", "2", "4"}) {
      String[] out = run(narrowed, "-p", threads);
      assertTrue(out[0].contains("x = 3;"), out[0]);
      assertEquals(1, out[1].split(Pattern.quote(clamped), -1).length - 1, out[1]);
      out = run(search, "-p", threads);
      assertTrue(out[0].endsWith("y = 2;\n----------\n==========\n"), out[0]);
      assertEquals(1, out[1].split(Pattern.quote(ignored), -1).length - 1, out[1]);
    }
  }

  // float_lin rows of decimal constants over integers lost solutions: 0.1 a + 0.2 b = 0.3 lost
  // a = b = 1 since 0.1 + 0.2 != 0.3 in doubles; the rows are now widened by their rounding error,
  // and every relation and reification counts the solutions of the decimal relation
  @Test
  void aFloatRowOfDecimalConstantsKeepsTheSolutionsOfTheDecimalRelation()
      throws IOException, ParseException {
    String[][] rows = {
      {"0.1", "0.2", "1", "1"},
      {"0.3", "-0.7", "2", "-1"},
      {"1.1", "0.123", "-2", "2"},
      {"-0.1", "0.3", "1", "-2"},
      {"0.7", "0.7", "-1", "2"},
      {"3.3", "-1e-3", "2", "2"}
    };
    String[] relations = {"eq", "le", "lt", "ne"};
    for (String[] row : rows) {
      BigDecimal c1 = new BigDecimal(row[0]);
      BigDecimal c2 = new BigDecimal(row[1]);
      BigDecimal rhs = c1.multiply(new BigDecimal(row[2])).add(c2.multiply(new BigDecimal(row[3])));
      String head =
          """
          var -2..2: a :: output_var;
          var -2..2: b :: output_var;
          var bool: r :: output_var;
          var float: x;
          var float: y;
          constraint int2float(a,x);
          constraint int2float(b,y);
          """;
      String args = "[%s,%s],[x,y],%s".formatted(row[0], row[1], rhs.toPlainString());
      for (String rel : relations) {
        int expected = 0;
        for (int a = -2; a <= 2; a++) {
          for (int b = -2; b <= 2; b++) {
            int cmp =
                c1.multiply(BigDecimal.valueOf(a))
                    .add(c2.multiply(BigDecimal.valueOf(b)))
                    .compareTo(rhs);
            boolean holds =
                switch (rel) {
                  case "eq" -> cmp == 0;
                  case "le" -> cmp <= 0;
                  case "lt" -> cmp < 0;
                  default -> cmp != 0;
                };
            expected += holds ? 1 : 0;
          }
        }
        String plain = head + "constraint bool_eq(r,true);\nconstraint float_lin_%s(%s);\n";
        String reified = head + "constraint float_lin_%s_reif(%s,r);\nconstraint bool_eq(r,%s);\n";
        String what = rel + " " + args;
        assertEquals(expected, allSolutions(plain.formatted(rel, args) + "solve satisfy;\n"), what);
        assertEquals(
            expected,
            allSolutions(reified.formatted(rel, args, "true") + "solve satisfy;\n"),
            what + " reified true");
        assertEquals(
            25 - expected,
            allSolutions(reified.formatted(rel, args, "false") + "solve satisfy;\n"),
            what + " reified false");
      }
    }
  }

  /**
   * The handler of Fz2jacop for an out of memory error gives back a reserve of memory to print the
   * answer; in a portfolio another thread can take it, and the handler ran out of memory again. The
   * error escaped the thread, which printed a stack trace and was not counted as run: with every
   * thread so, the portfolio printed no answer and ended with status 1, where one thread prints the
   * out of memory message and UNKNOWN. Likewise for a stack overflow.
   */
  @Test
  void aPortfolioThreadEndedByAnErrorOutOfItsHandlerAnswersAsOneThread() throws IOException {
    String model = "var 1..3: x :: output_var;\nconstraint int_ne(x, 2);\nsolve satisfy;\n";
    String[][] cases = {
      {"oom", "%% Out of memory error; consider option -Xmx... for JVM\n=====UNKNOWN=====\n"},
      {"so", Portfolio.STACK_OVERFLOW + "\n=====UNKNOWN=====\n"}
    };
    for (String[] c : cases) {
      Portfolio.workerErrorForTest =
          c[0].equals("oom") ? new OutOfMemoryError("test") : new StackOverflowError("test");
      String[] out;
      try {
        out = run(model, "-p", "2", "-t", "10000");
      } finally {
        Portfolio.workerErrorForTest = null;
      }
      assertEquals(c[1], out[0], out[0] + out[1]);
      assertFalse(out[1].contains("Exception in thread"), out[1]);
      assertEquals(0, lastStatus);
    }
  }

  /**
   * A time-out while a constraint was posted (here the propagation of three linear rows that creep
   * through domains of a billion values) printed "problem detected" for the constraint on stderr,
   * as for an error in it; a thread of a portfolio stopped there printed it too. The run answers as
   * at a time-out elsewhere: UNKNOWN and the time-out line, without it.
   */
  @Test
  void aTimeOutWhilePostingAConstraintIsNoProblemOfTheConstraint() throws IOException {
    String model =
        "var -500000000..500000000: x :: output_var;\n"
            + "var -500000000..500000000: y :: output_var;\n"
            + "var -500000000..500000000: z :: output_var;\n"
            + "constraint int_lin_le([2,-2],[x,y],-1);\nconstraint int_lin_le([2,-2],[y,z],-1);\n"
            + "constraint int_lin_le([2,-2],[z,x],-1);\nsolve satisfy;\n";
    String[] out = run(model, "-t", "500");
    assertEquals("=====UNKNOWN=====\n%% =====TIME-OUT=====\n", out[0], out[0] + out[1]);
    assertFalse(out[1].contains("problem detected"), out[1]);
    assertEquals(0, lastStatus);
  }

  /**
   * Common subexpressions made the second variable of each equality an alias of the first and moved
   * the aliases of the second to the first: in a chain y = x, z = y, ... each equality moved all
   * the aliases before it, and 40,000 equalities took 40 s. The variable with fewer aliases becomes
   * the alias.
   */
  @Test
  void aLongChainOfEqualitiesIsAliasedInLinearTime() throws IOException {
    int n = 60000;
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var 0..10: x").append(i).append(i == 0 ? " :: output_var;\n" : ";\n");
    }
    for (int i = 0; i + 1 < n; i++) {
      model.append("constraint int_eq(x").append(i + 1).append(",x").append(i).append(");\n");
    }
    model.append("constraint int_le(3,x").append(n - 1).append(");\nsolve satisfy;\n");
    String[] out = run(model.toString(), "-t", "30000");
    assertEquals("x0 = 3;\n----------\n", out[0], out[0] + out[1]);
  }

  /**
   * The variables that common subexpressions made aliases of others are in no constraint, but LCG
   * branched on each of them once every other variable was fixed, with a scan of the variables per
   * decision: a chain of 40,000 equalities under an objective took 10 s in 39,998 decisions. LCG
   * takes them as unused, as the variables the other reformulations replace.
   */
  @Test
  void lcgDoesNotBranchOnTheAliasesOfAChainOfEqualities() throws IOException {
    int n = 3000;
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var 0..10: x").append(i).append(i == n - 1 ? " :: output_var;\n" : ";\n");
    }
    for (int i = 0; i + 1 < n; i++) {
      model.append("constraint int_eq(x").append(i).append(",x").append(i + 1).append(");\n");
    }
    model.append("constraint int_le(3,x0);\nsolve minimize x0;\n");
    String[] out = run(model.toString(), "--lcg", "on", "-s");
    assertTrue(out[0].startsWith("x2999 = 3;\n----------\n==========\n"), out[0]);
    Matcher nodes = Pattern.compile("%%%mzn-stat: nodes=(\\d+)").matcher(out[0]);
    assertTrue(nodes.find(), out[0]);
    assertTrue(Integer.parseInt(nodes.group(1)) < 10, out[0]);
  }

  // float_plus and float_times by a decimal constant, and float_lin_eq of two terms of weights +-1,
  // were posted as PplusCeqR, PmulCeqR and PplusQeqR on the double of the constant: a + 0.1 is
  // not a + 1/10, so 10 (a + 0.1) <= 1 lost a = 0, and x - y = -2.9699997 failed while the model
  // was read; they are rows widened by the rounding error now, like the other float_lin rows
  @Test
  void aFloatSumOrProductByADecimalConstantKeepsTheSolutionsOfTheDecimalRelation()
      throws IOException, ParseException {
    // the definition of y from x, and y as a decimal function of a
    String[][] definitions = {
      {"float_plus(x,0.1,y)", "1", "0.1"},
      {"float_plus(0.9,x,y)", "1", "0.9"},
      {"float_times(x,0.1,y)", "0.1", "0"},
      {"float_times(-1.1,x,y)", "-1.1", "0"},
      {"float_times(x,0.7,y)", "0.7", "0"},
      {"float_lin_eq([1.0,-1.0],[y,x],0.3)", "1", "0.3"},
      {"float_lin_eq([-1.0,1.0],[x,y],3.3)", "1", "3.3"},
      {"float_lin_eq([1.0,1.0],[y,x],2.1)", "-1", "2.1"},
      {"float_lin_eq([1.0,1.0],[x,y],-0.7)", "-1", "-0.7"}
    };
    // the ties of a strict relation are left out: y is then an interval of one ulp around the
    // decimal, and a strict row on it is decided within the precision
    String[] relations = {"eq", "le", "ge"};
    for (String[] definition : definitions) {
      BigDecimal slope = new BigDecimal(definition[1]);
      BigDecimal offset = new BigDecimal(definition[2]);
      for (int at = -3; at <= 3; at++) {
        // 10 y = k, with k the integer 10 y takes at a = at
        BigDecimal k = BigDecimal.TEN.multiply(slope.multiply(BigDecimal.valueOf(at)).add(offset));
        for (String rel : relations) {
          int expected = 0;
          for (int a = -3; a <= 3; a++) {
            int cmp =
                BigDecimal.TEN
                    .multiply(slope.multiply(BigDecimal.valueOf(a)).add(offset))
                    .compareTo(k);
            expected +=
                (rel.equals("eq") ? cmp == 0 : rel.equals("le") ? cmp <= 0 : cmp >= 0) ? 1 : 0;
          }
          String row =
              rel.equals("ge")
                  ? "float_lin_le([-10.0],[y],%s)".formatted(k.negate().toPlainString())
                  : "float_lin_%s([10.0],[y],%s)".formatted(rel, k.toPlainString());
          String model =
              """
              var -3..3: a :: output_var;
              var float: x;
              var float: y;
              constraint int2float(a,x);
              constraint %s;
              constraint %s;
              solve satisfy;
              """
                  .formatted(definition[0], row);
          assertEquals(expected, allSolutions(model), model);
        }
      }
    }
  }

  // a constant among the variables of a float_lin row was moved into the right-hand side at its
  // double, not at the decimal it stands for: 0.6 x + 1.1 = -1.3 lost x = -4 and 1.0 * -0.7 +
  // 0.05 * 2.5 = -0.575 failed, since 0.7 and 1.1 are not their doubles
  @Test
  void aConstantInAFloatRowOfDecimalConstantsIsItsDecimal() throws IOException, ParseException {
    // weight of x, weight of the constant, the constant
    String[][] rows = {
      {"0.6", "1.0", "1.1"},
      {"0.3", "-0.3", "-0.7"},
      {"1.0", "0.05", "2.5"},
      {"-0.1", "0.7", "0.3"},
      {"1.1", "1.0", "-0.7"}
    };
    String[] relations = {"eq", "le", "lt", "ne"};
    for (String[] row : rows) {
      BigDecimal w = new BigDecimal(row[0]);
      BigDecimal v = new BigDecimal(row[1]).multiply(new BigDecimal(row[2]));
      for (int at = -4; at <= 3; at += 7) {
        BigDecimal rhs = w.multiply(BigDecimal.valueOf(at)).add(v);
        String args = "[%s,%s],[x,%s],%s".formatted(row[0], row[1], row[2], rhs.toPlainString());
        for (String rel : relations) {
          int expected = 0;
          for (int a = -4; a <= 3; a++) {
            int cmp = w.multiply(BigDecimal.valueOf(a)).add(v).compareTo(rhs);
            boolean holds =
                switch (rel) {
                  case "eq" -> cmp == 0;
                  case "le" -> cmp <= 0;
                  case "lt" -> cmp < 0;
                  default -> cmp != 0;
                };
            expected += holds ? 1 : 0;
          }
          String model =
              """
              var -4..3: a :: output_var;
              var float: x;
              constraint int2float(a,x);
              constraint float_lin_%s(%s);
              solve satisfy;
              """
                  .formatted(rel, args);
          assertEquals(expected, allSolutions(model), model);
        }
      }
    }
    assertEquals(
        1,
        allSolutions(
            "var 0..1: a :: output_var;\nconstraint int_eq(a,1);\n"
                + "constraint float_lin_eq([1.0,0.05],[-0.7,2.5],-0.575);\nsolve satisfy;\n"));
  }

  /**
   * float_lin_eq rows x + y = 2.3 of a constant that is not its decimal were posted as LinearFloat
   * rows widened by the rounding error, beside the PplusQeqR of the rows of an exact constant: the
   * mix converged in three times as many consistency calls as PplusQeqR alone (numerica_p24, 6.7
   * million against 2.1 million in the same 143 nodes). The constant is now the interval of the
   * doubles next to it in PplusQeqR.
   */
  @Test
  void floatRowsOfTwoUnitWeightsAndAnInexactConstantPropagateAsPlusConstraints()
      throws IOException {
    String model =
        """
        array [1..2] of float: X12 = [1.0,1.0];
        var float: X0;
        var float: X1;
        var float: X2;
        var float: X3;
        var float: X4;
        var float: X5;
        var float: X6 ::var_is_introduced :: is_defined_var;
        var float: X7 ::var_is_introduced :: is_defined_var;
        var float: X8 ::var_is_introduced :: is_defined_var;
        var float: X9 ::var_is_introduced :: is_defined_var;
        var float: X10 ::var_is_introduced :: is_defined_var;
        var float: X11 ::var_is_introduced :: is_defined_var;
        var float: X14 ::var_is_introduced :: is_defined_var;
        var float: X15 ::var_is_introduced :: is_defined_var;
        var float: X16 ::var_is_introduced :: is_defined_var;
        var float: X17 ::var_is_introduced :: is_defined_var;
        var float: X18 ::var_is_introduced :: is_defined_var;
        var float: X20 ::var_is_introduced :: is_defined_var;
        var float: X21 ::var_is_introduced :: is_defined_var;
        var float: X23 ::var_is_introduced :: is_defined_var;
        var float: X24 ::var_is_introduced :: is_defined_var;
        var float: X25 ::var_is_introduced :: is_defined_var;
        var float: X26 ::var_is_introduced :: is_defined_var;
        var float: X28 ::var_is_introduced :: is_defined_var;
        var float: X29 ::var_is_introduced :: is_defined_var;
        var float: X31 ::var_is_introduced :: is_defined_var;
        var float: X32 ::var_is_introduced :: is_defined_var;
        array [1..6] of var float: x:: output_array([1..6]) = [X0,X1,X2,X3,X4,X5];
        constraint float_lin_eq(X12,[X11,X8],2.3);
        constraint float_lin_eq(X12,[X18,X16],3.1);
        constraint float_lin_eq(X12,[X21,X20],4.3);
        constraint float_lin_eq(X12,[X26,X23],5.1);
        constraint float_lin_eq(X12,[X29,X28],1.0);
        constraint float_lin_eq(X12,[X32,X31],1.0);
        constraint float_times(X5,X1,X6):: defines_var(X6);
        constraint float_times(X6,X1,X7):: defines_var(X7);
        constraint float_times(X7,X3,X8):: defines_var(X8);
        constraint float_times(X4,X0,X9):: defines_var(X9);
        constraint float_times(X9,X0,X10):: defines_var(X10);
        constraint float_times(X10,X2,X11):: defines_var(X11);
        constraint float_times(X5,X3,X14):: defines_var(X14);
        constraint float_times(X14,X3,X15):: defines_var(X15);
        constraint float_times(X15,X1,X16):: defines_var(X16);
        constraint float_times(X9,X2,X17):: defines_var(X17);
        constraint float_times(X17,X2,X18):: defines_var(X18);
        constraint float_times(X7,X1,X20):: defines_var(X20);
        constraint float_times(X10,X0,X21):: defines_var(X21);
        constraint float_times(X15,X3,X23):: defines_var(X23);
        constraint float_times(X4,X2,X24):: defines_var(X24);
        constraint float_times(X24,X2,X25):: defines_var(X25);
        constraint float_times(X25,X2,X26):: defines_var(X26);
        constraint float_times(X3,X3,X28):: defines_var(X28);
        constraint float_times(X1,X1,X29):: defines_var(X29);
        constraint float_times(X2,X2,X31):: defines_var(X31);
        constraint float_times(X0,X0,X32):: defines_var(X32);
        solve :: float_search(x,0.001,input_order,indomain_split,complete) satisfy;
        """;
    // about propagation: the leaf completion refutes each box of x by splitting its 21 products
    String[] out = runSplitting("false", model, "-s");
    assertTrue(out[0].startsWith("x = array1d(1..6, [-0.841372509868991, "), out[0]);
    Matcher propagations = Pattern.compile("%%%mzn-stat: propagations=(\\d+)").matcher(out[0]);
    assertTrue(propagations.find(), out[0]);
    assertTrue(Long.parseLong(propagations.group(1)) < 4_000_000, out[0]);
  }

  /**
   * The declared bounds of a float variable were the doubles of the decimals written: 2.1 is above
   * the double 2.1, so x + 0.1 = y with x = 2 and y declared in 2.1..3.0 lost x = 2 (and 3 - 0.1 =
   * y with y in 2.0..2.9 lost x = 3) once the sum keeps the solutions of the decimal relation: y -
   * x then misses the doubles next to 0.1. The bounds are widened to the doubles on the outer side
   * of their decimals.
   */
  @Test
  void aDeclaredFloatBoundIsTheDecimalWritten() throws IOException, ParseException {
    String[][] cases = {
      {"var 2.1..3.0: y;", "y", "0.1", "2"},
      {"var 2.0..2.9: y;", "y", "-0.1", "3"},
      {"array [1..2] of var 2.1..3.0: a;", "a[2]", "0.1", "2"},
      {"array [1..2] of var 2.0..2.9: a;", "a[1]", "-0.1", "3"}
    };
    for (String[] c : cases) {
      for (String sum :
          new String[] {"float_plus(x,%s,%s)", "float_lin_eq([1.0,-1.0],[%2$s,x],%1$s)"}) {
        String model =
            "var %s..%s: i :: output_var;\nvar float: x;\n%s\nconstraint int2float(i,x);\n"
                    .formatted(c[3], Integer.parseInt(c[3]) + 1, c[0])
                + "constraint %s;\nsolve satisfy;\n".formatted(sum.formatted(c[2], c[1]));
        assertEquals(1, allSolutions(model), model);
      }
    }
  }

  /**
   * A comparison of a float variable with a constant that is not its decimal compared with the
   * double: float_eq(y, 2.1) fixed y to the double 2.1, above the decimal 2.1 = x + 0.1, so x = 2
   * was lost, and 2.0 - 0.1 = 1.9 lost 1.9 &lt;= y, float_le_reif(1.999997, y, true) with y = 2 -
   * 0.000003 and y = -20.8 in 7 * 2 + 0.5 * y = 3.6 the same way. The constant is now the decimal:
   * equal to it are the doubles next to it, a bound is the double on the outer side of it and a
   * reified comparison is a float_lin row of decimal constants.
   */
  @Test
  void aFloatComparisonWithAnInexactConstantComparesWithItsDecimal()
      throws IOException, ParseException {
    String[][] cases = {
      {"float_plus(x,0.1,y)", "float_eq(y,2.1)", "1"},
      {"float_plus(x,0.1,y)", "float_eq(2.1,y)", "1"},
      {"float_plus(x,0.1,y)", "float_eq_reif(y,2.1,true)", "1"},
      {"float_plus(x,0.1,y)", "float_ne_reif(2.1,y,false)", "1"},
      {"float_plus(x,-0.1,y)", "float_le(1.9,y)", "2"},
      {"float_plus(x,-0.1,y)", "float_le(y,1.9)", "1"},
      {"float_plus(x,-0.1,y)", "float_le_reif(1.9,y,true)", "2"},
      {"float_plus(x,-0.000003,y)", "float_le_reif(1.999997,y,true)", "2"},
      {"float_plus(x,-0.000003,y)", "float_lt_reif(y,1.999997,false)", "2"},
      {"float_lin_eq([7.0,0.5],[x,y],3.6)", "float_eq(y,-20.8)", "1"},
      {"float_lin_eq([7.0,0.5],[x,y],3.6)", "float_le(y,-20.8)", "2"},
      {"float_lin_eq([7.0,0.5],[x,y],3.6)", "float_lt(-20.80001,y)", "1"}
    };
    for (String[] c : cases) {
      String model =
          "var 2..3: i :: output_var;\nvar float: x;\nvar float: y;\nconstraint int2float(i,x);\n"
              + "constraint %s;\nconstraint %s;\nsolve satisfy;\n".formatted(c[0], c[1]);
      assertEquals(Integer.parseInt(c[2]), allSolutions(model), model);
    }
  }

  /**
   * A float_lin row of two variables, one of them a literal that is not its decimal, took the
   * dedicated constraints at the double of the literal: x - 0.98 = 0.02 was PplusQeqR over the
   * doubles next to 0.02 and the double 0.98, and 1 - 0.98 misses them, so x = 1 was lost (on
   * develop through PplusCeqR too). Such a row is now LinearFloat of decimal constants, which moves
   * the literal into its sum at its decimal.
   */
  @Test
  void aTwoTermFloatRowWithAnInexactLiteralKeepsTheDecimalSolution()
      throws IOException, ParseException {
    String[][] cases = {
      {"float_lin_eq([1.0,-1.0],[x,0.98],0.02)", "1"},
      {"float_lin_eq([-1.0,1.0],[0.98,x],0.02)", "1"},
      {"float_lin_eq([1.0,1.0],[x,-0.98],0.02)", "1"},
      {"float_lin_eq([1.0,-1.0],[x,0.7],0.3)", "1"},
      {"float_lin_le([-1.0,1.0],[x,1.3],0.3)", "2"},
      {"float_lin_lt([1.0,-1.0],[x,0.98],0.02)", "1"}
    };
    for (String[] c : cases) {
      String model =
          "var 0..2: i :: output_var;\nvar float: x;\nconstraint int2float(i,x);\n"
              + "constraint %s;\nsolve satisfy;\n".formatted(c[0]);
      assertEquals(Integer.parseInt(c[1]), allSolutions(model), model);
    }
  }

  /**
   * float_div by a literal that is not its decimal divided by its double: with y = -2 + 0.074 =
   * -1.926 widened to hold the decimal, y / 0.009 lay below -214 and the declared bound -214.0 lost
   * i = -2. The literal is now the interval of the doubles next to it, as in float_times.
   */
  @Test
  void floatDivisionByAnInexactDecimalKeepsTheDecimalSolution() throws IOException, ParseException {
    String model =
        """
        var -2..-1: i :: output_var;
        var float: x;
        var float: y;
        var -214.0..0.0: z;
        constraint int2float(i,x);
        constraint float_plus(x,0.074,y);
        constraint float_div(y,0.009,z);
        solve satisfy;
        """;
    assertEquals(2, allSolutions(model), model);
  }

  // the warnings about the search come from the portfolio thread with the options given, as it
  // starts its search; another thread that answered first stopped it while it read the model, and
  // the warning was missing in about one run of nine
  @Test
  void aPortfolioPrintsTheWarningsAboutTheSearchWhenAnotherThreadAnswersFirst() throws IOException {
    String search =
        "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\nconstraint int_lt(x,y);\n"
            + "solve :: bogus_search([x,y]) minimize y;\n";
    String ignored = "%% Warning: Not supported search annotation: \"bogus_search\"; ignored";
    for (int k = 0; k < 40; k++) {
      String[] out = run(search, "-p", k % 2 == 0 ? "4" : "2");
      assertTrue(out[0].endsWith("y = 2;\n----------\n==========\n"), out[0]);
      assertEquals(1, out[1].split(Pattern.quote(ignored), -1).length - 1, k + ": " + out[1]);
    }
  }

  /**
   * A float comparison of a literal with a float parameter took the parameter as a variable fixed
   * to its double and the literal as a constant whose bound moves to the double on the other side
   * of its decimal: float_lt(0.1,c) with c = 0.1 moved the bound to the double of 0.1 itself and
   * held. Two constants (literals or parameters) are now compared as their doubles, which are
   * ordered as their decimals, and a parameter is compared as a literal.
   */
  @Test
  void aFloatComparisonOfALiteralWithAFloatParameterComparesTheDecimals()
      throws IOException, ParseException {
    String[][] cases = {
      {"float_lt(0.1,c)", "0"},
      {"float_lt(c,0.1)", "0"},
      {"float_le(0.1,c)", "3"},
      {"float_ne(c,0.1)", "0"},
      {"float_lt(d,c)", "0"},
      {"float_lt_reif(0.1,c,b)", "0"},
      {"float_le_reif(c,0.1,b)", "3"},
      {"float_lt(y,c)", "0"},
      {"float_le(c,y)", "3"}
    };
    for (String[] c : cases) {
      String model =
          "var bool: b :: output_var;\nfloat: c = 0.1;\nfloat: d = 0.3;\n"
              + "var 1..3: i :: output_var;\nvar float: y;\nconstraint int2float(i,y);\n"
              + "constraint bool_eq(b,true);\nconstraint %s;\nsolve satisfy;\n".formatted(c[0]);
      assertEquals(Integer.parseInt(c[1]), allSolutions(model), model);
    }
  }

  /**
   * A float literal or parameter that is not its decimal, as an argument of a float constraint
   * other than a float_lin row or a comparison, was a variable fixed to its double: with y = -0.8 +
   * -0.02 widened to hold -0.82, y + y missed the double of -1.64 (develop held it with the double
   * of -0.02 instead), and -0.36 + 4.193 missed the double of 3.833 also on develop. Such a
   * constant is now the interval of the doubles next to it, as the constants of float_plus,
   * float_times and float_div already were.
   */
  @Test
  void anInexactFloatConstantInAnyArgumentHoldsItsDecimal() throws IOException, ParseException {
    String[][] cases = {
      {"float_plus(-0.02,-0.8,y)", "float_plus(y,y,-1.64)", "2"},
      {"float_plus(-0.36,4.193,y)", "float_abs(y,3.833)", "2"},
      {"float_plus(c,4.193,y)", "float_abs(y,3.833)", "2"},
      {"float_plus(-0.02,-0.8,y)", "float_min(y,-0.8,z)", "2"}
    };
    for (String[] c : cases) {
      String model =
          "float: c = -0.36;\nvar 0..1: i :: output_var;\nvar float: y;\nvar float: z;\n"
              + "constraint %s;\nconstraint %s;\nconstraint float_plus(z,z,-1.64);\n"
                  .formatted(c[0], c[1])
              + "solve satisfy;\n";
      assertEquals(Integer.parseInt(c[2]), allSolutions(model), model);
    }
  }

  /**
   * A float variable declared equal to a constant that is not its decimal was fixed to its double:
   * y = -0.8 and z = -1.64 with y + -0.02 = w, -0.02 widened to hold its decimal, missed w + w = z
   * (develop held it with the double of -0.02). Such a variable now lies between the doubles next
   * to the constant, which hold its decimal and print as it.
   */
  @Test
  void aFloatVariableDeclaredEqualToAnInexactConstantHoldsItsDecimal()
      throws IOException, ParseException {
    for (String z : new String[] {"var float: z", "var -2.0..0.0: z :: output_var"}) {
      String model =
          "var float: y = -0.8;\n%s = -1.64;\nvar float: w;\n".formatted(z)
              + "constraint float_plus(y,-0.02,w);\nconstraint float_plus(w,w,z);\nsolve satisfy;\n";
      assertEquals(1, allSolutions(model), model);
    }
    String model =
        "var -2.0..0.0: z :: output_var = -1.64;\nconstraint float_le(z,0.0);\nsolve satisfy;\n";
    assertTrue(run(model)[0].startsWith("z = -1.64;\n----------"), model);
  }

  /**
   * The float constants of array_float_element, array_var_float_element, the float maximum and
   * minimum of an array and jacop_if_then_else_float were their doubles: y = -0.8 from the array
   * and y + -0.02 = w, with -0.02 widened to hold its decimal, missed w + w = z for z = -1.64 from
   * another array (develop held it with the double of -0.02). A constant that is not its decimal is
   * now the interval of the doubles next to it there too.
   */
  @Test
  void inexactFloatConstantsOfArraysHoldTheirDecimals() throws IOException, ParseException {
    String[][] cases = {
      {"array_float_element(i,[-0.8,-0.7],y)", "1"},
      {"array_var_float_element(i,[-0.8,-0.7],y)", "1"},
      {"jacop_float_maximum([-0.8,-0.9],y)", "2"},
      {"jacop_float_minimum([-0.8,-0.7],y)", "2"},
      {"int_eq_reif(i,1,b);\nconstraint jacop_if_then_else_float([b,true],[-0.8,-0.7],y)", "1"}
    };
    for (String[] c : cases) {
      String model =
          "var 1..2: i :: output_var;\nvar 1..2: j :: output_var;\nvar bool: b;\nvar float: y;\n"
              + "var float: w;\nvar float: z;\nconstraint %s;\n".formatted(c[0])
              + "constraint array_float_element(j,[-1.64,-1.0],z);\n"
              + "constraint float_plus(y,-0.02,w);\nconstraint float_plus(w,w,z);\nsolve satisfy;\n";
      assertEquals(Integer.parseInt(c[1]), allSolutions(model), model);
    }
  }

  @Test
  void aStoreStoppedWhileTheModelIsPostedEndsAsATimeOut() {
    // a portfolio stops a thread with Store.interrupt(): the propagation of a constraint posted
    // after it fails, which is no problem of the constraint and no proof of unsatisfiability
    Parser parser =
        new Parser(
            new java.io.StringReader(
                """
                var 0..9: x :: output_var;
                var 0..9: y :: output_var;
                constraint int_lin_eq([1,1],[x,y],5);
                solve satisfy;
                """));
    parser.setOptions(new Options(new String[] {"-t", "3000", "model.fzn"}));
    parser.getStore().interrupt();
    PrintStream originalOut = System.out;
    ByteArrayOutputStream printed = new ByteArrayOutputStream();
    try (PrintStream capture = new PrintStream(printed, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      assertThrows(ModelTimeOut.class, parser::model);
    } finally {
      System.setOut(originalOut);
    }
    assertFalse(
        printed.toString(StandardCharsets.UTF_8).contains("problem detected"), printed::toString);
  }

  /**
   * An element a[i] of a float parameter array, or a constant of a var float array literal, was the
   * point of its double where the literal is widened: x - 0.00036 * x = 3.99856 for x = 4 failed
   * with the constant written as q[1] or as v[2] (and the index check read the float of the node,
   * so a negative index escaped it). Such an element is now the interval of the doubles next to it.
   */
  @Test
  void inexactFloatArrayElementsHoldTheirDecimals() throws IOException, ParseException {
    for (String c : new String[] {"3.99856", "q[1]", "v[2]"}) {
      String model =
          "array [1..1] of float: q = [3.99856];\nvar 0..5: i :: output_var;\nvar float: x;\n"
              + "var float: y;\narray [1..2] of var float: v = [x,3.99856];\n"
              + "constraint int2float(i,x);\nconstraint float_times(-0.00036,x,y);\n"
              + "constraint float_plus(x,y,%s);\nsolve satisfy;\n".formatted(c);
      assertEquals(1, allSolutions(model), model);
    }
  }

  /**
   * float_pow with a constant exponent that is not its decimal (0.3) took the double of the
   * exponent, and x^c on it is off by |ln x| times its rounding error, more than the one ulp
   * PowPeqR allows: (1e10 * i)^0.3 = y with y * y = 1e6 had no solution (develop too). The exponent
   * is now the interval of the doubles next to the decimal.
   */
  @Test
  void floatPowWithAnInexactConstantExponentHoldsThePowerOfTheDecimal()
      throws IOException, ParseException {
    String[][] cases = {{"0.3", "1.0e6"}, {"-0.3", "1.0e-6"}, {"p", "1.0e6"}, {"q[1]", "1.0e6"}};
    for (String[] c : cases) {
      String model =
          "float: p = 0.3;\narray [1..1] of float: q = [0.3];\nvar 1..3: i :: output_var;\n"
              + "var float: x;\nvar float: t;\nvar float: y;\nconstraint int2float(i,x);\n"
              + "constraint float_times(x,1.0e10,t);\nconstraint float_pow(t,%s,y);\n"
                  .formatted(c[0])
              + "constraint float_times(y,y,%s);\nsolve satisfy;\n".formatted(c[1]);
      assertEquals(1, allSolutions(model), model);
    }
  }

  /**
   * The warnings that a float domain beyond JaCoP's range is narrowed and that float_pow of a
   * negative base and a variable exponent prunes the base went to stderr straight from each thread
   * of a portfolio, once per thread. A comment between var and the float domain hides the float
   * variables from the portfolio, which then runs the model. The exponent holds no integer, so a
   * negative base has no power and is pruned.
   */
  @Test
  void aPortfolioPrintsTheFloatDomainAndFloatPowWarningsOnce() throws IOException {
    String model =
        "var %\n -1.0e200..1.0e200: x :: output_var;\nvar %\n -2.0..2.0: b;\n"
            + "var %\n 1.2..1.8: y;\nvar %\n 0.0..10.0: z;\nvar 1..3: i :: output_var;\n"
            + "constraint float_pow(b,y,z);\nconstraint float_eq(b,1.0);\n"
            + "constraint float_lin_eq([1.0],[x],1.0);\nsolve satisfy;\n";
    for (String threads : new String[] {"1", "2", "4"}) {
      String[] out = run(model, "-p", threads);
      assertTrue(out[0].contains("x = 1.0;"), out[0]);
      for (String warning :
          new String[] {
            "Minimal value for float variable x too low",
            "Maximal value for float variable x too high",
            "constraint float_pow is not defined"
          }) {
        assertEquals(1, out[1].split(Pattern.quote(warning), -1).length - 1, out[1]);
      }
    }
  }

  @Test
  void floatVariablesWithACommentAfterVarAreSolvedInOneThread() throws IOException {
    // the portfolio looked for float variables by "var" and a float type or range separated by
    // white space only, so a comment between them let it run a float model in several threads
    String model =
        "var %% a comment\n float: x :: output_var;\n"
            + "array [1..1] of var %% another\n -1.5..2.5: y :: output_array([1..1]);\n"
            + "var 0..30: k :: output_var;\n"
            + "constraint float_lin_le([1.0,1.0],[x,y[1]],2.0);\n"
            + "constraint float_le(-2.0,x);\n"
            + "constraint float_le(x,2.0);\n"
            + "constraint int_le(k,3);\n"
            + "solve maximize k;\n";
    String out = run(model, "-p", "2", "--lcg", "off")[0];
    assertTrue(out.contains("%% -p ignored: the model has float variables"), out);
    assertTrue(out.contains("k = 3;"), out);
  }

  /**
   * With -debug the search keeps the fail statistics as its consistency listener, which drops child
   * listeners: a credit search set below it got no consistency call, so it lost its depth (an array
   * index of -2) or, counting from no node, explored no right branch and found no solution. Here x
   * = 1 fails at once and its credits go to x = 2.
   */
  @Test
  void aCreditSearchUnderDebugSeesEveryNode() throws IOException {
    String model =
        """
        var 1..3: x :: output_var;
        var 1..2: y :: output_var;
        constraint int_lin_ne([1,1],[x,y],2);
        constraint int_lin_ne([1,1],[x,y],3);
        solve :: int_search([x,y],input_order,indomain_min,credit(4,bbs(0))) satisfy;
        """;
    for (String debug : new String[] {"-s", "-debug"}) {
      String[] out = run(model, "--lcg", "off", debug);
      assertTrue(out[0].contains("x = 2;\ny = 2;\n----------"), debug + ": " + out[0] + out[1]);
    }
  }

  /**
   * A credit search inside a sequence labels once for every solution of the searches before it,
   * each time with all its credits. When y is fixed at the root of its search (x = 1), no child
   * exit closed that root, so for x = 2 the next root was taken as its child and got half the
   * credits: x = 2, y = 2 was lost.
   */
  @Test
  void aCreditSubSearchStartsEachLabelingWithAllItsCredits() throws IOException {
    String model =
        """
        var 1..2: x :: output_var;
        var 1..2: y :: output_var;
        constraint int_lin_ne([1,1],[x,y],2);
        solve :: seq_search([int_search([x],input_order,indomain_min,complete),\
        int_search([y],input_order,indomain_min,credit(2,bbs(0)))]) satisfy;
        """;
    String[] out = run(model, "--lcg", "off", "-a");
    assertTrue(
        out[0].contains(
            "x = 1;\ny = 2;\n----------\nx = 2;\ny = 1;\n----------\nx = 2;\ny = 2;\n----------"),
        out[0] + out[1]);
  }

  @Test
  void annotationNumbersOfTheOtherLiteralTypeKeepTheirValue() throws IOException {
    // an int literal where the annotation takes a float (restart_geometric(2, 1)) or a float
    // literal where it takes an int (lds(2.0)) was read as 0: every restart run was cut after one
    // failure and the optimum was never proved, lds(2.0) searched without discrepancies
    String model =
        """
        array [1..6] of var 1..6: x :: output_array([1..6]);
        var -100..100: c :: output_var;
        constraint int_ne(x[1], x[2]);
        constraint int_ne(x[1], x[3]);
        constraint int_ne(x[2], x[3]);
        constraint int_ne(x[3], x[4]);
        constraint int_ne(x[4], x[5]);
        constraint int_ne(x[5], x[6]);
        constraint int_ne(x[4], x[6]);
        constraint int_ne(x[1], x[6]);
        constraint int_lin_eq([-3,2,-1,4,-2,1,-1],[x[1],x[2],x[3],x[4],x[5],x[6],c],0);
        solve :: int_search(x,input_order,indomain_min,complete) :: %s minimize c;
        """;
    for (String restart :
        List.of(
            "restart_geometric(2,1)",
            "restart_geometric(2.0,1.0)",
            "restart_luby(1.0)",
            "restart_linear(2.0)")) {
      List<String> lines = run(model.formatted(restart), "-t", "5000")[0].lines().toList();
      assertTrue(lines.contains("c = -27;"), restart + ":\n" + lines);
      assertTrue(lines.contains("=========="), restart + ":\n" + lines);
    }

    String lds =
        """
        array [1..3] of var 1..3: x :: output_array([1..3]);
        solve :: int_search(x, input_order, indomain_min, lds(%s)) satisfy;
        """;
    assertEquals(run(lds.formatted("2"), "-a")[0], run(lds.formatted("2.0"), "-a")[0]);

    String floats =
        """
        var 0.0..10.0: x :: output_var;
        var 0.0..10.0: y :: output_var;
        constraint float_lin_eq([1.0,1.0],[x,y],7.3);
        solve :: float_search([x,y], %s, input_order, indomain_split, complete) satisfy;
        """;
    assertEquals(run(floats.formatted("1.0"))[0], run(floats.formatted("1"))[0]);

    String[] rejected = run(lds.formatted("1.5"), "-a");
    assertTrue(rejected[1].contains("an integer is expected in search annotation"), rejected[1]);
    assertEquals(1, lastStatus);
  }

  @Test
  void prioritySearchUnderConstantRestartsEnds() throws IOException {
    // A priority search said that each run found a solution once one run had found one, since it
    // counted the solutions of all its labelings, so the restart search never saw that the runs
    // repeated the same cut and restarted forever at cost -11 (the optimum is -22).
    String model =
        """
        var {0,1,2,3}: x0 :: output_var;
        var {0,1,3}: x1 :: output_var;
        var {1,2,3}: x2 :: output_var;
        var {0,2,3}: x3 :: output_var;
        var {0,1,2,3}: x4 :: output_var;
        var {0,2}: x5 :: output_var;
        var -23..-1: obj :: output_var;
        constraint int_ne(x5,x0);
        constraint int_ne(x0,x3);
        constraint int_ne(x4,x2);
        constraint int_le(x1,x0);
        constraint int_le(x2,x4);
        constraint int_lin_eq([-3,-3,-1,0,0,-1,-1],[x0,x1,x2,x3,x4,x5,obj],0);
        solve :: priority_search([x3,x4,x0],[int_search([x5,x3],input_order,indomain_split,complete),\
        int_search([x0,x2,x4],input_order,indomain_min,complete),\
        int_search([x1],first_fail,indomain_reverse_split,complete)],input_order,complete)\
         :: restart_constant(1) minimize obj;
        """;
    String out = run(model, "--lcg", "off", "-t", "10000")[0];
    assertTrue(out.contains("obj = -22;"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void aPrioritySearchNestedInAnotherLetsTheOuterSolutionLimitStopTheSearch() throws IOException {
    // The nested priority search caught the solution limit of the outer one, which the first
    // solution reached in its last sub-search, and the search went on with that sub-search marked
    // as visited: the outer search then took a node with x0 open for a solution and threw
    // "Variable is not grounded in the solution".
    String model =
        """
        var {0,1,2,3}: x0 :: output_var;
        var {0,1,2,3}: x1 :: output_var;
        var {0,1,2,3}: x2 :: output_var;
        var {0,1,2,3}: x3 :: output_var;
        var {0,1,2,3}: x4 :: output_var;
        var -12..9: obj :: output_var;
        constraint int_ne(x0,x1);
        constraint int_ne(x0,x3);
        constraint int_ne(x2,x4);
        constraint int_ne(x3,x4);
        constraint int_le(x3,x1);
        constraint int_lin_eq([2,1,-3,-1,0,-1],[x0,x1,x2,x3,x4,obj],0);
        solve :: priority_search([x0,x2,x1],[int_search([x1,x3],input_order,indomain_max,complete),\
        priority_search([x2,x4],[int_search([x2],input_order,indomain_min,complete),\
        int_search([x4],input_order,indomain_min,complete)],input_order,complete),\
        int_search([x0],input_order,indomain_min,complete)],input_order,complete) satisfy;
        """;
    String out = run(model, "--lcg", "off")[0];
    assertEquals("x0 = 0;\nx1 = 3;\nx2 = 0;\nx3 = 3;\nx4 = 1;\nobj = 0;\n----------\n", out);
    String three = run(model, "--lcg", "off", "-n", "3")[0];
    assertEquals(3, three.split("----------", -1).length - 1, three);
    assertTrue(three.contains("x0 = 2;"), three);
  }

  @Test
  void fixedSearchFirstUnderPrioritySearchStopsAtItsSlice() throws IOException {
    // The slice of the annotation's search that runs before LCG (fixedSearchFirst, 25 ms at -t 5 s)
    // set its time-out on the priority search and its child searches only, not on the searches it
    // chooses from, so the slice ran to the time-out with a poor solution (1547) and LCG never ran;
    // LCG proves the optimum 6930 at once.
    StringBuilder model = new StringBuilder();
    StringBuilder vars = new StringBuilder();
    StringBuilder volumes = new StringBuilder();
    StringBuilder weights = new StringBuilder();
    int volume = 0;
    for (int i = 0; i < 50; i++) {
      model.append("var 0..3: c").append(i).append(";\n");
      String sep = i == 0 ? "" : ",";
      vars.append(sep).append('c').append(i);
      volumes.append(sep).append(10 + i * 53 % 90);
      weights.append(sep).append(10 + i * 37 % 90);
      volume += 10 + i * 53 % 90;
    }
    String[] c = vars.toString().split(",");
    String first = String.join(",", Arrays.copyOfRange(c, 0, 25));
    String second = String.join(",", Arrays.copyOfRange(c, 25, 50));
    model
        .append("var 0..1: p1;\nvar 0..1: p2;\nvar 0..100000: obj :: output_var;\n")
        .append("constraint int_lin_le([%s],[%s],%d);\n".formatted(volumes, vars, volume * 3 / 2))
        .append("constraint int_lin_eq([%s,-1],[%s,obj],0);\n".formatted(weights, vars))
        .append(
            "solve :: priority_search([p1,p2],[int_search([p1,%s],input_order,indomain_min,complete),"
                .formatted(first))
        .append(
            "int_search([p2,%s],input_order,indomain_min,complete)],input_order,complete) maximize obj;\n"
                .formatted(second));
    String out = run(model.toString(), "--lcg", "on", "-t", "5000")[0];
    assertTrue(out.endsWith("obj = 6930;\n----------\n==========\n"), out);
  }

  @Test
  void debugPrintsAPrioritySearchInInputOrder() throws IOException {
    // -debug prints the search, and PrioritySearch.toString threw a NullPointerException for the
    // comparator of input_order, which is null.
    String fzn =
        """
        var 1..2: a:: output_var;
        var 1..2: b:: output_var;
        solve :: priority_search([a,b],[int_search([a],input_order,indomain_min,complete),\
        int_search([b],input_order,indomain_max,complete)],input_order,complete) satisfy;
        """;
    String out = run(fzn, "--lcg", "off", "-debug")[0];
    assertTrue(out.contains("PrioritySearch(") && out.contains("a = 1;\nb = 2;\n----------"), out);
  }

  @Test
  void restartLimitsThatNeverGrowEnd() {
    // only restart_constant grew its limit when a run repeated the last one: restart_geometric
    // with a base of at most 1, restart_luby(0), restart_linear(0) and --restart-base 1 kept a
    // limit that the same fixed search hit at the same node in every run, and restarted for ever
    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i < 7; i++) {
      fzn.append("var 1..6: x").append(i).append(" :: output_var;\n");
    }
    fzn.append("array [1..7] of var int: x = [x0,x1,x2,x3,x4,x5,x6];\n");
    for (int i = 0; i < 7; i++) {
      for (int j = i + 1; j < 7; j++) {
        fzn.append("constraint int_ne(x").append(i).append(",x").append(j).append(");\n");
      }
    }
    String model =
        fzn + "solve :: int_search(x,input_order,indomain_min,complete) :: %s satisfy;\n";
    // the disequalities would become an all-different, which proves at once that the pigeons do
    // not fit
    System.setProperty("org.jacop.fz.alldifferent", "false");
    try {
      for (String restart :
          List.of(
              "restart_geometric(1.0,2)",
              "restart_geometric(0.5,8)",
              "restart_luby(0)",
              "restart_linear(0)")) {
        String out =
            assertTimeoutPreemptively(
                Duration.ofSeconds(30),
                () -> run(model.formatted(restart), "--lcg", "off", "-t", "5000"))[0];
        assertTrue(out.contains("=====UNSATISFIABLE====="), restart + ": " + out);
      }
      String out =
          assertTimeoutPreemptively(
              Duration.ofSeconds(30),
              () ->
                  run(
                      fzn + "solve :: int_search(x,input_order,indomain_min,complete) satisfy;\n",
                      "--lcg",
                      "off",
                      "-t",
                      "5000",
                      "--restart",
                      "geometric",
                      "--restart-base",
                      "1",
                      "--restart-scale",
                      "2"))[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    } finally {
      System.clearProperty("org.jacop.fz.alldifferent");
    }
  }

  @Test
  void prioritySearchOverFloatSearchesKeepsTheirPrecisions() throws IOException {
    // the priority search recorded its solution at the precision of its last float search
    // (0.000001), below which x, split by its own search only down to 0.1, was no longer
    // singleton: "Variable is not grounded in the solution"; and a sub-search left its precision
    // in force for the one it ran under, so x of the 0.001 search was split only down to the 0.3
    // of y after the first solutions
    String model =
        """
        var 0.0..1.0: x :: output_var;
        var 0.0..1.0: y :: output_var;
        var 1..2: p1;
        var 1..2: p2;
        var -10.0..10.0: obj :: output_var;
        constraint float_lin_le([1.0,1.0],[x,y],1.5);
        constraint float_lin_le([-1.0,-1.0],[x,y],-0.7);
        constraint float_lin_eq([1.0,-3.0,-1.0],[x,y,obj],0.0);
        solve :: %s %s;
        """;
    String priority =
        "priority_search([p1,p2],[float_search([x],%s,input_order,indomain_split,complete),"
            + "float_search([y],%s,input_order,indomain_split,complete)],input_order,complete)";
    String seq =
        "seq_search([float_search([x],%s,input_order,indomain_split,complete),"
            + "float_search([y],%s,input_order,indomain_split,complete)])";
    String out =
        run(model.formatted(priority.formatted("0.1", "0.000001"), "minimize obj"), "--lcg", "off")[
            0];
    assertTrue(out.contains("----------\n=========="), out);
    String noCost = model.replace("var -10.0..10.0: obj :: output_var;\n", "");
    noCost = noCost.replace("constraint float_lin_eq([1.0,-3.0,-1.0],[x,y,obj],0.0);\n", "");
    String first =
        run(
            noCost.formatted(priority.formatted("0.001", "0.3"), "satisfy"),
            "--lcg",
            "off",
            "-n",
            "8")[0];
    String reference =
        run(noCost.formatted(seq.formatted("0.001", "0.3"), "satisfy"), "--lcg", "off", "-n", "8")[
            0];
    assertEquals(reference, first);
  }

  @Test
  void prioritySearchWithLdsOfItsOwnIsComplete() throws IOException {
    // SearchItem warned that the lds or credit of a priority_search is not recognized and that
    // complete is used, but Solve then hung an Lds on the priority search, which never calls it,
    // and took the complete search for an incomplete one: =====UNKNOWN===== for unsatisfiable
    // pigeons and no ========== after the optimum
    StringBuilder fzn = new StringBuilder("var 1..2: p;\n");
    for (int i = 0; i < 5; i++) {
      fzn.append("var 1..4: x").append(i).append(" :: output_var;\n");
    }
    fzn.append("var 0..20: c :: output_var;\n");
    fzn.append("array [1..5] of var int: x = [x0,x1,x2,x3,x4];\n");
    String header = fzn.toString();
    for (int i = 0; i < 5; i++) {
      for (int j = i + 1; j < 5; j++) {
        fzn.append("constraint int_ne(x").append(i).append(",x").append(j).append(");\n");
      }
    }
    String search =
        "priority_search([p],[int_search(x,input_order,indomain_min,complete)],input_order,%s)";
    // the disequalities would become an all-different, which proves at once that the pigeons do
    // not fit
    System.setProperty("org.jacop.fz.alldifferent", "false");
    try {
      for (String exploration : List.of("complete", "lds(1)", "credit(3,bbs(1))")) {
        String out =
            run(
                fzn + "solve :: " + search.formatted(exploration) + " satisfy;\n",
                "--lcg",
                "off",
                "--presolve",
                "off",
                "--symmetry",
                "off",
                "--lp",
                "off")[0];
        assertTrue(out.contains("=====UNSATISFIABLE====="), exploration + ": " + out);
      }
    } finally {
      System.clearProperty("org.jacop.fz.alldifferent");
    }
    String optimum =
        header
            + "constraint int_lin_eq([1,1,1,1,1,-1],[x0,x1,x2,x3,x4,c],0);\n"
            + "solve :: "
            + search.formatted("lds(1)")
            + " minimize c;\n";
    String out = run(optimum, "--lcg", "off")[0];
    assertTrue(out.contains("c = 5;\n----------\n=========="), out);
  }

  /**
   * restart_none, which has no arguments, is read as an identifier: it was warned about as the
   * ignored annotation "$expr", and alone as the solve annotation a second time as not supported,
   * though no restarts is what the search without it does.
   */
  @Test
  void restartNoneIsNoIgnoredAnnotation() throws IOException {
    String[] annotations = {
      "restart_none",
      "int_search([x],input_order,indomain_max,complete) :: restart_none",
      "seq_search([restart_none, int_search([x],input_order,indomain_max,complete)])"
    };
    for (int i = 0; i < annotations.length; i++) {
      String model = "var 1..3: x :: output_var;\nsolve :: " + annotations[i] + " maximize x;\n";
      String[] outErr = run(model, "--lcg", "off");
      assertFalse(outErr[0].contains("Warning"), annotations[i] + ": " + outErr[0]);
      assertFalse(outErr[1].contains("Warning"), annotations[i] + ": " + outErr[1]);
      assertTrue(outErr[0].contains("x = 3;\n----------\n=========="), outErr[0]);
    }
  }

  /**
   * A FlatZinc comment ends at a carriage return as well as at a line feed, but the portfolio found
   * the end of a comment at a line feed only. In a file with carriage returns alone, a comment
   * between var and float hid the float variables, and the threads, sharing the static float
   * precision, printed k = 9 as optimal (k = 8 in one thread); and a comment before the solve item
   * hid that the model is a satisfaction, of which -a printed one solution and no ==========.
   */
  @Test
  void portfolioEndsACommentAtACarriageReturn() throws IOException {
    String floats =
        "var % c\n-10e-1..3e0: x0 :: output_var;\n"
            + "var % c\n-10e-1..2e0: x1 :: output_var;\n"
            + "var % c\n-10e-1..10e-1: x2 :: output_var;\n"
            + "var % c\n-2e0..2e0: x3 :: output_var;\n"
            + "var 0..30: k :: output_var;\n"
            + "var % c\n0e0..300e-1: fk;\n"
            + "var % c\nfloat: t;\n"
            + "constraint int2float(k, fk);\n"
            + "constraint float_lin_le([2.0,1.0],[x1,x0],2.88);\n"
            + "constraint float_lin_le([1.0,0.5,0.5,3.0],[x1,x2,x3,x0],-0.14);\n"
            + "constraint float_lin_le([0.5,2.0,3.0,3.0],[x2,x1,x3,x0],2.14);\n"
            + "constraint float_lin_le([1.0,-6.0,-6.0,-6.0],[fk,x0,x3,x1],0.0);\n"
            + "constraint float_times(x2,x0,t);\n"
            + "constraint float_le(t,0.48);\n"
            + "solve :: seq_search([int_search([k],input_order,indomain_max,complete),"
            + " float_search([x2], 0.001, input_order, indomain_reverse_split, complete),"
            + " float_search([x3], 0.1, input_order, indomain_split, complete),"
            + " float_search([x1], 1.0e-7, input_order, indomain_split, complete),"
            + " float_search([x0], 0.001, input_order, indomain_split, complete)]) maximize k;\n";
    String out = run(floats.replace('\n', '\r'), "-p", "2", "--lcg", "off")[0];
    assertTrue(out.contains("%% -p ignored: the model has float variables"), out);
    assertTrue(out.contains("k = 8;"), out);
    assertTrue(out.contains("=========="), out);

    String satisfaction =
        "% a comment\rvar 1..3: x :: output_var;\rvar 1..3: y :: output_var;\r"
            + "constraint int_lt(x,y);\rsolve satisfy;\r";
    out = run(satisfaction, "-a", "-p", "2", "--lcg", "off")[0];
    assertEquals(3, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("=========="), out);
  }

  // the portfolio read a % in a string literal of the solve item as the start of a comment, took
  // the satisfaction model for an optimisation and printed its first solution only under -a
  @Test
  void portfolioReadsAPercentInAStringAsPartOfTheString() throws IOException {
    String model =
        "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\n"
            + "constraint int_lt(x,y);\nsolve :: mzn_note(\"50%\") satisfy;\n";
    String out = run(model, "-a", "-p", "2", "--lcg", "off")[0];
    assertEquals(3, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("=========="), out);

    String oneLine =
        "var 1..3: x :: output_var; var 1..3: y :: output_var;"
            + " constraint int_lt(x,y) :: mzn_note(\"%\"); solve satisfy;\n";
    out = run(oneLine, "-a", "-p", "2", "--lcg", "off")[0];
    assertEquals(3, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void restartGeometricWithBaseJustAboveOneEnds() {
    // the limit of restart_geometric(1.000001, 1) rounds to 1 for about 700000 runs; the calculator
    // counted as growing, so the restart search did not grow the limit of a repeated run and a
    // fixed
    // search repeated the same cut run until the time-out
    StringBuilder fzn = new StringBuilder();
    for (int i = 0; i < 7; i++) {
      fzn.append("var 1..6: x").append(i).append(" :: output_var;\n");
    }
    fzn.append("array [1..7] of var int: x = [x0,x1,x2,x3,x4,x5,x6];\n");
    for (int i = 0; i < 7; i++) {
      for (int j = i + 1; j < 7; j++) {
        fzn.append("constraint int_ne(x").append(i).append(",x").append(j).append(");\n");
      }
    }
    fzn.append(
        "solve :: int_search(x,input_order,indomain_min,complete)"
            + " :: restart_geometric(1.000001,1) satisfy;\n");
    System.setProperty("org.jacop.fz.alldifferent", "false");
    try {
      String out =
          assertTimeoutPreemptively(
              Duration.ofSeconds(30),
              () -> run(fzn.toString(), "--lcg", "off", "--symmetry", "off", "-t", "5000"))[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    } finally {
      System.clearProperty("org.jacop.fz.alldifferent");
    }
  }

  @Test
  void prioritySearchUnderAFloatObjectiveBisectsTheCost() {
    // the bound of the float bisection was set on the priority search, which never bounds the cost
    // itself: each solution improved on the last by one float, 127,000 solutions in 7 s ended at
    // obj = 8.6 against the optimum -17.5 that the same searches in a seq_search prove in 0.6 s
    String model =
        """
        var -3.0..2.0: x0 :: output_var;
        var 1.0..3.0: x1 :: output_var;
        var -4.0..2.0: x2 :: output_var;
        var 1..2: p1;
        var 1..2: p2;
        var -1000.0..1000.0: obj :: output_var;
        var -100.0..100.0: t;
        constraint float_lin_le([1.5,-2.0],[x0,x1],-0.56);
        constraint float_times(x2,x0,t);
        constraint float_lin_eq([2.0,0.5,2.0,-3.0,-1.0],[t,x0,x1,x2,obj],0.0);
        solve :: priority_search([p1,p2],[seq_search([\
        float_search([x0],0.0001,input_order,indomain_split,complete),\
        float_search([x2],0.0001,input_order,indomain_split,complete)]),\
        float_search([x1],0.0001,input_order,indomain_split,complete)],input_order,complete)\
         minimize obj;
        """;
    String out =
        assertTimeoutPreemptively(
            Duration.ofSeconds(30), () -> run(model, "--lcg", "off", "-t", "5000"))[0];
    assertTrue(out.contains("----------\n=========="), out);
    String[] objs = out.split("obj = ");
    double obj =
        Double.parseDouble(objs[objs.length - 1].substring(0, objs[objs.length - 1].indexOf(';')));
    assertEquals(-17.5, obj, 0.001, out);
  }

  // FlatzincLoader keeps the float settings its caller made, so a run in the same JVM must not
  // leave its own: after a float_search of precision 0.1, float_ne of 0.0 and 0.05 failed when
  // the loader read the model. A missing model file ended the JVM instead of the load.
  @Test
  void aModelLoadedAfterARunIsReadAtTheDefaultFloatSettings() throws Exception {
    run(
        """
        var 0.0..1.0: z :: output_var;
        solve :: float_search([z],0.1,input_order,indomain_split,complete) satisfy;
        """);
    Path fzn = tmp.resolve("loaded.fzn");
    Files.writeString(
        fzn,
        """
        var -1.0..1.0: x :: output_var;
        var -1.0..1.0: y :: output_var;
        constraint float_eq(x,0.0);
        constraint float_eq(y,0.05);
        constraint float_ne(x,y);
        solve satisfy;
        """,
        StandardCharsets.UTF_8);
    PrintStream originalOut = System.out;
    try (PrintStream quiet =
        new PrintStream(new ByteArrayOutputStream(), true, StandardCharsets.UTF_8)) {
      System.setOut(quiet);
      FlatzincLoader loader = new FlatzincLoader(new String[] {fzn.toString()});
      loader.load();
      DepthFirstSearch<Var> label = loader.getDfs();
      assertNotNull(label);
      label.setPrintInfo(false);
      assertTrue(label.labeling(loader.getStore(), loader.getSelectChoicePoint()));
      FlatzincLoader missing =
          new FlatzincLoader(new String[] {tmp.resolve("missing.fzn").toString()});
      assertThrows(IllegalArgumentException.class, missing::load);
    } finally {
      System.setOut(originalOut);
    }
  }

  // The portfolio keeps a float model in one thread, and took var for a float declaration only
  // with white space or a comment after it: var-10e-1..3e0, which the lexer reads as var and a
  // negative float, let the threads share the static float precision, and -p 2 printed k = 9 as
  // optimal where one thread proves k = 8.
  @Test
  void portfolioSeesAFloatDeclarationWithoutASpaceAfterVar() throws IOException {
    String floats =
        """
        var-10e-1..3e0: x0 :: output_var;
        var-10e-1..2e0: x1 :: output_var;
        var-10e-1..10e-1: x2 :: output_var;
        var-2e0..2e0: x3 :: output_var;
        var 0..30: k :: output_var;
        var-0e0..300e-1: fk;
        var-1e1..1e1: t;
        constraint int2float(k, fk);
        constraint float_lin_le([2.0,1.0],[x1,x0],2.88);
        constraint float_lin_le([1.0,0.5,0.5,3.0],[x1,x2,x3,x0],-0.14);
        constraint float_lin_le([0.5,2.0,3.0,3.0],[x2,x1,x3,x0],2.14);
        constraint float_lin_le([1.0,-6.0,-6.0,-6.0],[fk,x0,x3,x1],0.0);
        constraint float_times(x2,x0,t);
        constraint float_le(t,0.48);
        solve :: seq_search([int_search([k],input_order,indomain_max,complete),\
         float_search([x2], 0.001, input_order, indomain_reverse_split, complete),\
         float_search([x3], 0.1, input_order, indomain_split, complete),\
         float_search([x1], 1.0e-7, input_order, indomain_split, complete),\
         float_search([x0], 0.001, input_order, indomain_split, complete)]) maximize k;
        """;
    String out = run(floats, "-p", "2", "--lcg", "off")[0];
    assertTrue(out.contains("%% -p ignored: the model has float variables"), out);
    assertTrue(out.contains("k = 8;"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void aStringOptionWithoutItsValueDoesNotTakeTheModelFile() throws IOException {
    // -o model.fzn took the model file as the output file: the model was solved and then written
    // over by its solution; --proof model.fzn wrote model.fzn.opb/.pbp and the other string options
    // read the path as a setting, while a numeric option without its value is reported
    String model = "var 1..3: x :: output_var;\nconstraint int_le(2, x);\nsolve satisfy;\n";
    String[] options = {
      "-o",
      "--outputfile",
      "--proof",
      "--free-engine",
      "--free-config",
      "--default-search",
      "--lp",
      "--presolve",
      "--presolve-implied",
      "--symmetry",
      "--presolve-dual",
      "--components",
      "--presolve-level",
      "--presolve-probe"
    };
    for (String option : options) {
      Path fzn = tmp.resolve("swallowed.fzn");
      Files.writeString(fzn, model, StandardCharsets.UTF_8);
      ByteArrayOutputStream out = new ByteArrayOutputStream();
      PrintStream originalOut = System.out;
      PrintStream originalErr = System.err;
      int status;
      try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
        System.setOut(capture);
        System.setErr(capture);
        status = new Fz2jacop().callMain(new String[] {"-a", option, fzn.toString()});
      } finally {
        System.setOut(originalOut);
        System.setErr(originalErr);
      }
      String printed = out.toString(StandardCharsets.UTF_8);
      assertEquals(model, Files.readString(fzn, StandardCharsets.UTF_8), option);
      assertEquals(1, status, option + ": " + printed);
      assertTrue(
          printed.contains("%% Error: option " + option + ": no value before the file name " + fzn),
          option + ": " + printed);
      assertFalse(Files.exists(tmp.resolve("swallowed.fzn.opb")), option);
    }
  }

  @Test
  void floatRelaxationKeepsTheExactWeightOfARepeatedVariable() throws IOException {
    // the LP relaxation of a float objective added the weights of x in doubles (1 + 2^-60 - 1 = 0)
    // and dropped x from its row: c = 0 against c in 2..4, UNSATISFIABLE for a model with optimum 2
    String out =
        run(
            """
            var 2305843009213693952.0..4611686018427387904.0: x :: output_var;
            var -10.0..10.0: c :: output_var;
            var -10.0..10.0: y :: output_var;
            constraint float_lin_eq([1.0, 8.67361737988403547205962240695953369140625e-19, -1.0, \
            -1.0], [x, x, x, c], 0.0);
            constraint float_lin_le([1.0, 1.0], [c, y], 13.0);
            solve :: float_search([x, c, y], 0.001, input_order, indomain_split, complete) \
            minimize c;
            """)[
            0];
    assertFalse(out.contains("UNSATISFIABLE"), out);
    assertTrue(out.contains("=========="), out);
  }

  /**
   * The integer of a bool2int, an alias of its Boolean in no constraint, stays a variable of LCG's
   * branching, while an alias of an equality of integers is left out: taking the integers of
   * bool2int out changed LCG's activity branching on every model with bool2int (mqueens n11 with -f
   * made 1.6 times the conflicts and gave way to search without learning, 10 to 50 s instead of 5
   * to 10 s).
   */
  @Test
  void lcgKeepsTheIntegersOfBool2intAmongItsVariables() {
    Store store = new Store();
    BooleanVar b = new BooleanVar(store, "b");
    IntVar i = new IntVar(store, "i", 0, 1);
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar y = new IntVar(store, "y", 0, 10);
    Set<Var> kept = Collections.newSetFromMap(new IdentityHashMap<>());
    assertFalse(Solve.unusedAlias(i, b, kept));
    assertTrue(Solve.unusedAlias(y, x, kept));
    kept.add(y);
    assertFalse(Solve.unusedAlias(y, x, kept));
  }

  @Test
  void explanationCheckerSplitsAWideObjectiveInsteadOfOverflowingTheStack() throws IOException {
    // the checker labelled the copies of int_lin_eq one value at a time, one recursion per refuted
    // value of the 1.4e8 values of obj: StackOverflowError and UNKNOWN instead of the optimum -1
    String model =
        """
        var 1..5: v0 :: output_var;
        var 2..5: v1 :: output_var;
        var 1..5: v2 :: output_var;
        var 1..5: v3 :: output_var;
        var 2..5: v4 :: output_var;
        var {-2000000,3000000,7000000,23000000}: v5;
        var {4000000,12000000,22000000,27000000}: v6;
        var {-3000000,3000000,13000000,14000000,29000000}: v7;
        var {-5000000,6000000,13000000,27000000}: v8;
        var -34000005..102999999: obj :: output_var;
        constraint jacop_alldiff([v0,v1,v2,v3,v4]);
        constraint array_int_element(v0,[3000000,7000000,-2000000,7000000,23000000],v5);
        constraint array_int_element(v1,[0,12000000,22000000,27000000,4000000],v6);
        constraint array_int_element(v2,[29000000,14000000,13000000,-3000000,3000000],v7);
        constraint array_int_element(v4,[-1000000,6000000,13000000,-5000000,27000000],v8);
        constraint int_lin_le([1,1,2],[v3,v0,v1],12);
        constraint int_lin_le([-1,3,7],[v2,v3,v4],27);
        constraint int_lin_eq([2,1,-1,-1,1,-1],[v5,v6,v7,v3,v8,obj],0);
        solve  minimize obj;
        """;
    String check = System.getProperty("jacop.lcg.check");
    String symmetry = System.getProperty("jacop.symmetry");
    String[] out = new String[1];
    try {
      System.setProperty("jacop.lcg.check", "true");
      // the symmetry breaking of the build's test properties takes another path to the optimum
      System.clearProperty("jacop.symmetry");
      // the build runs tests with -Xss100m; java without -Xss gives a thread 1 MB
      Thread solver =
          new Thread(
              null,
              () -> {
                try {
                  out[0] = run(model, "--lcg", "on")[0];
                } catch (IOException e) {
                  throw new UncheckedIOException(e);
                }
              },
              "small-stack",
              1L << 20);
      solver.start();
      solver.join();
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new AssertionError(e);
    } finally {
      restoreProperty("jacop.lcg.check", check);
      restoreProperty("jacop.symmetry", symmetry);
    }
    assertTrue(
        out[0] != null && out[0].contains("obj = -1;") && out[0].contains("=========="), out[0]);
  }

  /**
   * x0 * x1 * x1 = -0.5 with x0 + x1 = 0.5 has the one root (-0.5, 1), where float_times shrank the
   * width only as one over the square root of the passes: the first propagation never ended, and
   * the run printed UNKNOWN at the time-out (ran forever without -t).
   */
  @Test
  void aSlowlyConvergingFloatProductIsSolvedQuickly() throws IOException {
    String model =
        """
        var -0.5219032488834527..-0.4511718587745797: x0 :: output_var;
        var -0.6913413159003383..2.581447438593339: x1 :: output_var;
        var float: t1;
        var float: t;
        var float: s;
        constraint float_times(x0, x1, t1);
        constraint float_times(t1, x1, t);
        constraint float_eq(t, -0.5);
        constraint float_plus(x0, x1, s);
        constraint float_eq(s, 0.5);
        solve satisfy;
        """;
    String[] out = run(model, "-t", "10000");
    assertTrue(out[0].contains("----------"), out[0] + out[1]);
  }

  /**
   * float_pow with a variable exponent is posted as exp(y * ln(x)) = z with y * ln(x) bounded by
   * 1e150, so 1e-100 ^ y = 0 for y in 1e149..2e149 (y * ln(x) about -2.3e151) was reported UNSAT.
   */
  @Test
  void floatPowerWithVariableExponentKeepsALogarithmProductBeyondTheFloatRange()
      throws IOException {
    String out =
        run(
            """
            var 1.0e-100..1.0e-100: x :: output_var;
            var 1.0e149..2.0e149: y :: output_var;
            var 0.0..1.0: z :: output_var;
            constraint float_pow(x, y, z);
            solve satisfy;
            """)[
            0];
    assertTrue(out.contains("----------"), out);
    Matcher z = Pattern.compile("z = ([^;]*);").matcher(out);
    assertTrue(z.find(), out);
    assertEquals(0.0, Double.parseDouble(z.group(1)), 1e-9, out);
  }

  @Test
  void prioritySearchStoppedAtItsSolutionGivesBackThePrecisionOfItsMaster() throws IOException {
    // the priority search stops at its first solution with an exception that unwound its float
    // search without the exit listener, so the precision 0.000001 stayed in force; the master
    // search, which split x only down to 0.1, then found x no longer singleton when it recorded
    // the solution: "Variable is not grounded in the solution"
    String out =
        run(
            """
            var 0.0..1.0: x :: output_var;
            var 0.0..1.0: y :: output_var;
            var 1..2: p1;
            constraint float_lin_le([1.0,1.0],[x,y],1.5);
            constraint float_lin_le([-1.0,-1.0],[x,y],-0.7);
            solve :: seq_search([float_search([x],0.1,input_order,indomain_split,complete),\
            priority_search([p1],[float_search([y],0.000001,input_order,indomain_split,complete)],\
            input_order,complete)]) satisfy;
            """,
            "--lcg",
            "off")[0];
    assertTrue(out.contains("----------"), out);
  }

  @Test
  void timeIndexedCumulativeKeepsATaskThatStartsAtIntegerMinValue() throws IOException {
    // the time-indexed cumulative posts end = start + duration, and XplusYeqZ shifted by -start,
    // which wraps for a start at Integer.MIN_VALUE: the constraint failed when it was posted
    String out =
        run(
            """
            var 1..3: b :: output_var;
            var 1..3: d :: output_var;
            constraint jacop_cumulative([-2147483648, -2147483647], [d, 1], [1, 1], b);
            solve minimize b;
            """,
            "--lcg",
            "on")[0];
    assertTrue(out.contains("b = 1;"), out);
  }

  @Test
  void timeIndexedCumulativeSkipsTheTimeBetweenFarApartTasks() {
    // the time-indexed cumulative under --lcg on walked every time point from the earliest start
    // to the latest end of all tasks, 2^32 of them here, although its tasks cover a few points
    String out =
        assertTimeoutPreemptively(
            Duration.ofSeconds(5),
            () ->
                run(
                    """
                    array[1..2] of var 0..5: s :: output_array([1..2]);
                    array[1..2] of var 1..2: d :: output_array([1..2]);
                    var 1..3: b :: output_var;
                    constraint jacop_cumulative([s[1], s[2], -2147483648, 2147483646],\
                     [d[1], d[2], 1, 1], [1, 1, 1, 1], b);
                    solve minimize b;
                    """,
                    "--lcg",
                    "on"))[0];
    assertTrue(out.contains("b = 1;"), out);
  }

  @Test
  void intPlusWithTheConstantIntegerMinValueFindsItsSolution() throws IOException {
    // XplusCeqZ shifted z by -c, which wraps for c = Integer.MIN_VALUE: x lost every value
    String out =
        run(
            """
            var 0..1000: x :: output_var;
            constraint int_plus(x, -2147483648, -2147483000);
            solve satisfy;
            """)[
            0];
    assertTrue(out.contains("x = 648;"), out);
  }

  @Test
  void linearRowOfUnitWeightsWithRightHandSideIntegerMinValueKeepsItsSign() throws IOException {
    // rows of unit weights are posted as sums with the right-hand side negated, and
    // -Integer.MIN_VALUE wraps to Integer.MIN_VALUE: -x0 - ... - x4 <= -2^31 became the sum
    // x0 + ... + x4 >= -2^31, which every tuple satisfies, and the equalities lost their solutions
    int m = 536870909;
    String vars =
        "var %d..%d: x0:: output_var;\nvar %d..%d: x1:: output_var;\nvar %d..%d: x2:: output_var;\n"
                .formatted(m - 1, m, m - 1, m, m - 1, m)
            + "var %d..%d: x3:: output_var;\nvar 10..17: x4:: output_var;\n".formatted(m - 1, m)
            + "var bool: b:: output_var;\n";
    int[] minusOnes = {-1, -1, -1, -1, -1};
    int[] oneMinusOne = {1, 1, 1, 1, -1};
    Object[][] rows = {
      {"int_lin_le", minusOnes}, {"int_lin_eq", minusOnes}, {"int_lin_ne", minusOnes},
      {"int_lin_eq", oneMinusOne}, {"int_lin_le_reif", minusOnes}, {"int_lin_eq_reif", minusOnes},
      {"int_lin_ne_reif", minusOnes}, {"int_lin_le_imp", minusOnes}, {"int_lin_eq_imp", minusOnes},
      {"int_lin_ne_imp", minusOnes}
    };
    long c = Integer.MIN_VALUE;
    for (Object[] row : rows) {
      String name = (String) row[0];
      int[] w = (int[]) row[1];
      String weights = Arrays.stream(w).mapToObj(String::valueOf).collect(Collectors.joining(","));
      String bArg = name.endsWith("_reif") || name.endsWith("_imp") ? ",b" : "";
      String model =
          vars
              + "constraint %s([%s],[x0,x1,x2,x3,x4],%d%s);\nsolve satisfy;\n"
                  .formatted(name, weights, c, bArg);
      Set<String> expected = new TreeSet<>();
      for (int t = 0; t < 16 * 8; t++) {
        int[] x = {
          m - 1 + (t & 1),
          m - 1 + (t >> 1 & 1),
          m - 1 + (t >> 2 & 1),
          m - 1 + (t >> 3 & 1),
          10 + (t >> 4)
        };
        long sum = 0;
        for (int i = 0; i < 5; i++) {
          sum += (long) w[i] * x[i];
        }
        boolean holds =
            name.startsWith("int_lin_le")
                ? sum <= c
                : name.startsWith("int_lin_eq") ? sum == c : sum != c;
        for (boolean b : new boolean[] {false, true}) {
          boolean ok =
              name.endsWith("_reif") ? b == holds : name.endsWith("_imp") ? !b || holds : holds;
          if (ok) {
            expected.add(
                "b = %s; x0 = %d; x1 = %d; x2 = %d; x3 = %d; x4 = %d;"
                    .formatted(b, x[0], x[1], x[2], x[3], x[4]));
          }
        }
      }
      Set<String> found = new TreeSet<>(solveAll(model));
      found.removeIf(s -> s.startsWith("====="));
      assertEquals(expected, found, model);
    }
  }

  @Test
  void linearRowWithConstantBeyondIntegerRangeFoldsItIntoTheRightHandSide() throws IOException {
    // the two-variable forms added the bounds of the literal 2147483646 to those of x in int and
    // rejected the model as an overflow, although -x - 2147483646 = -2147483647 is x = 1
    long lit = 2147483646L;
    Object[][] rows = {
      {"int_lin_eq_reif", -2147483647L},
      {"int_lin_eq_imp", -2147483647L},
      {"int_lin_eq_imp", -1L},
      {"int_lin_le_reif", -2147483647L},
      {"int_lin_ne_reif", -2147483647L},
      {"int_lin_eq", -2147483647L},
      {"int_lin_le", -2147483647L},
      {"int_lin_ne", -2147483647L}
    };
    for (Object[] row : rows) {
      String name = (String) row[0];
      long c = (Long) row[1];
      boolean reif = name.endsWith("_reif") || name.endsWith("_imp");
      String model =
          "var -1..2: x:: output_var;\n"
              + (reif ? "var bool: b:: output_var;\n" : "")
              + "constraint %s([-1,-1],[x,%d],%d%s);\nsolve satisfy;\n"
                  .formatted(name, lit, c, reif ? ",b" : "");
      Set<String> expected = new TreeSet<>();
      for (int x = -1; x <= 2; x++) {
        long sum = -x - lit;
        boolean holds =
            name.startsWith("int_lin_le")
                ? sum <= c
                : name.startsWith("int_lin_eq") ? sum == c : sum != c;
        if (!reif) {
          if (holds) {
            expected.add("x = %d;".formatted(x));
          }
          continue;
        }
        for (boolean b : new boolean[] {false, true}) {
          if (name.endsWith("_reif") ? b == holds : !b || holds) {
            expected.add("b = %s; x = %d;".formatted(b, x));
          }
        }
      }
      assertEquals(expected, solveAll(model), model);
    }
  }

  @Test
  void ifThenElseWithoutElseBranchLeavesTheResultFreeWhenNoConditionHolds() throws IOException {
    // MiniZinc writes true as the last condition; without it, MiniZinc's decomposition leaves y
    // free when every condition is false. The two-branch forms enforced the second branch, the
    // int and bool forms asked for some selected branch, and three float branches were rejected
    String bs = "var bool: b1:: output_var;\nvar bool: b2:: output_var;\n";
    Set<String> ints = new TreeSet<>();
    for (int y = 5; y <= 6; y++) {
      ints.add("b1 = false; b2 = false; y = %d;".formatted(y));
    }
    assertEquals(
        ints,
        solveAll(
            bs
                + "var 0..6: y:: output_var;\nconstraint int_le(5, y);\n"
                + "constraint jacop_if_then_else_int([b1,b2],[1,2],y);\nsolve satisfy;\n"));
    assertEquals(
        Set.of("b1 = false; b2 = false; x1 = false; x2 = false;"),
        solveAll(
            bs
                + "var bool: x1:: output_var;\nvar bool: x2:: output_var;\n"
                + "constraint bool_clause([],[x1]);\nconstraint bool_clause([],[x2]);\n"
                + "constraint jacop_if_then_else_bool([b1,b2],[x1,x2],true);\nsolve satisfy;\n"));
    assertEquals(
        Set.of("b1 = false; b2 = false; y = 3..3;", "b1 = false; b2 = false; y = 2..3;"),
        solveAll(
            bs
                + "var set of 2..3: y:: output_var;\nconstraint set_in(3, y);\n"
                + "constraint jacop_if_then_else_set([b1,b2],[{1},{2}],y);\nsolve satisfy;\n"));
    for (String xs : new String[] {"[1.0,2.0]", "[1.0,2.0,3.0]"}) {
      String model =
          "var bool: b1;\nvar bool: b2;\nvar bool: b3;\nvar 0.0..9.0: y:: output_var;\n"
              + "constraint bool_clause([],[b1]);\nconstraint bool_clause([],[b2]);\n"
              + "constraint bool_clause([],[b3]);\nconstraint float_le(5.0, y);\n"
              + "constraint jacop_if_then_else_float([b1,b2%s],%s,y);\nsolve satisfy;\n"
                  .formatted(xs.length() > 9 ? ",b3" : "", xs);
      String out = run(model)[0];
      assertTrue(out.contains("y = 5.0"), model + out);
    }
  }

  @Test
  void coveringDominanceLeavesTheOutputsOfOnRestartBuiltInsFree() throws IOException {
    // u, the output of uniform_on_restart(0, 1), is in no constraint when covering dominance runs
    // at the root: dominated by y1, it was fixed to 0, and the run whose draw is 1 (seed 16)
    // failed at its root, reported as unsatisfiable; with u = 1 the optimum is y1 = 1, obj = 3
    String model =
        """
        var bool: y1:: output_var;
        var bool: y2:: output_var;
        var 0..1: u:: output_var;
        var 0..10: obj:: output_var:: is_defined_var;
        constraint jacop_on_restart_uniform_int(0,1,u);
        constraint bool_clause([y1,u],[]);
        constraint bool_clause([y1,y2],[]);
        constraint int_lin_eq([1,2,3,-1],[y1,u,y2,obj],0):: defines_var(obj);
        solve minimize obj;
        """;
    String min = System.setProperty("org.jacop.fz.coveringDominance.min", "1");
    try {
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "-r", "16", "--lcg", lcg)[0];
        assertTrue(out.contains("u = 1;\nobj = 3;"), out);
        assertTrue(out.contains("=========="), out);
      }
    } finally {
      restoreProperty("org.jacop.fz.coveringDominance.min", min);
    }
  }

  @Test
  void floatRestartSearchKeepsItsCostBoundWithAMinimalReduction() throws IOException {
    // with org.jacop.floats.minReduction the cost bound of a restart search, a PlteqC run once
    // when it is imposed, removed less than the ratio of the cost's width and was skipped: the
    // runs printed solutions that were no better than the last (from the 4005th on)
    String model =
        """
        var 0.0..1000.0: x:: output_var;
        var 0.0..1000.0: y:: output_var;
        constraint float_lin_le([-1.0,1.0],[x,y],-3.0);
        constraint float_le(500.0, y);
        solve :: restart_constant(50)
            :: float_search([x,y], 0.001, input_order, indomain_reverse_split, complete)
            minimize x;
        """;
    double ratio = FloatDomain.minReduction();
    FloatDomain.setMinReduction(0.1);
    try {
      String out = run(model, "-a", "-n", "5000")[0];
      Matcher m = Pattern.compile("x = ([0-9.]+);").matcher(out);
      double last = Double.POSITIVE_INFINITY;
      int solutions = 0;
      while (m.find()) {
        double x = Double.parseDouble(m.group(1));
        assertTrue(x < last, "solution " + solutions + ": " + x + " after " + last);
        last = x;
        solutions++;
      }
      assertEquals(5000, solutions);
    } finally {
      FloatDomain.setMinReduction(ratio);
    }
  }

  @Test
  void printedAliasThatPresolveLeavesFreeIsFixedByLazyClauseGeneration() throws IOException {
    // presolve merges the alias b of a with a and the dual reduction fixes c, so the merged
    // variable is in no constraint: it was taken for an unprinted alias, which LCG never branches
    // on, and the solution printed the domains a::{4..5} and b::{4..5}
    String fzn =
        """
        var 4..7: a :: output_var;
        var 4..7: b :: output_var;
        var 1..5: c :: output_var;
        constraint int_eq(a, b);
        constraint int_le(b, c);
        solve satisfy;
        """;
    String out = run(fzn, "--lcg", "on", "--presolve", "on")[0];
    assertTrue(out.matches("(?s)a = ([45]);\nb = \\1;\nc = 5;\n----------\n.*"), out);
  }

  @Test
  void dominanceNogoodsSkipAViewAndItsBase() throws IOException {
    // presolve makes k1_x9 an affine view of k1_x7, and the dominance nogoods of the pair were
    // posted as a table over a view and its base, which HybridTable rejects as a repeated variable
    String fzn =
        """
        predicate jacop_count_values(array[int] of var int: x, array[int] of int: cover, \
        array[int] of var int: counter);
        var -1..3: k0_x0;
        var -1..0: k0_x1 :: output_var;
        var 0..2: k0_x2;
        var 0..2: k0_x3;
        var 0..4: k1_x4 :: output_var;
        var 0..4: k1_x5 :: output_var;
        var 0..4: k1_x6;
        var {2,3,5,6,7}: k1_x7 :: output_var;
        var 0..4: k1_x8 :: output_var;
        var 0..5: k1_x9;
        var bool: u_b14 :: output_var;
        var -6..14: u_x15 :: output_var;
        constraint jacop_count_values([k0_x1,k0_x0],[1,0],[k0_x2,k0_x3]);
        constraint int_lin_eq([-1,1],[k1_x9,k1_x6],0);
        constraint int_lin_eq([1,1,1],[k1_x7,k1_x8,k1_x9],5);
        constraint int_eq_reif(k1_x7,5,u_b14);
        constraint int_lin_eq([2,-1,1,1,-1,-1],[k1_x4,k1_x5,k1_x6,k0_x2,k0_x3,u_x15],0);
        solve maximize u_x15;
        """;
    String out = run(fzn, "--presolve", "on", "--lcg", "off")[0];
    assertTrue(out.contains("u_x15 = 12;\n----------\n==========\n"), out);
  }

  @Test
  void valuePrecedeChainWithRepeatedValuesIsThePairwiseDecomposition() throws IOException {
    // MiniZinc's decomposition is value_precede(c[i - 1], c[i], x) for each i and accepts repeated
    // values; the front end rejected them as an error
    for (int[] c : new int[][] {{1, 2, 1}, {0, 0}, {2, 1, 2}, {0, 1, 1}}) {
      Set<String> expected = new TreeSet<>();
      for (int t = 0; t < 27; t++) {
        int[] x = {t / 9, t / 3 % 3, t % 3};
        boolean ok = true;
        for (int i = 1; i < c.length; i++) {
          boolean seen = false;
          for (int v : x) {
            if (v == c[i] && !seen) {
              ok = false;
            }
            seen |= v == c[i - 1];
          }
        }
        if (ok) {
          expected.add("x1 = %d; x2 = %d; x3 = %d;".formatted(x[0], x[1], x[2]));
        }
      }
      String chain = Arrays.toString(c).replace(" ", "");
      String model =
          "var 0..2: x1:: output_var;\nvar 0..2: x2:: output_var;\nvar 0..2: x3:: output_var;\n"
              + "constraint jacop_value_precede_chain_int(%s,[x1,x2,x3,x1]);\nsolve satisfy;\n"
                  .formatted(chain);
      assertEquals(expected, solveAll(model), chain);
      assertEquals(expected, new TreeSet<>(solveAllInOrder(model, "--lcg", "on")), chain);
    }
  }

  @Test
  void occurrenceCountingDetectorsKeepAnObjectiveTheyWouldDrop() throws IOException {
    // the counts of the absolute difference and min-of-sums detectors read the arguments of the
    // solve item but not its objective, so a = |x - y| and z = x + y, used by no other constraint,
    // were dropped with their definition and the first solution was reported optimal
    String abs =
        """
        var 0..5: x :: output_var;
        var 0..5: y :: output_var;
        var -5..5: t :: var_is_introduced :: is_defined_var;
        var 0..5: a :: var_is_introduced :: is_defined_var;
        constraint int_lin_eq([1,-1,-1],[x,y,t],0) :: defines_var(t);
        constraint int_abs(t,a) :: defines_var(a);
        constraint int_lin_eq([1,1],[x,y],3);
        solve minimize a;
        """;
    String out = run(abs)[0];
    assertTrue(out.matches("(?s).*x = [12];\ny = [12];\n----------\n==========\n"), out);
    String minOfSums =
        """
        var 0..5: x :: output_var;
        var 0..5: y :: output_var;
        var 0..9: w;
        var 0..10: z :: var_is_introduced :: is_defined_var;
        var 0..10: m;
        constraint int_lin_eq([1,1,-1],[x,y,z],0) :: defines_var(z);
        constraint int_min(z,w,m);
        constraint int_lin_eq([1,-1],[x,y],1);
        constraint int_le(m, 4);
        solve maximize z;
        """;
    out = run(minOfSums)[0];
    assertTrue(out.endsWith("x = 5;\ny = 4;\n----------\n==========\n"), out);
  }

  @Test
  void presolveKeepsAnObjectiveThatIsAnElementOfAnIntegerArray() throws IOException {
    // the frozen variables of presolve read the objective oa[2] as an element of a float array
    // too, and the lookup of a float array named oa failed: the model ended in an error
    String model =
        """
        var 0..5: x :: output_var;
        var 0..5: y :: output_var;
        array [1..2] of var int: oa = [x, y];
        constraint int_lin_le([1,1],[x,y],7);
        solve maximize oa[2];
        """;
    for (String[] options :
        new String[][] {{}, {"--presolve", "on"}, {"--presolve", "on", "--lcg", "on"}}) {
      String[] out = run(model, options);
      assertTrue(out[0].endsWith("y = 5;\n----------\n==========\n"), out[0] + out[1]);
    }
  }

  @Test
  void cumulativesLibraryKeepsEveryTaskOnAMachineOfTheBounds() throws IOException {
    // the upper bound branch of fzn_cumulatives posted one optional cumulative per machine of
    // bound, so a task whose machine could lie outside index_set(bound) was free there; the
    // standard decomposition reads bound[machine[i]] and Cumulatives restricts the machines
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file : List.of("fzn_cumulatives.mzn", "fzn_cumulatives_opt.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      assertTrue(
          text.contains(
              "lb_array(bound) >= 0 then\n"
                  + "    forall (i in index_set(machine)) (machine[i] in index_set(bound)) /\\\n"),
          file);
    }
    // the FlatZinc of cumulatives(s, [1, 1], [1, 1], m, upper_bound: [1, 1]) with m in 1..3: the
    // library's (machines restricted to 1..2) and the native sweep have the same 12 solutions
    String head = "var 0..1: s1 :: output_var;\nvar 0..1: s2 :: output_var;\n";
    String perMachine =
        head
            + "var 1..2: m1 :: output_var;\nvar 1..2: m2 :: output_var;\n"
            + "var bool: a1;\nvar bool: a2;\nvar bool: b1;\nvar bool: b2;\n"
            + "constraint int_eq_reif(m1,1,a1);\nconstraint int_eq_reif(m2,1,a2);\n"
            + "constraint int_eq_reif(m1,2,b1);\nconstraint int_eq_reif(m2,2,b2);\n"
            + "constraint jacop_cumulative_optional([s1,s2],[1,1],[1,1],1,[a1,a2]);\n"
            + "constraint jacop_cumulative_optional([s1,s2],[1,1],[1,1],1,[b1,b2]);\n"
            + "solve satisfy;\n";
    String sweep =
        head
            + "var 1..3: m1 :: output_var;\nvar 1..3: m2 :: output_var;\n"
            + "constraint jacop_cumulatives([s1,s2],[1,1],[1,1],[m1,m2],[1,1],true,1);\n"
            + "solve satisfy;\n";
    String expected = run(perMachine, "-a")[0];
    assertEquals(12, expected.split("----------", -1).length - 1, expected);
    assertEquals(expected, run(sweep, "-a")[0]);
  }

  @Test
  void searchAnnotationsWithoutExplorationExploreCompletely() throws IOException {
    // MiniZinc's int_search(x, select, choice) and float_search(x, prec, select, choice) mean the
    // complete exploration; the front end read the missing argument and stopped with an
    // ArrayIndexOutOfBoundsException
    String vars =
        """
        var 0..3: x :: output_var;
        var bool: b :: output_var;
        var 0.0..1.0: f :: output_var;
        var set of 1..2: s :: output_var;
        constraint float_lin_le([1.0],[f],0.5);
        """;
    String[][] searches = {
      {"int_search([x], input_order, indomain_max", ")"},
      {"bool_search([b], input_order, indomain_max", ")"},
      {"float_search([f], 0.1, input_order, indomain_reverse_split", ")"},
      {"set_search([s], input_order, indomain_max", ")"},
      {
        "priority_search([x], [int_search([x], input_order, indomain_max, complete)], input_order",
        ")"
      }
    };
    for (String[] search : searches) {
      String shortForm = vars + "solve :: " + search[0] + search[1] + " satisfy;\n";
      String longForm = vars + "solve :: " + search[0] + ", complete" + search[1] + " satisfy;\n";
      String[] out = run(shortForm);
      assertTrue(out[0].contains("----------"), search[0] + "\n" + out[0] + out[1]);
      assertEquals(run(longForm)[0], out[0], search[0]);
    }
  }

  @Test
  void cumulativeOfUnitTasksKeepsAVariableLimitAtOne() throws IOException {
    // two or more tasks of length 1 and use 1 under a limit 0..1 were posted as Alldiff of the
    // starts alone, so the limit 0 stayed allowed: the optimum was b = 0 and -a gave each
    // placement twice; brute force: 4 * 3 = 12 placements, all with b = 1
    String model =
        """
        var 0..3: s1 :: output_var;
        var 0..3: s2 :: output_var;
        var 0..1: b :: output_var;
        constraint jacop_cumulative([s1,s2],[1,1],[1,1],b);
        """;
    for (String lcg : new String[] {"off", "on"}) {
      String out = run(model + "solve satisfy;\n", "-a", "--lcg", lcg)[0];
      assertEquals(12, out.split("----------", -1).length - 1, out);
      assertFalse(out.contains("b = 0;"), out);
      String opt = run(model + "solve minimize b;\n", "--lcg", lcg)[0];
      assertTrue(opt.contains("b = 1;\n----------\n=========="), opt);
    }
  }

  @Test
  void impliedCumulativeDisjunctionsKeepAZeroDurationTaskInsideAnother() throws IOException {
    // with fz_cumulative_use_disjunctions the pair (s1, s2), whose uses 2 + 2 exceed the limit 3,
    // got s1 + d1 <= s2 or s2 + 2 <= s1 although d1 = 0 lets task 1 sit inside task 2: 112
    // solutions instead of the 124 of the brute force
    String model =
        """
        var 0..3: s1 :: output_var;
        var 0..3: s2 :: output_var;
        var 0..3: s3 :: output_var;
        var 0..2: d1 :: output_var;
        constraint jacop_cumulative([s1,s2,s3],[d1,2,1],[2,2,1],3);
        solve satisfy;
        """;
    String old = System.getProperty("fz_cumulative_use_disjunctions");
    System.setProperty("fz_cumulative_use_disjunctions", "true");
    try {
      String out = run(model, "-a")[0];
      assertEquals(124, out.split("----------", -1).length - 1, out);
    } finally {
      restoreProperty("fz_cumulative_use_disjunctions", old);
    }
  }

  @Test
  void diffnKLibraryNumbersTheDimensionsOfGeostFromOne() throws IOException {
    // diffn_k with fixed sizes in k != 2 dimensions posts geost, whose dimensions are 1..k: with
    // box_posn over array[BOXES, 0..2] the arrays kept the dimensions 0..2, so geost's index
    // checks failed or its decomposition (a zero size) read x[o, 1..3] and lost dimension 0
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_diffn_k.mzn"),
            StandardCharsets.UTF_8);
    assertFalse(text.contains("array[BOXES, DIMS]"), text);
    assertEquals(3, text.split("= array2d\\(BOXES, 1\\.\\.k,", -1).length - 1, text);
    assertTrue(text.contains("geost(k, rect_size, rect_offset, shape, posn, kind)"), text);
  }

  @Test
  void lastSubtreeBoundIgnoresSubtreesThatAChildSearchCut() throws IOException {
    // lds(0) of the second search of seq_search cut x = 0, a = 1 (obj = 0) under the first value
    // of x; the master's last subtree x = 1 still reported its bound obj >= 1 as a bound of the
    // whole search, so --gap 70 stopped after obj = 3, (3 - 1) / 3 < 70 %, before obj = 2
    String model =
        """
        var 0..1: x :: output_var;
        var 0..1: a :: output_var;
        var 0..2: p1 :: output_var;
        var 0..2: p2 :: output_var;
        var 0..2: p3 :: output_var;
        var 0..3: obj :: output_var;
        var bool: ab; var bool: b; var bool: ob; var bool: c1; var bool: c2; var bool: c3;
        constraint int_ne(p1,p2); constraint int_ne(p1,p3); constraint int_ne(p2,p3);
        constraint int_le(x,obj);
        constraint int_eq_reif(a,1,ab); constraint int_eq_reif(obj,0,ob);
        constraint int_le_reif(p1,1,c1); constraint int_le_reif(p2,1,c2);
        constraint int_le_reif(p3,1,c3);
        constraint bool_clause([ab,b],[ob]);
        constraint bool_clause([c1],[b]); constraint bool_clause([c2],[b]);
        constraint bool_clause([c3],[b]);
        solve :: seq_search([int_search([x], input_order, indomain_min, complete),
          int_search([a,p1,p2,p3], input_order, indomain_min, lds(0)),
          int_search([obj], input_order, indomain_max, lds(0))]) minimize obj;
        """;
    String out = run(model, "-a", "--lcg", "off", "--gap", "70")[0];
    assertTrue(out.contains("obj = 2;"), out);
    assertFalse(out.contains("=========="), out);
  }

  @Test
  void inverseLibraryHoldsForEmptyArrays() throws IOException {
    // fzn_inverse and fzn_symmetric_all_different passed min(index_set(f)), which MiniZinc leaves
    // undefined for an empty array, so inverse([], []) and symmetric_all_different([]) made the
    // model unsatisfiable, while the standard decompositions (forall over the index sets) hold
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file : List.of("fzn_inverse.mzn", "fzn_symmetric_all_different.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      int guard = text.indexOf("if length(");
      assertTrue(guard >= 0 && guard < text.indexOf("min(index_set("), file + "\n" + text);
    }
  }

  @Test
  void circuitLibraryHoldsForAnEmptyArray() throws IOException {
    // fzn_circuit and fzn_subcircuit tested min(index_set(x)) = 1, which MiniZinc leaves undefined
    // for an empty x, so circuit([]) and subcircuit([]) made the model unsatisfiable, while the
    // standard library returns true for length(x) = 0
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file : List.of("fzn_circuit.mzn", "fzn_subcircuit.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      int guard = text.indexOf("if length(x) = 0 then\n    true\n  elseif");
      assertTrue(guard >= 0 && guard < text.indexOf("min(index_set("), file + "\n" + text);
    }
  }

  @Test
  void diffnLibraryHoldsForNoRectangle() throws IOException {
    // fzn_diffn and fzn_diffn_nonstrict took lb_array of the sizes, an evaluation error in
    // MiniZinc for an empty array, and the k-dimensional forms took lb_array or the minimum of an
    // empty index set, so diffn of no rectangle stopped the flattening or failed, while the
    // standard decompositions (forall over pairs) hold
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file : List.of("fzn_diffn.mzn", "fzn_diffn_nonstrict.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      int guard = text.indexOf("if length(x) = 0 then\n      true\n    elseif lb_array(dx)");
      assertTrue(guard >= 0 && guard < text.indexOf("lb_array(dx) >= 0"), file + "\n" + text);
    }
    for (String file : List.of("fzn_diffn_k.mzn", "fzn_diffn_nonstrict_k.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      int guard = text.indexOf("if card(BOXES) = 0 then\n       true\n     elseif card(DIMS) = 2");
      assertTrue(guard >= 0, file + "\n" + text);
    }
  }

  @Test
  void disjunctiveStrictLibraryHoldsForNoTask() throws IOException {
    // fzn_disjunctive_strict tested lb_array(d) > 0, an evaluation error in MiniZinc for an empty
    // array, so disjunctive_strict([], []) stopped the flattening, while the standard
    // decomposition (forall over pairs) holds
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_disjunctive_strict.mzn"),
            StandardCharsets.UTF_8);
    int guard = text.indexOf("if length(d) = 0 then\n           true\n        elseif");
    assertTrue(guard >= 0 && guard < text.indexOf("(lb_array(d) > 0)"), text);
  }

  @Test
  void linkSetToBooleansLibraryHoldsForNoBoolean() throws IOException {
    // fzn_link_set_to_booleans tested min(index_set(b)) < 0, which MiniZinc leaves undefined for
    // an empty b, so link_set_to_booleans(s, []) made the model unsatisfiable, while the standard
    // decomposition (forall over index_set(b)) holds
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_link_set_to_booleans.mzn"),
            StandardCharsets.UTF_8);
    int guard = text.indexOf("if length(b) = 0 then\n    true\n  elseif");
    assertTrue(guard >= 0 && guard < text.indexOf("min(index_set(b)) < 0"), text);
  }

  @Test
  void binPackingLibraryHoldsForNoItem() throws IOException {
    // fzn_bin_packing took lb_array(bin) (an evaluation error in MiniZinc for an empty array) and
    // fzn_bin_packing_capa and fzn_bin_packing_load the minimum of the index set of the bins
    // (undefined when there is no bin), so a packing with no item stopped the flattening or failed,
    // while the standard library holds with every load 0
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file :
        List.of("fzn_bin_packing.mzn", "fzn_bin_packing_capa.mzn", "fzn_bin_packing_load.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      int guard = text.indexOf("if length(bin) = 0 then");
      assertTrue(guard >= 0 && guard < text.lastIndexOf("jacop_bin_packing"), file + "\n" + text);
    }
    String load = Files.readString(lib.resolve("fzn_bin_packing_load.mzn"), StandardCharsets.UTF_8);
    assertTrue(load.contains("forall (b in index_set(load)) (load[b] = 0)"), load);
  }

  @Test
  void argSortLibraryHoldsForAnEmptyArray() throws IOException {
    // fzn_arg_sort_int declared its sorted copy over lb_array(x)..ub_array(x), an evaluation
    // error in MiniZinc for an empty x, so arg_sort([], []) stopped the flattening, while the
    // standard decomposition is all_different(p) and a forall over no pair
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_arg_sort_int.mzn"),
            StandardCharsets.UTF_8);
    int guard = text.indexOf("if length(x) = 0 then\n      all_different(p)\n    else");
    assertTrue(guard >= 0 && guard < text.indexOf("lb_array(x)"), text);
    assertTrue(text.contains("include \"all_different.mzn\";"), text);
  }

  @Test
  void regularNfaOverNoVariableAcceptsOnlyFromAFinalStartState() throws IOException {
    // gen_jacop_regular_nfa skipped the empty-word test that jacop_regular and jacop_regular_set
    // make, so an automaton over no variable accepted although its start state is not final
    String rejecting =
        """
        var 0..3: y :: output_var;
        constraint jacop_regular_nfa([],2,1..2,[{1},{2},{2},{2}],1,{2},1,1,2);
        solve satisfy;
        """;
    String accepting = rejecting.replace(",1,{2},1,1,2)", ",1,{1},1,1,2)");
    for (String[] options : new String[][] {{"-a", "--lcg", "off"}, {"-a", "--lcg", "on"}}) {
      String out = run(rejecting, options)[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), out);
      out = run(accepting, options)[0];
      assertEquals(4, out.split("----------", -1).length - 1, out);
    }
  }

  @Test
  void anIntParameterAsABoundOfASetLiteralKeepsItsValue() throws IOException {
    // the grammar accepts an identifier as a bound of lo..hi but kept 0 for it: 3..n was the
    // empty set and n..7 was 0..7
    String[][] cases = {
      {"constraint set_in(x, 3..n);\n", "3 4 5"},
      {"constraint set_in(x, n..7);\n", "5 6 7"},
      {"set of int: S = n..6;\nconstraint set_in(x, S);\n", "5 6"},
      {
        "var bool: b :: output_var;\nconstraint set_in_reif(x, n..7, b);\nconstraint bool_eq(b, true);\n",
        "5 6 7"
      }
    };
    for (String[] c : cases) {
      String model = "int: n = 5;\nvar 1..10: x :: output_var;\n" + c[0] + "solve satisfy;\n";
      String out = run(model, "-a")[0];
      StringBuilder xs = new StringBuilder();
      for (String line : out.split("\n")) {
        if (line.startsWith("x = ")) {
          xs.append(xs.isEmpty() ? "" : " ").append(line.substring(4, line.length() - 1));
        }
      }
      assertEquals(c[1], xs.toString(), model + out);
    }
  }

  @Test
  void anIntParameterAsAnArrayIndexNamesThatElement() throws IOException {
    // an index given by a parameter was taken 0-based while a literal index is 1-based: a[k] with
    // k = 1 was a[2]
    String model =
        """
        int: k = 1;
        array [1..2] of var 0..1: a :: output_array([1..2]);
        constraint int_eq(a[k], 1);
        constraint int_eq(a[2], 0);
        solve satisfy;
        """;
    String out = run(model, "-a")[0];
    assertTrue(out.contains("a = array1d(1..2, [1, 0]);"), out);
    assertEquals(1, out.split("----------", -1).length - 1, out);
  }

  @Test
  void floatEqAndNeReifAcceptAConstantBeyondTheIntRange() throws IOException {
    // PneqC and PeqC rejected a constant outside MIN_INT..MAX_INT, an int range applied to a
    // float, so float_ne_reif and float_eq_reif with an open b and c = 1e9 threw
    String[] posts = {
      "float_ne_reif(x, 1000000000.0, b)", "float_ne_reif(1000000000.0, x, b)",
      "float_eq_reif(x, 1000000000.0, b)", "float_eq_reif(1000000000.0, x, b)"
    };
    for (String post : posts) {
      for (String fixed : new String[] {"true", "false"}) {
        String model =
            "var 0.0..2000000000.0: x :: output_var;\n"
                + "var bool: b :: output_var;\n"
                + "constraint "
                + post
                + ";\n"
                + "constraint bool_eq(b, "
                + fixed
                + ");\n"
                + "solve satisfy;\n";
        String out = run(model)[0];
        assertFalse(out.contains("problem detected"), model + out);
        assertTrue(out.contains("b = " + fixed + ";"), model + out);
      }
    }
  }

  @Test
  void floatPowerWithNegativeExponentKeepsABaseWhosePowerPassesTheDoubleRange() throws IOException {
    // float_pow(x, -3.0, z) was posted as z * x^3 = 1 with x^3 bounded by Double.MAX_VALUE, which
    // cut x to 5.6e102: x in 1e110..1e150 (z = x^-3, 0 within the precision) was UNSAT
    for (String xs : new String[] {"1e110..1e150", "-1e150..-1e110", "1e90..1e100"}) {
      String model =
          "var "
              + xs
              + ": x :: output_var;\nvar -1.0..1.0: z :: output_var;\n"
              + "constraint float_pow(x, -3.0, z);\nsolve satisfy;\n";
      String out = run(model)[0];
      assertTrue(out.contains("----------"), model + out);
    }
  }

  @Test
  void floatDisequalityToAConstantFailsOnADomainWithinThePrecisionWhateverItsSpelling()
      throws IOException {
    // float_ne and a float_ne_reif or float_eq_reif with b already fixed removed the point c once,
    // which split a domain within the precision of c in two, while PneqC (b fixed later) fails
    // there, as floats within the precision of each other are equal: the spellings disagreed
    String[] posts = {
      "constraint float_ne(x, 0.5);\n",
      "constraint float_ne(0.5, x);\n",
      "var bool: b;\nconstraint float_ne_reif(x, 0.5, b);\nconstraint bool_eq(b, true);\n",
      "var bool: b;\nconstraint bool_eq(b, true);\nconstraint float_ne_reif(x, 0.5, b);\n",
      "var bool: b;\nconstraint bool_eq(b, true);\nconstraint float_ne_reif(0.5, x, b);\n",
      "var bool: b;\nconstraint bool_eq(b, false);\nconstraint float_eq_reif(x, 0.5, b);\n",
      "var bool: b;\nconstraint float_eq_reif(x, 0.5, b);\nconstraint bool_eq(b, false);\n"
    };
    for (String post : posts) {
      for (String domain :
          new String[] {"0.4999999999999..0.5000000000001", "0.5..0.5000000000001"}) {
        String model = "var " + domain + ": x :: output_var;\n" + post + "solve satisfy;\n";
        String out = run(model)[0];
        assertTrue(out.contains("=====UNSATISFIABLE====="), model + out);
      }
      // a domain wider than the precision keeps the other values
      String model = "var 0.4999..0.5001: x :: output_var;\n" + post + "solve satisfy;\n";
      String out = run(model)[0];
      assertTrue(out.contains("----------"), model + out);
    }
  }

  @Test
  void optionalCumulativeOverATaskPrunesANegativeLimit() throws IOException {
    // cumulative over optional tasks with var -1..1: b: without lazy clause generation the
    // CumulativeOptional constructor rejected the limit ("Resource limit must be >= 0"); the
    // limit is now pruned to b >= 0, as fzn_cumulative_opt's time decomposition of the MiniZinc
    // standard library requires: 3 starts with b = 0..1 when absent, and with b = 1 when present
    String model =
        "var 0..2: s :: output_var;\n"
            + "var bool: o :: output_var;\n"
            + "var -1..1: b :: output_var;\n"
            + "constraint jacop_cumulative_optional([s],[1],[1],b,[o]);\n"
            + "solve satisfy;\n";
    for (String[] options : new String[][] {{"-a", "--lcg", "off"}, {"-a", "--lcg", "on"}}) {
      String out = run(model, options)[0];
      assertFalse(out.contains("Error"), out);
      assertEquals(9, out.split("----------", -1).length - 1, out);
      assertFalse(out.contains("o = true;\nb = 0;"), out);
      assertFalse(out.contains("b = -1;"), out);
    }
  }

  @Test
  void cumulativeOverATaskTakesANonNegativeLimit() throws IOException {
    // fzn_cumulative of the MiniZinc standard library requires b >= 0 over a non-empty task array
    // (the load is 0 at a time no task covers), while jacop_cumulative read a negative limit as
    // max(b, 0): minimize b gave -1 on what MiniZinc emits for cumulative([s1,s2],[d1,d2],[1,1],b).
    // Each model reaches one branch of the front end: two tasks, the unary branch, fixed lengths
    // and uses (where every task runs, so b >= 1 anyway), one task, no task of positive use, and no
    // task at all (b stays free)
    String[][] models = {
      {"0..1,0..1", "0..1,0..1", "1,1", "-1..2"},
      {"0..2,0..2", "0..1,0..1", "1,1", "-1..1"},
      {"0..2,0..2", "2,1", "1,2", "-1..3"},
      {"0..2", "0..1", "1", "-1..1"},
      {"0..1,0..1", "1,1", "0,0", "-1..1"},
      {"", "", "", "-1..1"}
    };
    for (String[] m : models) {
      int[][] s = ranges(m[0]);
      int[][] d = ranges(m[1]);
      int[][] r = ranges(m[2]);
      int[] b = ranges(m[3])[0];
      int n = s.length;
      StringBuilder model = new StringBuilder();
      String[] sv = new String[n];
      String[] dv = new String[n];
      String[] rv = new String[n];
      for (int i = 0; i < n; i++) {
        sv[i] = "s" + i;
        dv[i] = "d" + i;
        rv[i] = "r" + i;
        model.append("var ").append(s[i][0]).append("..").append(s[i][1]).append(": s").append(i);
        model.append(" :: output_var;\nvar ").append(d[i][0]).append("..").append(d[i][1]);
        model.append(": d").append(i).append(" :: output_var;\nvar ").append(r[i][0]).append("..");
        model.append(r[i][1]).append(": r").append(i).append(" :: output_var;\n");
      }
      model.append("var ").append(b[0]).append("..").append(b[1]).append(": b :: output_var;\n");
      model.append("constraint jacop_cumulative([").append(String.join(",", sv)).append("],[");
      model.append(String.join(",", dv)).append("],[").append(String.join(",", rv));
      model.append("],b);\n");
      // brute force of the time decomposition: b >= the load at every time, and b >= 0 when n > 0
      int[][] box = new int[3 * n + 1][];
      for (int i = 0; i < n; i++) {
        box[3 * i] = s[i];
        box[3 * i + 1] = d[i];
        box[3 * i + 2] = r[i];
      }
      box[3 * n] = b;
      int count = 0;
      int best = Integer.MAX_VALUE;
      int[] v = new int[box.length];
      for (int k = 0; k < box.length; k++) {
        v[k] = box[k][0];
      }
      while (true) {
        int limit = v[3 * n];
        boolean ok = n == 0 || limit >= 0;
        for (int t = -2; t <= 8 && ok && n > 0; t++) {
          int load = 0;
          for (int i = 0; i < n; i++) {
            if (v[3 * i] <= t && t < v[3 * i] + v[3 * i + 1]) {
              load += v[3 * i + 2];
            }
          }
          ok = load <= limit;
        }
        if (ok) {
          count++;
          best = Math.min(best, limit);
        }
        int k = 0;
        while (k < box.length && v[k] == box[k][1]) {
          v[k] = box[k][0];
          k++;
        }
        if (k == box.length) {
          break;
        }
        v[k]++;
      }
      for (String lcg : new String[] {"off", "on"}) {
        String out = run(model + "solve satisfy;\n", "-a", "--lcg", lcg)[0];
        assertEquals(count, out.split("----------", -1).length - 1, m[0] + " " + lcg + "\n" + out);
        out = run(model + "solve minimize b;\n", "--lcg", lcg)[0];
        assertTrue(out.contains("b = " + best + ";\n----------\n=========="), lcg + "\n" + out);
      }
    }
  }

  // "a..b,c,..." as ranges, a constant c as c..c
  private static int[][] ranges(String text) {
    if (text.isEmpty()) {
      return new int[0][];
    }
    String[] parts = text.split(",");
    int[][] result = new int[parts.length][];
    for (int i = 0; i < parts.length; i++) {
      int dots = parts[i].indexOf("..", 1);
      result[i] =
          dots < 0
              ? new int[] {Integer.parseInt(parts[i]), Integer.parseInt(parts[i])}
              : new int[] {
                Integer.parseInt(parts[i].substring(0, dots)),
                Integer.parseInt(parts[i].substring(dots + 2))
              };
    }
    return result;
  }

  @Test
  void listDomainNarrowedToTheRangeIsNotMovedToTheEndOfTheRange() throws IOException {
    // narrowing {-2000000000, 3, 100} to JaCoP's range keeps {3, 100}, not the end of the range:
    // the solution x = -2000000000 of 2 * x <= 5 was taken as movable to -536870910, which the
    // narrowed domain does not hold, and the failure at translation was reported as UNSAT
    String[] models = {
      "var {-2000000000, 3, 100}: x :: output_var;\nconstraint int_lin_le([2], [x], 5);\n"
          + "solve satisfy;\n",
      "var {-2000000000, 3, 100}: x :: output_var;\nvar 0..5: y :: output_var;\n"
          + "constraint int_lin_le([2, 1], [x, y], 5);\nsolve satisfy;\n",
      "var {3, 100, 2000000000}: x :: output_var;\nvar 0..5: y :: output_var;\n"
          + "constraint int_lin_le([-1, 1], [x, y], -200);\nsolve satisfy;\n",
      "var {3, 100, 2000000000}: x :: output_var;\nvar 0..5: y :: output_var;\n"
          + "constraint int_lin_le([-1, 1], [x, y], -101);\nsolve minimize y;\n",
      // y = 2 with x = 100 is the best within the range, y = 5 with x = 2000000000 the optimum
      "var {3, 100, 2000000000}: x :: output_var;\nvar 0..5: y :: output_var;\n"
          + "constraint int_lin_le([-1, 1], [x, y], -98);\nsolve maximize y;\n"
    };
    for (String model : models) {
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "--lcg", lcg)[0];
        assertFalse(out.contains("=====UNSATISFIABLE====="), model + out);
        assertFalse(out.contains("=========="), model + out);
      }
    }
    // an interval narrowed to the range holds the end of the range: the claim stands
    String out =
        run(
            "var -2000000000..3: x :: output_var;\nvar 0..5: y :: output_var;\n"
                + "constraint int_lin_le([2, 1], [x, y], 5);\nsolve minimize y;\n")[0];
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void productDeclaredAsAListIsNotPostedSaturated() throws IOException {
    // z declared {1, 2116000000} (or with 3) is narrowed to {1} (or {1, 3}): it holds no end of the
    // range to saturate to, and the list restricts the products. Posted as XmulYeqZSaturated over
    // that domain, x = y = 46000 was lost: a wrong optimum and a wrong UNSAT
    String product = "var {1, 46000}: x :: output_var;\nvar {1, 46000}: y :: output_var;\n";
    String[] models = {
      product
          + "var {1, 2116000000}: z;\nconstraint int_times(x, y, z);\nconstraint int_ne(z, 2);\n"
          + "solve maximize x;\n",
      product
          + "var {1, 3, 2116000000}: z;\nconstraint int_times(x, y, z);\n"
          + "constraint int_ne(z, 1);\nsolve satisfy;\n"
    };
    for (String model : models) {
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "--lcg", lcg)[0];
        assertFalse(out.contains("=====UNSATISFIABLE====="), model + out);
        assertFalse(out.contains("=========="), model + out);
      }
    }
    // declared as an interval, the product is saturated and the claim stands
    String out =
        run(
            product
                + "var 1..2116000000: z;\nconstraint int_times(x, y, z);\n"
                + "constraint int_le(z, 100);\nsolve maximize x;\n")[0];
    assertTrue(out.contains("x = 1;\ny = 1;\n----------\n=========="), out);
  }

  @Test
  void objectiveDeclaredAsAListIsNotScaledOverItsDeclaredBounds() throws IOException {
    // z = 4 * x makes the objective a multiple of 4; declared {-2000000000, 0, ..., 4} it keeps
    // 0..4 when narrowed. Scaled over its declared bounds -2000000000..4 it took -500000000..1,
    // so x = -1000 (z = -4000, not in the list) was printed as the optimum
    String model =
        "var {-2000000000, 0, 1, 2, 3, 4}: z;\nvar -1000..1000: x :: output_var;\n"
            + "constraint int_lin_eq([1, -4], [z, x], 0);\nsolve minimize z;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "--lcg", lcg)[0];
      assertTrue(out.contains("x = 0;\n----------\n=========="), out);
      assertFalse(out.contains("x = -"), out);
    }
  }

  @Test
  void elementWithAFixedIndexCopiesNoHolesIntoALargeValueUnderLcg() throws IOException {
    // once x1 = 4 selects x2 in {-1, 536870909}, the value v (declared int) took the domain of x2:
    // under lazy clause generation every value removed between -1 and 536870909 became an atom,
    // and the enumeration ran out of memory after two of its four solutions
    String model =
        "var 3..4: x1 :: output_var;\nvar {-1, 536870909}: x2 :: output_var;\n"
            + "var int: v :: output_var;\n"
            + "constraint array_var_int_element(x1, [1, 2, 5, x2], v);\nsolve satisfy;\n";
    String out = run(model, "--lcg", "on", "-a")[0];
    assertTrue(out.contains("x1 = 4;\nx2 = 536870909;\nv = 536870909;\n"), out);
    assertTrue(out.contains("x1 = 4;\nx2 = -1;\nv = -1;\n"), out);
    assertEquals(4, out.split("----------", -1).length - 1, out);
    assertTrue(out.endsWith("==========\n"), out);
  }

  @Test
  void portfolioClaimsNoOptimumBelowAnObjectiveCutByTheNarrowing() throws IOException {
    // w = x1 is declared down to -2147483647, which x1 takes; narrowed, the best solution is w = 1.
    // A portfolio thread that found no solution of its own under that bound reported UNSAT (or its
    // bound), shown harmless only with the objective free to move, and w = 1 was claimed optimal
    String model =
        "var {2, 100}: x0 :: output_var;\n"
            + "var {-2147483647, 1, 3, 4, 600000000}: x1 :: output_var;\n"
            + "var -2147483647..3600000000: w :: output_var = x1;\nsolve minimize w;\n";
    for (int i = 0; i < 8; i++) {
      String out = run(model, "-p", "2")[0];
      assertTrue(out.contains("w = 1;"), out);
      assertFalse(out.contains("=========="), out);
    }
  }

  @Test
  void productOfAnUnboundedFactorIsNotSaturatedBeyondItsDeclaredDomain() throws IOException {
    // x is declared without bounds: the corners of int_times(x, y, z) were computed as plain long
    // products of +-INF (2^61 - 1) and wrapped (INF * 8 = -8), so z, declared
    // -600000000..600000000,
    // seemed to contain every product and was posted saturated; x = 100000000, y = 8 (z = 8 * 10^8)
    // was printed as a solution, while 8 * x <= 6 * 10^8 and x >= 10^8 have none (unsatisfiable)
    String model =
        "var int: x :: output_var;\nvar {8, 16}: y :: output_var;\n"
            + "var -600000000..600000000: z;\nconstraint int_times(x, y, z);\n"
            + "constraint int_le(100000000, x);\nsolve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "--lcg", lcg)[0];
      assertFalse(out.contains("----------"), out);
      assertFalse(out.contains("x = "), out);
    }
  }

  @Test
  void objectiveEqualToAnArrayElementDeclaredAsAListIsNotScaledOverItsNarrowedBounds()
      throws IOException {
    // obj = a[1] with a[1] in {-2000000000, 0, 1}, and obj = 2 * w: the optimum is obj =
    // -2000000000 (w = -1000000000), beyond JaCoP's range. The element of the array was not seen
    // as declared with a list, so its narrowed bounds 0..1 were taken as declared, the scaled
    // objective was fixed to 0 and obj = 0 was claimed optimal
    String model =
        "array [1..1] of var {-2000000000, 0, 1}: a;\n"
            + "var -6000000000..6000000000: obj :: output_var = a[1];\n"
            + "var -3000000000..3000000000: w :: output_var;\n"
            + "constraint int_lin_eq([1, -2], [obj, w], 0);\nsolve minimize obj;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "--lcg", lcg)[0];
      assertTrue(out.contains("obj = 0;\nw = 0;\n----------\n"), out);
      assertFalse(out.contains("=========="), out);
    }
  }

  @Test
  void unboundedVariableDeclaredEqualToANarrowedOneKeepsItsDeclaredBounds() throws IOException {
    // a in {3, 536870910} is narrowed to 3, and d = a, declared var int, became fixed to 3 when
    // the equality was imposed: it was then not noted as unbounded, its declared bounds were taken
    // as 3..3 and d = 3 was claimed optimal, while d = 536870910 is better
    for (String a :
        new String[] {"var {3, 536870910}: a;\n", "array [1..1] of var {3, 536870910}: as;\n"}) {
      String model =
          a
              + "var int: d :: output_var = "
              + (a.startsWith("var") ? "a" : "as[1]")
              + ";\nsolve maximize d;\n";
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "--lcg", lcg)[0];
        assertTrue(out.contains("d = 3;\n----------\n"), out);
        assertFalse(out.contains("=========="), out);
      }
    }
  }

  @Test
  void minimizingFromTheLargestValueOfALargeDomainDoesNotOverflowTheStack() throws IOException {
    // each refuted value (x != v) was a recursive call of the depth-first search, so improving x
    // from its largest value one value at a time took a few frames per value: the stack overflowed
    // after a few thousand values (about 300,000 with the -Xss100M of fzn-jacop) and the run
    // ended with the best solution so far and no optimality line
    String model =
        "var 1..100000: x :: output_var;\n"
            + "solve :: int_search([x], input_order, indomain_max, complete) minimize x;\n";
    String out = runOnSmallStack(model, "--lcg", "off")[0];
    assertTrue(out.endsWith("x = 1;\n----------\n==========\n"), out);
  }

  @Test
  void theSearchWithoutLearningBeforeLcgDoesNotOverflowTheStackOnALargeObjective()
      throws IOException {
    // under a time-out the default search first runs without learning for a slice of it, and
    // refuted the values of z in 29996828..530000000 one recursion each: the stack overflow ended
    // the run with UNKNOWN, while lazy clause generation alone proves z = 30000000 optimal
    String model =
        """
        var 2..5: x0 :: output_var;
        var 4..5: x1 :: output_var;
        var {0,2,3}: x2 :: output_var;
        var bool: b0 :: output_var;
        var bool: b1 :: output_var;
        var bool: l1;
        var bool: t2;
        var 0..1: i3;
        var bool: l4;
        var bool: l5;
        var bool: l6;
        var bool: t7;
        var 0..1: i8;
        var 0..1: i9;
        var bool: t10;
        var 0..1: i11;
        var bool: l12;
        var bool: l13;
        var bool: t14;
        var 0..1: i15;
        var bool: n16;
        var bool: t17;
        var 0..1: i18;
        var -2..536870000: z :: output_var;
        constraint int_lin_le([-1,1,1],[x0,x1,x2],6);
        constraint int_eq_reif(x0,4,l1);
        constraint array_bool_and([l1],t2);
        constraint bool2int(t2,i3);
        constraint int_ne_reif(x2,0,l4);
        constraint int_ne_reif(x0,5,l5);
        constraint int_eq_reif(x1,5,l6);
        constraint array_bool_and([l4,l5,l6],t7);
        constraint bool2int(t7,i8);
        constraint bool2int(b0,i9);
        constraint array_bool_and([b0],t10);
        constraint bool2int(t10,i11);
        constraint int_eq_reif(x0,5,l12);
        constraint int_ne_reif(x0,5,l13);
        constraint array_bool_and([l12,l13],t14);
        constraint bool2int(t14,i15);
        constraint bool_not(b0,n16);
        constraint array_bool_and([n16],t17);
        constraint bool2int(t17,i18);
        constraint int_lin_eq([1,-20000000,-150000000,-200000000,-100000000,-200000000,-30000000],
                              [z,i3,i8,i9,i11,i15,i18],0);
        solve minimize z;
        """;
    String lcg = System.clearProperty("jacop.lcg");
    try {
      String out = runOnSmallStack(model, "-t", "10000")[0];
      assertTrue(out.endsWith("z = 30000000;\n----------\n==========\n"), out);
    } finally {
      restoreProperty("jacop.lcg", lcg);
    }
  }

  // the stack of the threads of the tests that need a stack overflow, or must do without one
  private static final long SMALL_STACK = 256 << 10;

  // several times the decisions a search can stack up on SMALL_STACK: cold, about 2,000; once the
  // compiler has inlined the recursion, 5,000 were not enough after the other tests of the class
  private static final int DEEP_SEARCH_VARIABLES = 30_000;

  /**
   * A model whose search makes n decisions that all succeed, one recursion deeper each, whatever
   * the values tried: each decision leaves two values to the next variable.
   */
  private static String deepSearchModel(int n) {
    StringBuilder model = new StringBuilder();
    StringJoiner y = new StringJoiner(",");
    for (int i = 1; i <= n; i++) {
      model.append("var 1..3: y").append(i).append(";\n");
      y.add("y" + i);
    }
    // not an array: y[i] in a constraint looks up the whole array again each time
    for (int i = 1; i < n; i++) {
      model.append("constraint int_ne(y").append(i).append(",y").append(i + 1).append(");\n");
    }
    model
        .append("solve :: int_search([")
        .append(y)
        .append("], input_order, indomain_min, complete)");
    model.append(" satisfy;\n");
    return model.toString();
  }

  /** Runs {@link #run} on a thread with SMALL_STACK, where the build gives threads 100 MB. */
  private String[] runOnSmallStack(String model, String... options) throws IOException {
    String[][] out = new String[1][];
    Throwable[] error = new Throwable[1];
    Thread solver =
        new Thread(
            null,
            () -> {
              try {
                out[0] = run(model, options);
              } catch (IOException | RuntimeException | Error e) {
                error[0] = e;
              }
            },
            "small-stack",
            SMALL_STACK);
    solver.start();
    try {
      solver.join();
    } catch (InterruptedException e) {
      Thread.currentThread().interrupt();
      throw new AssertionError(e);
    }
    if (error[0] instanceof IOException e) {
      throw e;
    }
    if (error[0] instanceof RuntimeException e) {
      throw e;
    }
    if (error[0] instanceof Error e) {
      throw e;
    }
    return out[0];
  }

  @Test
  void elementsOfALargeArrayLoadInLinearTime() throws IOException, ParseException {
    // each access y[i] resolved the aliases of the whole array y (twice), so the n constraints
    // over the elements of an array of n variables loaded in quadratic time: here 37 s to load
    // against 1 s
    int n = 10_000;
    StringBuilder model = new StringBuilder();
    model.append("array [1..%d] of var bool: b :: output_array([1..%d]);\n".formatted(n, n));
    model.append("array [1..%d] of var 0..2: y :: output_array([1..%d]);\n".formatted(n, n));
    for (int i = 1; i <= n; i += 2) {
      // y[i] is an alias of b[i] (bool2int), which the access must resolve
      model.append("constraint bool2int(b[%d],y[%d]);\n".formatted(i, i));
    }
    for (int i = 1; i < n; i++) {
      model.append("constraint int_ne(y[%d],y[%d]);\n".formatted(i, i + 1));
    }
    model.append("solve satisfy;\n");
    Path fzn = tmp.resolve("large-array.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    String out =
        runInThisJvm(new Options(new String[] {"-s", "--lcg", "off", fzn.toString()}), fzn);
    assertTrue(out.contains("----------"), out.substring(Math.max(0, out.length() - 2000)));
    String stat = "%%%mzn-stat: initTime=";
    int at = out.indexOf(stat);
    assertTrue(at >= 0);
    double init = Double.parseDouble(out.substring(at + stat.length(), out.indexOf('\n', at)));
    assertTrue(init < 8, "the model took " + init + " s to load");
  }

  @Test
  void variableArraysResolveTheirAliasesAsAPassOverTheWholeArray() {
    // getVariableArray resolves only the elements given an alias since its last call: each call
    // must leave the stored array as the pass a[i] = getAlias(a[i]) over every element would,
    // with chains of aliases, repeated variables, and aliases made between the accesses
    Random r = new Random(5);
    for (int trial = 0; trial < 200; trial++) {
      Store store = new Store();
      Tables t = new Tables(store);
      IntVar[] pool = new IntVar[2 + r.nextInt(30)];
      for (int i = 0; i < pool.length; i++) {
        pool[i] = new IntVar(store, "v" + i, 0, 1);
      }
      int arrays = 1 + r.nextInt(3);
      IntVar[][] stored = new IntVar[arrays][];
      IntVar[][] expected = new IntVar[arrays][];
      for (int k = 0; k < arrays; k++) {
        stored[k] = new IntVar[r.nextInt(40)];
        for (int i = 0; i < stored[k].length; i++) {
          stored[k][i] = pool[r.nextInt(pool.length)];
        }
        expected[k] = stored[k].clone();
        t.addVariableArray("a" + k, stored[k]);
      }
      for (int step = 0; step < 100; step++) {
        int op = r.nextInt(6);
        IntVar v = pool[r.nextInt(pool.length)];
        IntVar b = pool[r.nextInt(pool.length)];
        if (op < 2) {
          if (v != b && !t.aliasTable.containsKey(v)) {
            t.addAlias(b, v);
          }
        } else if (op == 2) {
          // v merged into b: the aliases of v become aliases of b
          if (v != b && !t.aliasTable.containsKey(v)) {
            List<IntVar> aliasesOfV = new ArrayList<>();
            t.aliasTable.forEach(
                (x, y) -> {
                  if (y == v) {
                    aliasesOfV.add(x);
                  }
                });
            t.mergeAlias(b, v, aliasesOfV);
          }
        } else {
          int k = r.nextInt(arrays);
          for (int i = 0; i < expected[k].length; i++) {
            expected[k][i] = t.getAlias(expected[k][i]);
          }
          assertSame(stored[k], t.getVariableArray("a" + k));
          assertEquals(Arrays.asList(expected[k]), Arrays.asList(stored[k]), "trial " + trial);
        }
      }
    }
  }

  @Test
  void clausalCompilationChecksEachArrayOnce() throws IOException, ParseException {
    // the clausal compiler checked the domains of the whole array y, and added it to the ordered
    // variables, for each argument y[i]: n constraints over the elements of an array of n
    // variables took 48 s to 84 s to load at n = 20,000, against 2 s
    int n = 20_000;
    StringBuilder model = new StringBuilder();
    model.append("array [1..%d] of var 1..3: y :: output_array([1..%d]);\n".formatted(n, n));
    for (int i = 1; i < n; i++) {
      model.append("constraint int_ne(y[%d],y[%d]);\n".formatted(i, i + 1));
    }
    model.append("solve satisfy;\n");
    Path fzn = tmp.resolve("clausal-array.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    String out = runInThisJvm(new Options(new String[] {"-s", "--lcg", "on", fzn.toString()}), fzn);
    assertTrue(out.contains("----------"), out.substring(Math.max(0, out.length() - 2000)));
    String stat = "%%%mzn-stat: initTime=";
    int at = out.indexOf(stat);
    assertTrue(at >= 0);
    double init = Double.parseDouble(out.substring(at + stat.length(), out.indexOf('\n', at)));
    assertTrue(init < 8, "the model took " + init + " s to load");
  }

  @Test
  void cumulativeWithARepeatedStartIsFoundUnsatisfiableAtOnce() throws IOException {
    // MiniZinc aliasing can give two tasks the same start variable: tasks of positive durations on
    // one start overlap there, but no compulsory part shows while the start is wide, and the
    // search walked its width (UNKNOWN or out of memory after 30 s, default and --lcg on)
    assertUnsatisfiableAtOnce(
        "jacop_cumulative([s, t, s], [5, 3, 5], [1, 1, 1], 1)",
        "jacop_cumulative([s, t, s, s], [5, 3, 5, 4], [1, 1, 1, 1], 2)");
  }

  @Test
  void diffnWithARepeatedOriginIsFoundUnsatisfiableAtOnce() throws IOException {
    // two rectangles with the same origin variables and positive lengths overlap there, but the
    // rules read the origins' bounds and the search walked their width (UNKNOWN)
    assertUnsatisfiableAtOnce(
        "jacop_diff2_strict([s, t, s], [y, y, y], [2, 3, 2], [2, 2, 2])",
        "jacop_diffn_k([s, y, t, y, s, y], [2, 2, 3, 2, 2, 2], 2, true)");
  }

  @Test
  void cumulativesWithARepeatedStartIsFoundUnsatisfiableAtOnce() throws IOException {
    // two tasks on one machine with the same start variable overlap there (UNKNOWN before)
    assertUnsatisfiableAtOnce(
        "jacop_cumulatives([s, t, s], [5, 3, 5], [1, 1, 1], [1, 1, 1], [1], true, 1)");
  }

  // a model over s, y and t with constraint c is found unsatisfiable, with and without LCG
  private void assertUnsatisfiableAtOnce(String... constraints) throws IOException {
    String vars =
        "var 0..100000005: s :: output_var;\nvar 0..100000005: y :: output_var;\n"
            + "var 0..536870000: t :: output_var;\n";
    for (String c : constraints) {
      String model = vars + "constraint " + c + ";\nsolve satisfy;\n";
      for (String lcg : new String[] {"on", "off"}) {
        String out = run(model, "--lcg", lcg, "-t", "20000")[0];
        assertTrue(out.contains("=====UNSATISFIABLE====="), c + "\n" + out);
      }
    }
  }

  @Test
  void annotationSearchThatDecidesAfterFreeSearchFirstClaimsTheOptimum() throws IOException {
    // under -f with a balancing objective (squares), free search first stopped at its time limit
    // of 1 ms without a solution, and the annotation's search after it (fixedSearchFirst) found
    // obj = 24 and proved it optimal; the status came from free search alone, which printed
    // =====UNKNOWN===== and a time-out after the solution instead of ==========
    int[] a = {7, 21, 5, 11, 6, 18, 17, 18, 23, 15, 9, 6};
    StringBuilder model = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    StringBuilder ss = new StringBuilder();
    StringBuilder cs = new StringBuilder();
    StringBuilder ones = new StringBuilder();
    for (int i = 0; i < a.length; i++) {
      model.append("var 0..9: x").append(i).append(" :: output_var;\n");
      model.append("var 0..81: s").append(i).append(";\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
      ss.append('s').append(i).append(',');
      cs.append(i == 0 ? "" : ",").append(a[i]);
      ones.append("1,");
    }
    model.append("var 0..972: obj :: output_var;\n");
    for (int i = 0; i < a.length; i++) {
      model.append("constraint int_times(x").append(i).append(",x").append(i);
      model.append(",s").append(i).append(");\n");
    }
    model.append("constraint int_lin_eq([").append(cs).append("],[").append(xs).append("],235);\n");
    model.append("constraint int_lin_eq([").append(ones).append("-1],[").append(ss);
    model.append("obj],0);\n");
    model.append("solve :: int_search([").append(xs);
    model.append("],input_order,indomain_min,complete) minimize obj;\n");
    String out =
        run(
            model.toString(),
            "-f",
            "--lcg",
            "on",
            "-s",
            "-t",
            "600000",
            "--free-config",
            "free-first=0.000001,fixed-first=0.1,fixed-first-max=600000")[0];
    assertTrue(out.contains("fixedFirst=decided"), out);
    assertTrue(out.contains("obj = 24;\n----------\n"), out);
    assertTrue(out.contains("=========="), out);
    assertFalse(out.contains("=====UNKNOWN====="), out);
    assertFalse(out.contains("TIME-OUT"), out);
  }

  // minimize sum c[i] * x[i] subject to sum a[i] * x[i] >= r, 0 <= x[i] <= d, with the given
  // exploration of the annotation (indomain_max, so the first dive finds x[i] = d)
  private static String coverModel(int[] a, int[] c, int r, int d, String exploration) {
    StringBuilder model = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    StringBuilder as = new StringBuilder();
    StringBuilder cs = new StringBuilder();
    int total = 0;
    for (int i = 0; i < a.length; i++) {
      model.append("var 0..").append(d).append(": x").append(i).append(" :: output_var;\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
      as.append(i == 0 ? "" : ",").append(-a[i]);
      cs.append(c[i]).append(',');
      total += c[i] * d;
    }
    model.append("var 0..").append(total).append(": obj :: output_var;\n");
    model.append("constraint int_lin_le([").append(as).append("],[").append(xs).append("],");
    model.append(-r).append(");\n");
    model.append("constraint int_lin_eq([").append(cs).append("-1],[").append(xs);
    model.append(",obj],0);\n");
    model.append("solve :: int_search([").append(xs).append("],input_order,indomain_max,");
    model.append(exploration).append(") minimize obj;\n");
    return model.toString();
  }

  // the optimum of coverModel by dynamic programming over the covered amount
  private static int coverOptimum(int[] a, int[] c, int r, int d) {
    int[] f = new int[r + 1];
    Arrays.fill(f, Integer.MAX_VALUE / 2);
    f[0] = 0;
    for (int i = 0; i < a.length; i++) {
      int[] g = f.clone();
      for (int need = 0; need <= r; need++) {
        for (int k = 1; k <= d; k++) {
          g[need] = Math.min(g[need], f[Math.max(0, need - k * a[i])] + k * c[i]);
        }
      }
      f = g;
    }
    return f[r];
  }

  @Test
  void annotationSearchWithLdsDoesNotDecideTheModelBeforeLcg() throws IOException {
    // the annotation's search without learning before LCG (fixedSearchFirst) ended its LDS
    // exploration within its slice and was taken to have decided the model: LCG never ran, and the
    // run ended at obj = 1659 of the partial tree instead of the optimum 264
    int[] a = {7, 21, 5, 11, 6, 18, 17, 18};
    int[] c = {23, 15, 9, 6, 18, 3, 15, 16};
    int opt = coverOptimum(a, c, 686, 20);
    assertEquals(264, opt);
    String out =
        run(
            coverModel(a, c, 686, 20, "lds(2)"),
            "--lcg",
            "on",
            "-s",
            "-t",
            "60000",
            "--free-config",
            "fixed-first=0.5,fixed-first-max=1000")[0];
    assertFalse(out.contains("fixedFirst=decided"), out);
    assertTrue(out.contains("obj = " + opt + ";\n----------\n"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void annotationSearchWithLdsAfterLcgGaveWayClaimsNoOptimum() throws IOException {
    // LCG gave way to the annotation's search without learning (fixedFirstUntilStall), whose LDS
    // exploration under the best cost then ended: it was taken as a proof, and the run printed
    // ========== after obj = 4717 while the optimum is 492
    int[] a = {7, 21, 5, 11, 6, 18, 17, 18, 23, 15, 9, 6};
    int[] c = {18, 3, 15, 16, 22, 3, 25, 17, 11, 10, 21, 6};
    int opt = coverOptimum(a, c, 2080, 40);
    assertEquals(492, opt);
    String out =
        run(
            coverModel(a, c, 2080, 40, "lds(3)"),
            "--lcg",
            "on",
            "-s",
            "-t",
            "60000",
            "--free-config",
            "fixed-first=0.5,fixed-first-max=60,fixed-first-lcg=0,fixed-first-lcg-min=1,"
                + "fixed-first-rate=0")[0];
    Matcher m = Pattern.compile("obj = (\\d+);").matcher(out);
    int last = -1;
    while (m.find()) {
      last = Integer.parseInt(m.group(1));
    }
    assertEquals(opt, last, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void tasteOfAnLdsSearchWithoutLearningProvesNoUnsatisfiability() throws IOException {
    // the taste of fixed satisfaction search (lcg-fixed-at) ran the annotation's search without
    // learning; its LDS exploration of 0 discrepancies ended without a solution and was taken as
    // the whole tree: =====UNSATISFIABLE===== for a graph with a planted 3-colouring
    Random random = new Random(1);
    int n = 40;
    int[] colour = new int[n];
    for (int i = 0; i < n; i++) {
      colour[i] = 1 + random.nextInt(3);
    }
    StringBuilder model = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var 1..3: x").append(i).append(" :: output_var;\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
    }
    Set<String> edges = new TreeSet<>();
    while (edges.size() < 92) {
      int a = random.nextInt(n);
      int b = random.nextInt(n);
      if (colour[a] != colour[b]) {
        edges.add("constraint int_ne(x" + Math.min(a, b) + ",x" + Math.max(a, b) + ");\n");
      }
    }
    edges.forEach(model::append);
    model.append("solve :: int_search([").append(xs);
    model.append("],input_order,indomain_min,lds(0)) satisfy;\n");
    String out =
        run(
            model.toString(),
            "--lcg",
            "on",
            "-s",
            "-t",
            "60000",
            "--free-config",
            "lcg-fixed-at=0,lcg-fixed-ratio=-1")[0];
    assertFalse(out.contains("=====UNSATISFIABLE====="), out);
    assertTrue(out.contains("----------"), out);
  }

  @Test
  void tasteOfAnLdsSearchWithoutLearningProvesNoOptimum() throws IOException {
    // the taste of fixed optimisation without a solution (lcg-fixed-at) ran the annotation's
    // search without learning; its LDS exploration of 1 discrepancy found obj = 4248 and ended, and
    // was taken as the whole tree: ========== while the optimum is 1404
    int[] a = {
      7, 21, 5, 11, 6, 18, 17, 18, 23, 15, 9, 6, 18, 3, 15, 16, 22, 3, 25, 17, 11, 10, 21, 6, 13
    };
    int[] c = {
      3, 3, 3, 23, 20, 3, 15, 24, 9, 16, 3, 19, 10, 17, 18, 20, 10, 14, 10, 24, 10, 17, 12, 3, 16
    };
    int opt = coverOptimum(a, c, 4480, 40);
    assertEquals(1404, opt);
    String out =
        run(
            coverModel(a, c, 4480, 40, "lds(1)").replace("indomain_max", "indomain_min"),
            "--lcg",
            "on",
            "-s",
            "-t",
            "60000",
            "--free-config",
            "fixed-first=0,lcg-fixed-at=0,lcg-fixed-ratio=-1")[0];
    Matcher m = Pattern.compile("obj = (\\d+);").matcher(out);
    int last = -1;
    while (m.find()) {
      last = Integer.parseInt(m.group(1));
    }
    assertEquals(opt, last, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void geostObjectsOnOneOriginWhoseShapesDoNotMeetKeepTheirSolutions()
      throws IOException, ParseException {
    // the rule that fails two objects on the same coordinate variables compared the variables
    // only: shapes with different offsets, kinds that may pick such shapes, and boxes of size 0
    // (separated by the MiniZinc decomposition) do not overlap, and the models were UNSAT
    String header =
        "predicate jacop_geost(int: k, array [int] of int: rs, array [int] of int: ro,"
            + " array [int] of set of int: sh, array [int] of var int: x,"
            + " array [int] of var int: kind);\n"
            + "var 0..3: a :: output_var;\nvar 0..3: b :: output_var;\n";
    assertEquals(
        16,
        allSolutions(
            header
                + "constraint jacop_geost(2, [1,1, 1,1], [0,0, 5,5], [{1},{2}], [a,b, a,b], [1,2]);\n"
                + "solve satisfy;\n"));
    assertEquals(
        32,
        allSolutions(
            header
                + "var 1..2: k1 :: output_var;\nvar 1..2: k2 :: output_var;\n"
                + "constraint jacop_geost(2, [1,1, 1,1], [0,0, 5,5], [{1},{2}], [a,b, a,b], [k1,k2]);\n"
                + "solve satisfy;\n"));
    assertEquals(
        16,
        allSolutions(
            header
                + "constraint jacop_geost(2, [0,0, 1,1, 1,1], [0,0, 0,0, 5,5], [{1,3},{2}], [a,b, a,b], [1,2]);\n"
                + "solve satisfy;\n"));
    // the same objects on shapes that meet still fail at once
    assertEquals(
        0,
        allSolutions(
            header
                + "constraint jacop_geost(2, [1,1, 2,2], [0,0, -1,0], [{1},{2}], [a,b, a,b], [1,2]);\n"
                + "solve satisfy;\n"));
  }

  @Test
  void geostWithTwoObjectsOnOneOriginIsFoundUnsatisfiableAtOnce() throws IOException {
    // two objects with the same coordinate variables overlap, as every box has a positive size,
    // but Geost got the repeated variables as copies tied by equalities and the search walked their
    // width (UNKNOWN)
    assertUnsatisfiableAtOnce(
        "jacop_geost(2, [1, 1], [0, 0], [{1}], [s, y, t, y, s, y], [1, 1, 1])",
        "jacop_geost_bb(1, [2], [0], [{1}], [s, t, s], [1, 1, 1], [0], [100000010])");
  }

  @Test
  void elementsOfALargeUnboundedArrayLoadInLinearTime() throws IOException, ParseException {
    // the checks of the domains narrowed to JaCoP's range (ClampedBounds, SaturatedProducts,
    // ObjectiveScaling) took an element v[i] of a constraint as the whole array v, so n
    // constraints over the elements of an array of n variables declared var int loaded in
    // quadratic time: here 18 s to load (or out of memory) against 1 s
    int n = 10_000;
    StringBuilder model = new StringBuilder();
    model.append("array [1..%d] of var int: v :: output_array([1..%d]);\n".formatted(n, n));
    for (int i = 1; i < n; i++) {
      model.append("constraint int_le(v[%d],v[%d]);\n".formatted(i, i + 1));
    }
    model.append("constraint int_le(0,v[1]);\nsolve satisfy;\n");
    Path fzn = tmp.resolve("large-unbounded-array.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    String out =
        runInThisJvm(new Options(new String[] {"-s", "--lcg", "off", fzn.toString()}), fzn);
    assertTrue(out.contains("----------"), out.substring(Math.max(0, out.length() - 2000)));
    String stat = "%%%mzn-stat: initTime=";
    int at = out.indexOf(stat);
    assertTrue(at >= 0);
    double init = Double.parseDouble(out.substring(at + stat.length(), out.indexOf('\n', at)));
    assertTrue(init < 8, "the model took " + init + " s to load");
  }

  @Test
  void tasksAndBoxesWhoseStartsAreTiedByAnEqualityAreFoundUnsatisfiableAtOnce() throws IOException {
    // two starts tied by int_eq were not aliased, as both occur in the cumulative or diffn, so the
    // rules for tasks or boxes on one start variable did not see them and the search walked the
    // width of the starts (UNKNOWN after the time-out, default and --lcg off)
    assertUnsatisfiableAtOnce(
        "int_eq(s, t);\nconstraint jacop_cumulative([s, y, t], [5, 3, 5], [1, 1, 1], 1)",
        "int_lin_eq([1, -1], [s, t], 0);\nconstraint jacop_diff2_strict([s, y, t], [y, s, y], "
            + "[2, 3, 2], [2, 2, 2])",
        "int_eq(t, s);\nconstraint jacop_diffn_k([s, y, y, s, t, y], [2, 2, 3, 2, 2, 2], 2, false)");
  }

  @Test
  void mddByEdgesKeepsOnlyTheValuesOfOpenEdges() throws IOException {
    // posted by its edges, jacop_mdd tied a value to an edge only once the search tried it: the
    // two open edges {0, 50000000} and {5, 99999995} made the search walk every value of y between
    // them (out of memory or time-out under -a)
    String model =
        "var 0..1: b :: output_var;\nvar 0..100000000: y :: output_var;\n"
            + "constraint jacop_mdd([b, y], [1, 2, 2], [1, 1, 2, 3, 3], [{0}, {1}, 0..100000000, "
            + "{0, 50000000}, {5, 99999995}], [2, 3, 0, 0, 0]);\n"
            + "constraint int_le(1, b);\n";
    for (String solve :
        new String[] {
          "solve satisfy;\n",
          "solve :: int_search([b, y], input_order, indomain_min, complete) satisfy;\n"
        }) {
      for (String lcg : new String[] {"off", "on"}) {
        String out = run(model + solve, "--lcg", lcg, "-a", "-t", "5000")[0];
        assertEquals(
            "b = 1;\ny = 0;\n----------\nb = 1;\ny = 5;\n----------\nb = 1;\ny = 50000000;\n"
                + "----------\nb = 1;\ny = 99999995;\n----------\n==========\n",
            out,
            solve + lcg);
      }
    }
  }

  @Test
  void mddByEdgesReadsItsThresholdForEachModelAndCopiesNoRepeatedVariable() throws IOException {
    // the threshold was read once when the class was loaded, and a repeated variable was copied
    // for the layered graph (a variable tied by XeqY) also when the diagram was posted by its edges
    String model =
        "var 0..3: a :: output_var;\nvar 0..3: c :: output_var;\n"
            + "constraint jacop_mdd([a, c, a], [1, 2, 3], [1, 2, 3], [0..2, {1, 3}, 1..2], "
            + "[2, 3, 0]);\nsolve satisfy;\n";
    String out = run(model, "-a", "-s")[0];
    assertMddSolutions(out);
    assertTrue(out.contains("%%%mzn-stat: variables=3\n"), out);
    String old = System.getProperty("org.jacop.fz.mddWideLabels");
    System.setProperty("org.jacop.fz.mddWideLabels", "-1000");
    try {
      for (String lcg : new String[] {"off", "on"}) {
        out = run(model, "--lcg", lcg, "-a", "-s")[0];
        assertMddSolutions(out);
        assertTrue(out.contains("%%%mzn-stat: variables=2\n"), out);
      }
    } finally {
      if (old == null) {
        System.clearProperty("org.jacop.fz.mddWideLabels");
      } else {
        System.setProperty("org.jacop.fz.mddWideLabels", old);
      }
    }
  }

  private static void assertMddSolutions(String out) {
    assertEquals(4, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("=========="), out);
    for (String solution :
        new String[] {"a = 1;\nc = 1;", "a = 1;\nc = 3;", "a = 2;\nc = 1;", "a = 2;\nc = 3;"}) {
      assertTrue(out.contains(solution + "\n----------"), out);
    }
  }

  @Test
  void mddWithWideLabelsIsSolved() throws IOException {
    // the layered graph of jacop_mdd has an edge for each value of a label: labels of two million
    // values overflowed the edge counts of a node ("too many edges per node") and a label 0..10^8
    // ran out of memory
    String model =
        "array [1..3] of var -1000000..1000000: x :: output_array([1..3]);\n"
            + "constraint jacop_mdd(x, [1, 2, 3], [1, 2, 3], [-1000000..1000000, {0, 5}, "
            + "-1000000..1000000], [2, 3, 0]);\n"
            + "constraint int_lin_eq([1, 1], [x[1], x[3]], 7);\n"
            + "constraint int_le(x[2], 4);\nconstraint int_le(999999, x[1]);\n"
            + "solve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "--lcg", lcg, "-a", "-t", "20000")[0];
      assertTrue(out.contains("=========="), out);
      assertEquals(2, out.split("----------", -1).length - 1, out);
      assertTrue(out.contains("x = array1d(1..3, [1000000, 0, -999993]);"), out);
    }
    String wide =
        "var 0..1: b :: output_var;\nvar 0..100000000: y :: output_var;\n"
            + "constraint jacop_mdd([b, y], [1, 2, 2], [1, 1, 2, 3], [{0}, {1}, 0..100000000, "
            + "{5, 99999995}], [2, 3, 0, 0]);\n"
            + "constraint int_le(1, b);\nconstraint int_le(y, 6);\nsolve satisfy;\n";
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(wide, "--lcg", lcg, "-a", "-t", "20000")[0];
      assertTrue(out.contains("b = 1;\ny = 5;\n----------\n=========="), out);
    }
  }

  @Test
  void cliqueTakesItsNodesFromCAndAcceptsAGraphWithoutEdges() throws IOException {
    // clique asserted that the first edge row equals the first node of c, so nodes numbered from 0
    // with edges in rows 1.. were rejected, and a graph without edges took the min of an empty set
    String graph = "src/main/minizinc/org/jacop/minizinc/graph/";
    String clique = Files.readString(Path.of(graph + "clique.mzn"), StandardCharsets.UTF_8);
    assertFalse(clique.contains("index_set_1of2(graph)"), clique);
    assertFalse(clique.contains("lg = lc"), clique);
    assertTrue(clique.contains("if length(c) = 0 then 1 else min(index_set(c)) endif"), clique);
    for (String file : new String[] {"fzn_clique.mzn", "fzn_clique_decomposed.mzn"}) {
      String text = Files.readString(Path.of(graph + file), StandardCharsets.UTF_8);
      assertTrue(text.contains("bool: no_edges = length("), file + "\n" + text);
      assertTrue(text.contains("if no_edges then 1 else min(index_set_2of2("), file + "\n" + text);
      assertTrue(text.contains("if no_edges then 2 else max(index_set_2of2("), file + "\n" + text);
    }
    String decomposed =
        Files.readString(Path.of(graph + "fzn_clique_decomposed.mzn"), StandardCharsets.UTF_8);
    assertTrue(
        decomposed.contains("index_set_edges = if no_edges then {} else index_set_1of2(a) endif"),
        decomposed);
    // the FlatZinc the decomposition emits for clique([| |], c) with c over nodes 1..3, maximising
    // |c|: no two nodes are adjacent
    String model =
        "array [1..3] of var bool: c :: output_array([1..3]);\n"
            + "var 0..3: n :: output_var;\n"
            + "constraint bool_clause([],[c[1],c[2]]);\n"
            + "constraint bool_clause([],[c[1],c[3]]);\n"
            + "constraint bool_clause([],[c[2],c[3]]);\n"
            + "constraint bool_lin_eq([1,1,1],c,n);\n"
            + "solve maximize n;\n";
    String out = run(model)[0];
    assertTrue(out.contains("n = 1;"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void graphMatchDecompositionsTakeTheirNodesFromTheIndexSets() throws IOException {
    // the graph match decompositions took their nodes from the smallest and largest edge ends, so
    // a node above them (an isolated last node) read pt[i] out of its index set and could not be
    // matched; the predicates compared the first edge row with the first node and took the min of
    // the empty index sets of a graph without edges
    String graph = "src/main/minizinc/org/jacop/minizinc/graph/";
    String[] files = {
      "fzn_graph_match_decomposed.mzn",
      "fzn_digraph_match_decomposed.mzn",
      "fzn_sub_graph_match_decomposed.mzn",
      "fzn_sub_digraph_match_decomposed.mzn",
      "graph_match.mzn",
      "digraph_match.mzn",
      "sub_graph_match.mzn",
      "sub_digraph_match.mzn",
      "graph_isomorphism.mzn"
    };
    for (String file : files) {
      String text = Files.readString(Path.of(graph + file), StandardCharsets.UTF_8);
      assertFalse(text.contains("lb_array("), file + "\n" + text);
      assertFalse(text.contains("index_set_1of2(pattern))"), file + "\n" + text);
      assertFalse(text.contains("index_set_1of2(target))"), file + "\n" + text);
      if (file.startsWith("fzn_") || file.startsWith("graph_iso")) {
        assertTrue(text.contains("an edge has an end that is not a node"), file + "\n" + text);
        assertTrue(text.contains("bool: no_t_edges = length("), file + "\n" + text);
        assertTrue(text.contains("bool: no_p_edges = length("), file + "\n" + text);
      }
    }
    String sub =
        Files.readString(
            Path.of(graph + "fzn_sub_graph_match_decomposed.mzn"), StandardCharsets.UTF_8);
    assertTrue(sub.contains("set of int: t_nodes = index_set(target_type)"), sub);
    assertTrue(sub.contains("set of int: p_nodes = index_set(match)"), sub);
    String full =
        Files.readString(Path.of(graph + "fzn_graph_match_decomposed.mzn"), StandardCharsets.UTF_8);
    assertTrue(full.contains("set of int: t_nodes = index_set(match)"), full);
    assertTrue(full.contains("set of int: p_nodes = index_set(pattern_type)"), full);
    // the FlatZinc the decomposition emits for sub_graph_match([|1,2|], [|1,2|], [1,1,1], [1,1,1],
    // m): pattern node 3 and target node 3 are isolated, so m = [1,2,3] or [2,1,3]
    String model =
        "array [1..3] of var 1..3: m :: output_array([1..3]);\n"
            + "var set of 1..3: e1;\nvar set of 1..3: e2;\nvar set of 1..3: e3;\n"
            + "constraint array_set_element(m[1], [{2}, {1}, {}], e1);\n"
            + "constraint array_set_element(m[2], [{2}, {1}, {}], e2);\n"
            + "constraint array_set_element(m[3], [{2}, {1}, {}], e3);\n"
            + "constraint jacop_alldiff(m);\n"
            + "constraint set_in(m[2], e1);\n"
            + "constraint set_in(m[1], e2);\n"
            + "constraint set_in_reif(m[3], e1, false);\n"
            + "constraint set_in_reif(m[3], e2, false);\n"
            + "constraint set_in_reif(m[1], e3, false);\n"
            + "constraint set_in_reif(m[2], e3, false);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(2, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("m = array1d(1..3, [1, 2, 3]);"), out);
    assertTrue(out.contains("m = array1d(1..3, [2, 1, 3]);"), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void dagLibraryHoldsForAGraphWithoutNodes() throws IOException {
    // fzn_dag passed min(index_set(ns)), which MiniZinc leaves undefined for an empty ns, so
    // dag([], [], [], []) made the model unsatisfiable, while the standard decomposition (forall
    // over the nodes and edges) holds
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_dag.mzn"), StandardCharsets.UTF_8);
    int guard = text.indexOf("if length(ns) = 0 then\n    true\n  else");
    assertTrue(guard >= 0 && guard < text.indexOf("min(index_set(ns))"), text);
  }

  @Test
  void diffnKLibraryOverlapsAnyTwoBoxesOfNoDimension() throws IOException {
    // diffn_k over array[1..3, 1..0] (boxes without a dimension) went to geost with k = 0, which
    // the front end rejects (jacop_geost: kind has 3 elements, not one kind per object), and
    // diffn_nonstrict_k took lb_array of no size, an evaluation error; in the standard
    // decompositions two boxes overlap unless they are apart in some dimension, so at most one
    // box holds
    Path lib = Path.of("src/main/minizinc/org/jacop/minizinc");
    for (String file : List.of("fzn_diffn_k.mzn", "fzn_diffn_nonstrict_k.mzn")) {
      String text = Files.readString(lib.resolve(file), StandardCharsets.UTF_8);
      int guard = text.indexOf("elseif card(DIMS) = 0 then");
      int body = text.indexOf("card(BOXES) <= 1", guard);
      assertTrue(guard >= 0 && body > guard, file + "\n" + text);
      assertTrue(body < text.indexOf("lb_array(box_size)"), file + "\n" + text);
      int geost = text.indexOf("is_fixed(box_size)");
      assertTrue(geost < 0 || body < geost, file + "\n" + text);
    }
  }

  @Test
  void dagLibraryLeavesTheTailOfASelectedEdgeFree() throws IOException {
    // the standard fzn_dag has not ns[n] -> dist[n] = 0 and es[e] -> dist[from[e]] + 1 <=
    // dist[to[e]]: a selected edge selects its head but not its tail, while jacop_dag (Dag) selects
    // both, so dag([1], [2], [n1, n2], [e]) lost n1 = false, n2 = e = true (5 solutions, not 6)
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_dag.mzn"), StandardCharsets.UTF_8);
    assertTrue(text.contains("forall (e in index_set(es)) (es[e] -> ns[to[e]])"), text);
    assertTrue(
        text.contains("ns[n] \\/ exists (e in index_set(es) where from[e] = n) (es[e])"), text);
    assertTrue(text.contains("jacop_dag(from, to, tails, es, min(index_set(ns)))"), text);
    // the FlatZinc of that library for the example
    String model =
        "predicate jacop_dag(array [int] of int: from, array [int] of int: to,"
            + " array [int] of var bool: ns, array [int] of var bool: es, int: base);\n"
            + "var bool: n1 :: output_var;\nvar bool: n2 :: output_var;\nvar bool: e :: output_var;\n"
            + "var bool: t1;\n"
            + "constraint array_bool_or([n1, e], t1);\n"
            + "constraint bool_clause([n2], [e]);\n"
            + "constraint jacop_dag([1], [2], [t1, n2], [e], 1);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(6, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("n1 = false;\nn2 = true;\ne = true;"), out);
  }

  @Test
  void anEmptyArrayOfVariablesStandsForAnEmptyArrayOfIntegers() throws IOException {
    // MiniZinc 2.9.3 writes one empty array for all the empty arrays of a call: dag and connected
    // over two nodes and no edge stopped with "Argument 1 of constraint jacop_dag is not of type
    // array of int"; the standard decompositions have 4 and 2 solutions
    String[] graph = {"jacop_dag", "4", "jacop_connected", "2"};
    for (int k = 0; k < graph.length; k += 2) {
      String model =
          "predicate "
              + graph[k]
              + "(array [int] of int: from, array [int] of int: to,"
              + " array [int] of var bool: ns, array [int] of var bool: es, int: base);\n"
              + "var bool: a;\nvar bool: b;\n"
              + "array [1..2] of var bool: ns :: output_array([1..2]) = [a, b];\n"
              + "array [1..0] of var bool: es = [];\n"
              + "constraint "
              + graph[k]
              + "(es, [], ns, es, 1);\n"
              + "solve satisfy;\n";
      String out = run(model, "-a")[0];
      assertEquals(
          Integer.parseInt(graph[k + 1]), out.split("----------", -1).length - 1, graph[k] + out);
    }
  }

  @Test
  void aSpanningTreeOfAGraphWithoutNodesIsUnsatisfiable() throws IOException {
    // steiner and dsteiner with no node, and weighted_spanning_tree with N = 0, flatten to these
    // with JaCoP's library; the standard decomposition has a root in 1..0 and no solution, while
    // the front end stopped on "A linear constraint with a constant sum needs at least one
    // variable"; with one node the tree is that node alone (r is free for jacop_wst)
    String[] calls = {"jacop_wst(N,[],[],[],es,K)", "jacop_dwst(N,[],[],[],r,es,K)"};
    for (String call : calls) {
      for (int n = 0; n < 2; n++) {
        String model =
            "predicate jacop_wst(int: N, array [int] of int: from, array [int] of int: to,"
                + " array [int] of int: w, array [int] of var bool: es, var int: K);\n"
                + "predicate jacop_dwst(int: N, array [int] of int: from, array [int] of int: to,"
                + " array [int] of int: w, var int: r, array [int] of var bool: es, var int: K);\n"
                + "var 0..3: r :: output_var;\nvar 0..5: K :: output_var;\n"
                + "array [1..0] of var bool: es = [];\n"
                + "constraint "
                + call.replace("N", String.valueOf(n))
                + ";\nsolve satisfy;\n";
        String out = run(model, "-a")[0];
        int solutions = out.split("----------", -1).length - 1;
        assertEquals(n == 0, solutions == 0, call + " " + n + "\n" + out);
        assertTrue(n > 0 || out.contains("=====UNSATISFIABLE====="), out);
      }
    }
  }

  @Test
  void aSumOfHugeBoundsBeyondTheExactRangeCutsNoBoundOfItsTerms() throws IOException {
    // the bound propagation over the declared domains clamped the sum of the least terms of
    // a + b + c = 0 (-6e18) to -2.3e18 and took a <= 3e17 from it, so a = 1e9 * d >= 5e17 looked
    // impossible: =====UNSATISFIABLE===== for a model with the solution d = 1e9, a = 1e18,
    // b = c = -5e17, which narrowing to JaCoP's range cuts
    String model =
        "var -2000000000000000000..2000000000000000000: a :: output_var;\n"
            + "var -2000000000000000000..2000000000000000000: b :: output_var;\n"
            + "var -2000000000000000000..2000000000000000000: c :: output_var;\n"
            + "var 500000000..2000000000: d :: output_var;\n"
            + "constraint int_lin_eq([1,1,1],[a,b,c],0);\n"
            + "constraint int_lin_eq([1,-1000000000],[a,d],0);\n"
            + "solve satisfy;\n";
    String out = run(model)[0];
    assertFalse(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void anEmptyArrayOfAnotherTypeStandsForAnEmptyFloatOrSetArray() throws IOException {
    // an empty array of var bool, int or float stood for an empty array of float or set
    // variables only as the literal []: "Array identifier does not exist" for float arrays, a
    // NullPointerException for set arrays and "is not of its type" in a search annotation
    String head =
        "array [1..0] of var bool: ev = [];\narray [1..0] of int: ei = [];\n"
            + "array [1..0] of float: ef = [];\nvar 0.0..2.0: f :: output_var;\n"
            + "var set of 1..2: s :: output_var;\nvar 1..2: x :: output_var;\n"
            + "constraint set_card(s, x);\n";
    String[] calls = {
      "jacop_float_maximum(A, f)", "jacop_all_disjoint(A)", "float_lin_le(ef, A, 1.0)"
    };
    for (String call : calls) {
      for (String a : new String[] {"ev", "ei"}) {
        String withLiteral =
            run(head + "constraint " + call.replace("A", "[]") + ";\nsolve satisfy;\n")[0];
        String withArray =
            run(head + "constraint " + call.replace("A", a) + ";\nsolve satisfy;\n")[0];
        assertEquals(withLiteral, withArray, call + " " + a);
      }
    }
    String out =
        run(
            head
                + "solve :: seq_search([int_search(ef, input_order, indomain_min),"
                + " set_search(ev, input_order, indomain_min),"
                + " float_search(ei, 0.1, input_order, indomain_min),"
                + " int_search([x], input_order, indomain_min)]) satisfy;\n")[0];
    assertTrue(out.contains("x = 1;"), out);
  }

  @Test
  void increasingLibraryReifiesAnEmptyArrayAsTrue() throws IOException {
    // fzn_increasing_int, fzn_increasing_bool and fzn_strictly_increasing_int are JaCoP built-ins,
    // so a reified or negated use took the standard _reif predicates, which take
    // min(index_set(x)): undefined (false) for an empty array, so b <-> increasing([]) had no
    // solution with b = true and not increasing([]) held; the standard decompositions hold
    String[][] files = {
      {"fzn_increasing_int_reif.mzn", "x[i - 1] <= x[i]", "var int"},
      {"fzn_increasing_bool_reif.mzn", "x[i - 1] <= x[i]", "var bool"},
      {"fzn_strictly_increasing_int_reif.mzn", "x[i - 1] < x[i]", "var int"}
    };
    for (String[] f : files) {
      String text =
          Files.readString(
              Path.of("src/main/minizinc/org/jacop/minizinc/" + f[0]), StandardCharsets.UTF_8);
      assertTrue(
          text.contains(
              "b <-> forall (i in index_set(x) where i > min(index_set(x))) (" + f[1] + ");"),
          f[0] + "\n" + text);
      assertTrue(text.contains("array[int] of " + f[2] + ": x, var bool: b"), f[0] + "\n" + text);
    }
    // the FlatZinc of that library for b <-> increasing([x1, x2, x1]) /\ c <-> increasing([])
    String model =
        "var 0..2: x1 :: output_var;\nvar 0..2: x2 :: output_var;\n"
            + "var bool: b :: output_var;\nvar bool: c :: output_var = true;\n"
            + "var bool: r1;\nvar bool: r2;\n"
            + "constraint int_lin_le_reif([1, -1], [x1, x2], 0, r1);\n"
            + "constraint int_lin_le_reif([1, -1], [x2, x1], 0, r2);\n"
            + "constraint array_bool_and([r1, r2], b);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(9, out.split("----------", -1).length - 1, out);
    assertEquals(3, out.split("b = true;", -1).length - 1, out);
    assertEquals(9, out.split("c = true;", -1).length - 1, out);
    assertTrue(out.contains("x1 = 2;\nx2 = 2;\nb = true;"), out);
  }

  @Test
  void argSortLibraryKeepsTheStandardReification() throws IOException {
    // arg_sort.mzn includes fzn_arg_sort_int.mzn but not its _reif, and the JaCoP fzn_arg_sort_int
    // introduces free variables (the sorted copy and the positions): b <-> arg_sort(x, p) and
    // not arg_sort(x, p) aborted flattening with "free variable in non-positive context"
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_arg_sort_int.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(text.contains("include \"fzn_arg_sort_int_reif.mzn\";"), text);
    // the FlatZinc of that library for b <-> arg_sort([x1, x2], [p1, p2])
    String model =
        "predicate jacop_array_var_int_element_nonshifted(var int: idx, array [int] of var int: xs,"
            + " var int: y, int: min_index);\n"
            + "predicate bool_clause_reif(array [int] of var bool: as, array [int] of var bool: bs,"
            + " var bool: b);\n"
            + "var 0..1: x1 :: output_var;\nvar 0..1: x2 :: output_var;\n"
            + "var 1..2: p1 :: output_var;\nvar 1..2: p2 :: output_var;\n"
            + "var bool: b :: output_var;\n"
            + "var 0..1: y1;\nvar 0..1: y2;\nvar bool: r1;\nvar bool: r2;\nvar bool: r3;\n"
            + "var bool: r4;\nvar bool: r5;\n"
            + "array [1..2] of var int: x = [x1, x2];\n"
            + "constraint jacop_array_var_int_element_nonshifted(p1, x, y1, 1);\n"
            + "constraint jacop_array_var_int_element_nonshifted(p2, x, y2, 1);\n"
            + "constraint array_bool_and([r5, r1, r4], b);\n"
            + "constraint int_lin_le_reif([1, -1], [y1, y2], 0, r1);\n"
            + "constraint int_lin_le_reif([1, -1], [p1, p2], -1, r2);\n"
            + "constraint int_lin_ne_reif([1, -1], [y1, y2], 0, r3);\n"
            + "constraint bool_clause_reif([r2, r3], [], r4);\n"
            + "constraint int_lin_ne_reif([1, -1], [p1, p2], 0, r5);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(16, out.split("----------", -1).length - 1, out);
    assertEquals(4, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("x1 = 1;\nx2 = 0;\np1 = 2;\np2 = 1;\nb = true;"), out);
    assertTrue(out.contains("x1 = 0;\nx2 = 0;\np1 = 2;\np2 = 1;\nb = false;"), out);
  }

  @Test
  void maximumAndMinimumLibraryHaveAReification() throws IOException {
    // array_int_maximum and the other extrema are JaCoP built-ins without a reified version:
    // b -> maximum(m, x), which the standard library flattens, aborted flattening with
    // "'jacop_maximum' is used in a reified context but no reified version is available"
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/redefinitions-2.0.mzn"),
            StandardCharsets.UTF_8);
    for (String[] f :
        new String[][] {
          {"array_int_maximum_reif", "jacop_maximum(e, x)"},
          {"array_float_maximum_reif", "jacop_float_maximum(x, e)"},
          {"array_int_minimum_reif", "jacop_minimum(e, x)"},
          {"array_float_minimum_reif", "jacop_float_minimum(x, e)"}
        }) {
      int at = text.indexOf("predicate " + f[0] + "(");
      assertTrue(at >= 0, f[0] + "\n" + text);
      int end = text.indexOf("endif;", at);
      String body = text.substring(at, end);
      assertTrue(body.contains("if length(x) = 0 then\n      not b"), body);
      assertTrue(body.contains("constraint " + f[1] + "; } in (b <-> m = e)"), body);
    }
    // the FlatZinc of that library for b -> maximum(m, [x1, x2, x1])
    String model =
        "predicate jacop_maximum(var int: m, array [int] of var int: x);\n"
            + "var 0..1: x1 :: output_var;\nvar 0..2: x2 :: output_var;\n"
            + "var 0..2: m :: output_var;\nvar bool: b :: output_var;\n"
            + "var bool: r;\nvar int: e;\n"
            + "constraint bool_clause([r], [b]);\n"
            + "constraint jacop_maximum(e, [x1, x2, x1]);\n"
            + "constraint int_eq_reif(m, e, r);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(24, out.split("----------", -1).length - 1, out);
    assertEquals(6, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("x1 = 1;\nx2 = 0;\nm = 1;\nb = true;"), out);
    assertFalse(out.contains("x1 = 1;\nx2 = 0;\nm = 0;\nb = true;"), out);
  }

  @Test
  void regularSetLibraryHasAReification() throws IOException {
    // jacop_regular_set (regular over an input set, also the form of the DFA regular with enum
    // states and values) had no reified version: b -> regular(x, Q, S, d, q0, F), which the
    // standard library flattens, aborted with "'jacop_regular_set' is used in a reified context"
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_regular_set_reif.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(text.contains("predicate fzn_regular_set_reif("), text);
    assertTrue(text.contains("b <-> q0 in F"), text);
    assertTrue(text.contains("table([a[i], y, s], t) /\\ a[i + 1] = s * bool2int(in_s)"), text);
    assertTrue(text.contains("b <-> a[n] in F"), text);
    // the FlatZinc of that library for b <-> regular([x1, x2], 2, 2..3, d, 1, {1}) with
    // d = [|2, 0 |1, 2|]: only 2 2 is accepted
    String model =
        "predicate int_eq_imp(var int: a, var int: b, var bool: r);\n"
            + "predicate jacop_table_int(array [int] of var int: x, array [int] of int: t);\n"
            + "array [1..18] of int: t = [0,2,0,0,3,0,1,2,2,1,3,0,2,2,1,2,3,2];\n"
            + "var 1..3: x1 :: output_var;\nvar 1..3: x2 :: output_var;\n"
            + "var bool: b :: output_var;\n"
            + "var bool: in1;\nvar 2..3: y1;\nvar 0..2: s1;\nvar bool: d1;\nvar 0..1: i1;\n"
            + "var 0..2: a2;\n"
            + "var bool: in2;\nvar 2..3: y2;\nvar 0..2: s2;\nvar bool: d2;\nvar 0..1: i2;\n"
            + "var 0..2: a3;\n"
            + "constraint bool_clause([in1, d1], []);\n"
            + "constraint jacop_table_int([1, y1, s1], t);\n"
            + "constraint bool_clause([in2, d2], []);\n"
            + "constraint jacop_table_int([a2, y2, s2], t);\n"
            + "constraint int_eq_imp(y1, x1, in1);\n"
            + "constraint int_eq_imp(y2, x2, in2);\n"
            + "constraint set_in_reif(a3, 1..1, b);\n"
            + "constraint set_in_reif(x1, 2..3, in1);\n"
            + "constraint int_eq_imp(y1, 2, d1);\n"
            + "constraint bool2int(in1, i1);\n"
            + "constraint int_times(s1, i1, a2);\n"
            + "constraint set_in_reif(x2, 2..3, in2);\n"
            + "constraint int_eq_imp(y2, 2, d2);\n"
            + "constraint bool2int(in2, i2);\n"
            + "constraint int_times(s2, i2, a3);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(9, out.split("----------", -1).length - 1, out);
    assertEquals(1, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("x1 = 2;\nx2 = 2;\nb = true;"), out);
  }

  @Test
  void argMaxAndArgMinLibraryHaveAReification() throws IOException {
    // jacop_maximum_arg_int and the other arg extrema had no reified version: b -> maximum_arg(x,
    // i) and b <-> maximum_arg(x, i), which the standard library flattens, aborted flattening
    String[][] files = {
      {"fzn_arg_max_int.mzn", "fzn_maximum_arg_int_reif", "jacop_maximum_arg_int"},
      {"fzn_arg_max_bool.mzn", "fzn_maximum_arg_bool_reif", "jacop_maximum_arg_bool"},
      {"fzn_arg_min_int.mzn", "fzn_minimum_arg_int_reif", "jacop_minimum_arg_int"},
      {"fzn_arg_min_bool.mzn", "fzn_minimum_arg_bool_reif", "jacop_minimum_arg_bool"}
    };
    for (String[] f : files) {
      String text =
          Files.readString(
              Path.of("src/main/minizinc/org/jacop/minizinc/" + f[0]), StandardCharsets.UTF_8);
      assertTrue(text.contains("predicate " + f[1] + "("), f[0] + "\n" + text);
      assertTrue(
          text.contains("constraint " + f[2] + "(x, j, min(index_set(x)));"), f[0] + "\n" + text);
      assertTrue(text.contains("} in (b <-> i = j)"), f[0] + "\n" + text);
    }
    // the FlatZinc of that library for b <-> maximum_arg([x1, x2], i)
    String model =
        "predicate jacop_maximum_arg_int(array [int] of var int: x, var int: i, int: offset);\n"
            + "var 0..1: x1 :: output_var;\nvar 0..1: x2 :: output_var;\n"
            + "var 1..2: i :: output_var;\nvar bool: b :: output_var;\nvar 1..2: j;\n"
            + "constraint jacop_maximum_arg_int([x1, x2], j, 1);\n"
            + "constraint int_eq_reif(i, j, b);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(8, out.split("----------", -1).length - 1, out);
    assertEquals(4, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("x1 = 0;\nx2 = 1;\ni = 2;\nb = true;"), out);
    assertTrue(out.contains("x1 = 1;\nx2 = 1;\ni = 1;\nb = true;"), out);
  }

  @Test
  void cumulativesLibraryHasAReification() throws IOException {
    // cumulatives.mzn has no reified version and the JaCoP fzn_cumulatives calls
    // jacop_cumulatives or jacop_cumulative_optional: b -> cumulatives(...) and
    // b <-> cumulatives(...), which the standard library flattens, aborted flattening
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_cumulatives.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(text.contains("include \"fzn_cumulatives_reif.mzn\";"), text);
    String reif =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_cumulatives_reif.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(
        reif.contains(
            "b <-> fzn_cumulatives_decomp(start, duration, resource, machine, bound,"
                + " is_upper_bound);"),
        reif);
    // the FlatZinc of that library for b <-> cumulatives([s1, s2], [2, 1], [1, 1], [1, m2],
    // [1, 1], true): the tasks overlap iff s1 <= s2 <= s1 + 1, which only machine 2 allows
    String model =
        "predicate jacop_array_var_int_element_nonshifted(var int: idx, array [int] of var int: xs,"
            + " var int: y, int: min_index);\n"
            + "var 0..1: s1 :: output_var;\nvar 0..1: s2 :: output_var;\n"
            + "var 1..2: m2 :: output_var;\n"
            + "var bool: r1;\nvar bool: r2;\nvar bool: r3;\nvar bool: r4;\nvar 0..1: i4;\n"
            + "var bool: r5;\nvar bool: r6;\nvar bool: r7;\nvar bool: r8;\nvar 0..1: i8;\n"
            + "var bool: r9;\nvar bool: b :: output_var;\n"
            + "constraint jacop_array_var_int_element_nonshifted(m2, [1, 1], 1, 1);\n"
            + "constraint int_lin_le_reif([1, -1], [s2, s1], 0, r1);\n"
            + "constraint int_lin_le_reif([-1, 1], [s2, s1], 0, r2);\n"
            + "constraint int_eq_reif(m2, 1, r3);\n"
            + "constraint array_bool_and([r1, r2, r3], r4);\n"
            + "constraint bool2int(r4, i4);\n"
            + "constraint int_le_reif(i4, 0, r5);\n"
            + "constraint int_lin_le_reif([1, -1], [s1, s2], 0, r6);\n"
            + "constraint int_lin_le_reif([-1, 1], [s1, s2], 1, r7);\n"
            + "constraint array_bool_and([r3, r6, r7], r8);\n"
            + "constraint bool2int(r8, i8);\n"
            + "constraint int_le_reif(i8, 0, r9);\n"
            + "constraint array_bool_and([r5, r9], b);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(8, out.split("----------", -1).length - 1, out);
    assertEquals(5, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("s1 = 0;\ns2 = 1;\nm2 = 1;\nb = false;"), out);
    assertTrue(out.contains("s1 = 1;\ns2 = 0;\nm2 = 1;\nb = true;"), out);
  }

  @Test
  void allDifferentOfOptionalIntegersLibraryHasAReification() throws IOException {
    // all_different.mzn includes no reified version for optional integers and the JaCoP
    // fzn_all_different_int_opt calls jacop_alldifferent_opt: b -> all_different(x) and
    // b <-> all_different(x) with absent values, which the standard library flattens, aborted
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_all_different_int_opt.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(text.contains("include \"fzn_all_different_int_opt_reif.mzn\";"), text);
    String reif =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_all_different_int_opt_reif.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(reif.contains("} in b <-> alldifferent_except(xx, {dummy})"), reif);
    assertTrue(reif.contains("} in b <-> alldifferent_except_0(xx)"), reif);
    // the FlatZinc of that library for b <-> all_different([o, x]) with o an optional 0..1
    // (occurs oc, value ov; an absent o takes -1)
    String model =
        "predicate int_eq_imp(var int: a, var int: b, var bool: r);\n"
            + "predicate jacop_if_then_else_int(array [int] of var bool: c,"
            + " array [int] of var int: x, var int: y);\n"
            + "var 0..1: x :: output_var;\nvar bool: oc :: output_var;\n"
            + "var 0..1: ov :: output_var;\nvar bool: z;\nvar -1..1: y;\n"
            + "var bool: b :: output_var;\n"
            + "constraint bool_clause([oc, z], []);\n"
            + "constraint jacop_if_then_else_int([oc, true], [ov, -1], y);\n"
            + "constraint int_eq_imp(ov, 0, z);\n"
            + "constraint int_lin_ne_reif([1, -1], [y, x], 0, b);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(6, out.split("----------", -1).length - 1, out);
    assertEquals(4, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("x = 1;\noc = true;\nov = 1;\nb = false;"), out);
    assertTrue(out.contains("x = 1;\noc = false;\nov = 0;\nb = true;"), out);
  }

  @Test
  void symmetricAllDifferentLibraryReifiesTheRangeOfTheValues() throws IOException {
    // fzn_symmetric_all_different is a JaCoP built-in, so a reified or negated use took the
    // standard _reif, which leaves out that every x[i] is an index of x: not
    // symmetric_all_different([0]) had no solution, and b <-> symmetric_all_different([x1, x2])
    // made b true for x1 = 0, x2 = 2
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_symmetric_all_different_reif.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(
        text.contains(
            "b <-> (forall (i in index_set(x)) (x[i] in index_set(x)) /\\ all_different(x) /\\"),
        text);
    // the FlatZinc of that library for b <-> symmetric_all_different([x1, x2])
    String model =
        "predicate bool_clause_reif(array [int] of var bool: as, array [int] of var bool: bs,"
            + " var bool: b);\n"
            + "var 0..2: x1 :: output_var;\nvar 1..2: x2 :: output_var;\n"
            + "var bool: b :: output_var;\n"
            + "var bool: r1;\nvar bool: r2;\nvar bool: r3;\nvar bool: r4;\nvar bool: r5;\n"
            + "var bool: r6;\nvar bool: r7;\nvar bool: r8;\n"
            + "constraint array_bool_and([r1, r8, r4, r7], b);\n"
            + "constraint set_in_reif(x1, 1..2, r1);\n"
            + "constraint int_eq_reif(x2, 1, r2);\n"
            + "constraint int_ne_reif(x1, 2, r3);\n"
            + "constraint bool_clause_reif([r2, r3], [], r4);\n"
            + "constraint int_eq_reif(x1, 2, r5);\n"
            + "constraint int_ne_reif(x2, 1, r6);\n"
            + "constraint bool_clause_reif([r5, r6], [], r7);\n"
            + "constraint int_lin_ne_reif([1, -1], [x1, x2], 0, r8);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(6, out.split("----------", -1).length - 1, out);
    assertEquals(2, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("x1 = 0;\nx2 = 2;\nb = false;"), out);
    assertTrue(out.contains("x1 = 2;\nx2 = 1;\nb = true;"), out);
  }

  @Test
  void argSortLibraryReifiesTheRangeOfThePositions() throws IOException {
    // the standard fzn_arg_sort_int_reif implies p[j] in index_set(x) only through x[p[j]], which
    // it does not use for one element: b <-> arg_sort([x1], [p1]) was true for every p1 and not
    // arg_sort([x1], [p1]) had no solution, while the JaCoP positive predicate requires p1 = 1
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_arg_sort_int_reif.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(text.contains("b <-> (forall (j in index_set(p)) (p[j] in index_set(x)) /\\"), text);
    // the FlatZinc of that library for b <-> arg_sort([x1], [p1])
    String model =
        "var 0..2: x1 :: output_var;\nvar 0..2: p1 :: output_var;\nvar bool: b :: output_var;\n"
            + "constraint set_in_reif(p1, 1..1, b);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(9, out.split("----------", -1).length - 1, out);
    assertEquals(3, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("x1 = 2;\np1 = 0;\nb = false;"), out);
    assertTrue(out.contains("x1 = 2;\np1 = 1;\nb = true;"), out);
  }

  @Test
  void floatAndSetIncreasingLibraryHoldsForAnEmptyArray() throws IOException {
    // the standard increasing and strictly_increasing of floats and sets (positive, except
    // increasing of floats, and reified) take min(index_set(x)), undefined for an empty array:
    // strictly_increasing of an empty float or set array and b <-> increasing([]) were
    // unsatisfiable
    String dir = "src/main/minizinc/org/jacop/minizinc/";
    for (String name :
        new String[] {
          "fzn_increasing_float_reif",
          "fzn_strictly_increasing_float",
          "fzn_strictly_increasing_float_reif",
          "fzn_increasing_set",
          "fzn_increasing_set_reif",
          "fzn_strictly_increasing_set",
          "fzn_strictly_increasing_set_reif"
        }) {
      String text = Files.readString(Path.of(dir + name + ".mzn"), StandardCharsets.UTF_8);
      assertTrue(text.contains("forall (i in index_set(x) where i > min(index_set(x)))"), text);
    }
    // the FlatZinc of that library for b <-> strictly_increasing([s1, s2]),
    // e <-> strictly_increasing of an empty set array and g <-> increasing of an empty float array
    String model =
        "var set of 1..2: s1 :: output_var;\nvar set of 0..2: s2 :: output_var;\n"
            + "var bool: r;\nvar bool: e :: output_var = true;\nvar bool: g :: output_var = true;\n"
            + "var bool: b :: output_var = r;\n"
            + "constraint set_lt_reif(s1, s2, r);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(32, out.split("----------", -1).length - 1, out);
    assertEquals(10, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("s1 = 1..1;\ns2 = 0..0;\ne = true;\ng = true;\nb = false;"), out);
    assertTrue(out.contains("s1 = 1..1;\ns2 = 2..2;\ne = true;\ng = true;\nb = true;"), out);
  }

  @Test
  void slidingSumLibraryReifiesTheWindowsOnly() throws IOException {
    // the standard fzn_sliding_sum_reif reads S[lx - 1] = 0 /\\ (definition of S) /\\ b <->
    // windows,
    // and /\\ binds tighter than <->: the partial sums S were free to make b anything, so
    // b <-> sliding_sum(1, 2, 2, [a, c]) had all 18 assignments and not sliding_sum(...) all 9;
    // sliding_sum of an empty array, which has no window, was unsatisfiable
    String dir = "src/main/minizinc/org/jacop/minizinc/";
    String text =
        Files.readString(Path.of(dir + "fzn_sliding_sum_reif.mzn"), StandardCharsets.UTF_8);
    assertTrue(text.contains("(b <-> forall (i in lx - 1..ux - seq)"), text);
    assertTrue(text.contains("if length(vs) = 0 then\n      b\n"), text);
    text = Files.readString(Path.of(dir + "fzn_sliding_sum.mzn"), StandardCharsets.UTF_8);
    assertTrue(text.contains("if length(vs) = 0 then\n      true\n"), text);
    // the FlatZinc of that library for b <-> sliding_sum(1, 2, 2, [a, c])
    String model =
        "var 0..2: a :: output_var;\nvar 0..2: c :: output_var;\nvar 0..4: s;\n"
            + "var bool: r1;\nvar bool: r2;\nvar bool: r3;\nvar bool: b :: output_var = r3;\n"
            + "constraint int_lin_eq([1, -1, -1], [s, c, a], 0);\n"
            + "constraint int_lin_le_reif([-1], [s], -1, r1);\n"
            + "constraint int_lin_le_reif([1], [s], 2, r2);\n"
            + "constraint array_bool_and([r1, r2], r3);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(9, out.split("----------", -1).length - 1, out);
    assertEquals(5, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("a = 0;\nc = 0;\nb = false;"), out);
    assertTrue(out.contains("a = 2;\nc = 0;\nb = true;"), out);
    assertTrue(out.contains("a = 2;\nc = 1;\nb = false;"), out);
  }

  @Test
  void allDifferentOptLibraryReifiesUnboundedValues() throws IOException {
    // the reified all_different of optional integers stood absent values in for lb_array(x) - 1,
    // which aborted flattening ("arithmetic operation on infinite value") for var opt int
    // without bounds, while the positive constraint flattens; such values are compared pairwise
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_all_different_int_opt_reif.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(text.contains("if had_zero(x) /\\ lb_array(x) = -infinity then"), text);
    assertTrue(
        text.contains("(occurs(x[i]) /\\ occurs(x[j]) -> deopt(x[i]) != deopt(x[j]))"), text);
    // the FlatZinc of that library for b <-> all_different([x1, x2]) over var opt int, with the
    // values narrowed to -1..1 to enumerate them
    String model =
        "predicate int_eq_imp(var int: a, var int: b, var bool: r);\n"
            + "predicate bool_clause_reif(array [int] of var bool: as, array [int] of var bool: bs,"
            + " var bool: b);\n"
            + "var bool: o1 :: output_var;\nvar -1..1: v1 :: output_var;\n"
            + "var bool: o2 :: output_var;\nvar -1..1: v2 :: output_var;\n"
            + "var bool: a1;\nvar bool: a2;\nvar bool: r;\nvar bool: s;\n"
            + "var bool: b :: output_var = s;\n"
            + "constraint bool_clause([o1, a1], []);\n"
            + "constraint bool_clause([o2, a2], []);\n"
            + "constraint int_eq_imp(v1, 0, a1);\n"
            + "constraint int_eq_imp(v2, 0, a2);\n"
            + "constraint int_lin_ne_reif([1, -1], [v1, v2], 0, r);\n"
            + "constraint bool_clause_reif([r], [o1, o2], s);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(16, out.split("----------", -1).length - 1, out);
    assertEquals(13, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("o1 = true;\nv1 = 1;\no2 = true;\nv2 = 1;\nb = false;"), out);
    assertTrue(out.contains("o1 = false;\nv1 = 0;\no2 = true;\nv2 = 1;\nb = true;"), out);
  }

  @Test
  void spanAndAlternativeLibraryReifyAllTasksAbsent() throws IOException {
    // the standard fzn_span_reif and fzn_alternative_reif take min(s) and max(...), which are not
    // absent when every task is absent, so b <-> span(s0, d0, [s1], [1]) was false for s0 and s1
    // absent and d0 = 0, where the positive span holds (and they abort for no task)
    String dir = "src/main/minizinc/org/jacop/minizinc/";
    String text = Files.readString(Path.of(dir + "fzn_span_reif.mzn"), StandardCharsets.UTF_8);
    assertTrue(text.contains("b <-> jacop_spans(s0, d0, s, d);"), text);
    text = Files.readString(Path.of(dir + "fzn_alternative_reif.mzn"), StandardCharsets.UTF_8);
    assertTrue(text.contains("= occurs(s0) /\\ jacop_spans(s0, d0, s, d));"), text);
    // the FlatZinc of that library for b <-> span(s0, d0, [s1], [1]) over var opt 0..1, where
    // pi says si occurs and vi is its value (0 when absent)
    String model =
        "predicate int_eq_imp(var int: a,var int: b,var bool: r);\n"
            + "predicate bool_clause_reif(array [int] of var bool: as,array [int] of var bool: bs,var bool: b);\n"
            + "array [1..2] of int: c2 = [1,-1];\n"
            + "array [1..3] of int: c3 = [1,-1,-1];\n"
            + "var 0..1: d0 :: output_var;\n"
            + "var bool: p0  :: output_var;\n"
            + "var 0..1: v0  :: output_var;\n"
            + "var bool: r21;\n"
            + "var bool: p1  :: output_var;\n"
            + "var 0..1: v1  :: output_var;\n"
            + "var bool: r25;\n"
            + "var bool: r27;\n"
            + "var bool: r29;\n"
            + "var bool: r30;\n"
            + "var bool: r32;\n"
            + "var bool: r37;\n"
            + "var bool: r38;\n"
            + "var bool: r39;\n"
            + "var bool: r40;\n"
            + "var bool: r42;\n"
            + "var bool: r44;\n"
            + "var bool: r45;\n"
            + "var bool: r46;\n"
            + "var bool: b :: output_var = r46;\n"
            + "constraint bool_clause([p0,r21],[]);\n"
            + "constraint bool_clause([p1,r25],[]);\n"
            + "constraint int_eq_imp(v0,0,r21);\n"
            + "constraint int_eq_imp(v1,0,r25);\n"
            + "constraint bool_eq_reif(p0,p1,r27);\n"
            + "constraint int_eq_reif(d0,0,r29);\n"
            + "constraint bool_clause_reif([p0,r29],[],r30);\n"
            + "constraint int_lin_le_reif(c2,[v0,v1],0,r32);\n"
            + "constraint int_lin_le_reif(c3,[v1,v0,d0],-1,r37);\n"
            + "constraint array_bool_and([r32,r37],r38);\n"
            + "constraint bool_clause_reif([r38],[p1],r39);\n"
            + "constraint int_eq_reif(v1,v0,r40);\n"
            + "constraint int_lin_eq_reif(c3,[v1,v0,d0],-1,r42);\n"
            + "constraint array_bool_and([p1,r39,r40,r42],r44);\n"
            + "constraint bool_clause_reif([r44],[p0],r45);\n"
            + "constraint array_bool_and([r27,r30,r45],r46);\n"
            + "solve  satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(18, out.split("----------", -1).length - 1, out);
    assertEquals(3, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("d0 = 0;\np0 = false;\nv0 = 0;\np1 = false;\nv1 = 0;\nb = true;"), out);
    assertTrue(out.contains("d0 = 1;\np0 = true;\nv0 = 0;\np1 = true;\nv1 = 0;\nb = true;"), out);
    assertTrue(
        out.contains("d0 = 1;\np0 = false;\nv0 = 0;\np1 = false;\nv1 = 0;\nb = false;"), out);
  }

  @Test
  void globalCardinalityLibraryReifiesARepeatedCoverValue() throws IOException {
    // the standard reified global_cardinality adds length(x) >= sum(counts) and the reified
    // global_cardinality_low_up_closed length(x) in sum(lbound)..sum(ubound), which are false
    // when a value is repeated in cover: b <-> global_cardinality([x1], [0, 0], [1, 1]) was false
    // for x1 = 0, where JaCoP's positive constraint, which counts the value once, holds
    String dir = "src/main/minizinc/org/jacop/minizinc/";
    String text =
        Files.readString(Path.of(dir + "fzn_global_cardinality_reif.mzn"), StandardCharsets.UTF_8);
    assertTrue(
        text.contains("b <-> forall (i in index_set(cover)) (count(x, cover[i], counts[i]));"),
        text);
    text =
        Files.readString(
            Path.of(dir + "fzn_global_cardinality_low_up_closed_reif.mzn"), StandardCharsets.UTF_8);
    assertTrue(text.contains("global_cardinality_low_up(x, cover, lbound, ubound));"), text);
    assertFalse(text.contains("length(x) in sum(lbound)..sum(ubound)\n"), text);
    // the FlatZinc of that library for b <-> global_cardinality([x1], [0, 0], [c1, c2])
    String model =
        "predicate jacop_count_reif(array [int] of var int: x, int: y, var int: c, var bool: b);\n"
            + "var 0..1: x1 :: output_var;\nvar 0..2: c1 :: output_var;\n"
            + "var 0..2: c2 :: output_var;\nvar bool: b :: output_var;\n"
            + "var bool: r1;\nvar bool: r2;\n"
            + "constraint jacop_count_reif([x1], 0, c1, r1);\n"
            + "constraint jacop_count_reif([x1], 0, c2, r2);\n"
            + "constraint array_bool_and([r1, r2], b);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(18, out.split("----------", -1).length - 1, out);
    assertEquals(2, out.split("b = true;", -1).length - 1, out);
    assertTrue(out.contains("x1 = 0;\nc1 = 1;\nc2 = 1;\nb = true;"), out);
    assertTrue(out.contains("x1 = 1;\nc1 = 0;\nc2 = 0;\nb = true;"), out);
  }

  @Test
  void satClausesAddedAfterTheFirstPropagationAreChecked() throws IOException {
    // -sat: posting not c0 -> 6 v1 - 2 v0 <= 1 (the control e0 inlined) fixes c0 before the xor is
    // translated, so the xor of four c0 became the unit clauses t and not t of a fresh Boolean t;
    // the SAT wrapper had already run and nothing woke it, so c0 = true was printed as a solution
    String model =
        "var {-2,1}: v0 :: output_var;\nvar {1,2,4}: v1 :: output_var;\n"
            + "var bool: c0 :: output_var;\nvar bool: e0;\n"
            + "constraint int_lin_le_imp([6,-2], [v1,v0], 1, e0);\n"
            + "constraint bool_clause([e0,c0], []);\n"
            + "constraint array_bool_xor([c0,c0,c0,c0]);\n"
            + "solve satisfy;\n";
    for (String[] options : new String[][] {{"-sat"}, {"-sat", "-f"}, {}}) {
      String[] out = run(model, options);
      assertEquals("[] =====UNSATISFIABLE=====", normalised(out[0], false), out[1]);
    }
  }

  @Test
  void enumerationHandedOverByLcgPrintsEachOutputOnce() throws IOException {
    // -a under LCG: after 1000 solutions with fewer conflicts, the annotation's search without
    // learning enumerates the rest; it labels the hidden h, so without distinctOutputs it printed
    // outputs twice (once with h = false, once with h = true)
    StringBuilder model = new StringBuilder("var bool: h;\n");
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < 11; i++) {
      model.append("var bool: x").append(i).append(" :: output_var;\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
    }
    model.append("constraint bool_clause([x0,h],[]);\n");
    model.append("solve :: bool_search([h,").append(xs);
    model.append("], input_order, indomain_min, complete) satisfy;\n");
    String out = run(model.toString(), "--lcg", "on", "-a")[0];
    String[] solutions = out.split("----------", -1);
    assertEquals(2049, solutions.length, tail(out));
    assertEquals(2048, new HashSet<>(Arrays.asList(solutions).subList(0, 2048)).size(), tail(out));
    assertTrue(out.contains("=========="), tail(out));
  }

  @Test
  void statisticsCountTheSolutionsLcgPrintedBeforeHandingTheEnumerationOver() throws IOException {
    // -a -s under LCG: after 1000 solutions with fewer conflicts, free search without learning
    // enumerates the rest; solutions= gave free search's own 536, not the 1536 printed
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 11; i++) {
      model.append("var bool: x").append(i).append(" :: output_var;\n");
    }
    model.append("constraint bool_clause([x0,x1],[]);\nsolve satisfy;\n");
    String out = run(model.toString(), "--lcg", "on", "-a", "-s")[0];
    assertEquals(1537, out.split("----------", -1).length, tail(out));
    assertTrue(out.contains("%%%mzn-stat: lcgEnumHandedOver=1000"), tail(out));
    assertTrue(out.contains("%%%mzn-stat: solutions=1536\n"), tail(out));
  }

  @Test
  void balanceTotalBeyondMaxIntIsNotCut() throws IOException {
    // sum |3 * y[i] - 450M| <= 1e9 (or = 900M) with sum(y) = 450M: the balance detector made the
    // total a new variable bounded by min(1e9, MAX_INT), so sums of terms in (2^29, 1e9] were cut
    // (1 solution instead of 7, and UNSAT instead of 6 for the equation)
    StringBuilder model = new StringBuilder();
    for (int i = 1; i <= 3; i++) {
      model.append("var {0,150000000,300000000}: y").append(i).append(" :: output_var;\n");
      model.append("var -450000000..450000000: d").append(i).append(";\n");
      model.append("var 0..450000000: t").append(i).append(";\n");
    }
    model.append("constraint int_lin_eq([1,1,1],[y1,y2,y3],450000000);\n");
    for (int i = 1; i <= 3; i++) {
      model.append("constraint int_lin_eq([3,-1],[y").append(i).append(",d").append(i);
      model.append("],450000000);\nconstraint int_abs(d").append(i).append(",t").append(i);
      model.append(");\n");
    }
    String le = model + "constraint int_lin_le([1,1,1],[t1,t2,t3],1000000000);\nsolve satisfy;\n";
    String eq = model + "constraint int_lin_eq([1,1,1],[t1,t2,t3],900000000);\nsolve satisfy;\n";
    String out = run(le, "-a")[0];
    assertEquals(8, out.split("----------", -1).length, out);
    assertTrue(out.contains("=========="), out);
    out = run(eq, "-a")[0];
    assertEquals(7, out.split("----------", -1).length, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void increasingSumBoundBeyondMaxIntIsNotCut() throws IOException {
    // x1 <= x2 <= x3, x1 + x2 + x3 <= 800M: the increasing detector made the sum a new variable
    // bounded by min(800M, MAX_INT), which cut the sums in (2^29, 800M] (4 solutions instead of 8)
    String model =
        "var {0,250000000,300000000}: x1 :: output_var;\n"
            + "var {0,250000000,300000000}: x2 :: output_var;\n"
            + "var {0,250000000,300000000}: x3 :: output_var;\n"
            + "constraint int_le(x1,x2);\nconstraint int_le(x2,x3);\n"
            + "constraint int_lin_le([1,1,1],[x1,x2,x3],800000000);\nsolve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(9, out.split("----------", -1).length, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void circuitCostBoundBeyondMaxIntIsNotCut() throws IOException {
    // a circuit of 3 whose costs add up to 400M + 20 or to 600M, at most 700M: the circuit cost
    // detector bounded the new cost variable by min(700M, MAX_INT) and lost the tour of 600M
    String model =
        "predicate jacop_circuit(array [int] of var int: x);\n"
            + "array [1..3] of int: w1 = [0,200000000,10];\n"
            + "array [1..3] of int: w2 = [10,0,200000000];\n"
            + "array [1..3] of int: w3 = [200000000,10,0];\n"
            + "var 1..3: s1 :: output_var;\nvar 1..3: s2 :: output_var;\n"
            + "var 1..3: s3 :: output_var;\n"
            + "var 0..200000000: c1;\nvar 0..200000000: c2;\nvar 0..200000000: c3;\n"
            + "constraint jacop_circuit([s1,s2,s3]);\n"
            + "constraint array_int_element(s1,w1,c1);\n"
            + "constraint array_int_element(s2,w2,c2);\n"
            + "constraint array_int_element(s3,w3,c3);\n"
            + "constraint int_lin_le([1,1,1],[c1,c2,c3],700000000);\nsolve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(3, out.split("----------", -1).length, out);
    assertTrue(out.contains("=========="), out);
    // the same with costs of -200M and a bound of -100: the lower end of the new variable was
    // clamped at MIN_INT, which cut the tour of -600M (UNSAT instead of 1 solution)
    String negative =
        model
            .replace("200000000", "-200000000")
            .replace("var 0..-200000000", "var -200000000..10")
            .replace("700000000", "-100");
    out = run(negative, "-a")[0];
    assertEquals(2, out.split("----------", -1).length, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void deviationAndSpreadOfAnEmptyArrayHaveCostZero() throws IOException {
    // deviation(e, s, d) and spread(e, s, d) of an empty array flatten to these; the front end
    // stopped with "Balancing constraint needs at least one variable" and printed no status,
    // while the sum of no terms is 0 and so is their cost
    for (String p : new String[] {"jacop_deviation", "jacop_spread"}) {
      String model =
          "predicate "
              + p
              + "(array [int] of var int: x, int: a, int: b, int: s, var int: d);\n"
              + "var 1..3: x :: output_var;\nvar 0..3: d :: output_var;\n"
              + "array [1..0] of var int: e = [];\n"
              + "constraint "
              + p
              + "(e, 0, S, S, d);\nsolve satisfy;\n";
      String out = run(model.replace("S", "0"), "-a")[0];
      assertEquals(4, out.split("----------", -1).length, p + out);
      assertTrue(out.contains("d = 0;") && out.contains("=========="), out);
      out = run(model.replace("S", "1"), "-a")[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), p + out);
    }
  }

  @Test
  void deviationAndSpreadAcceptAMultiplierThatIsNotPositive() throws IOException {
    // the general forms deviation(x, a, b, s, d) and spread(x, a, b, s, d) stopped with
    // "Balancing constraint needs a positive multiplier a" for a <= 0; |a x - b| is |-a x + b|,
    // and with a = 0 every term costs |b| (or b^2); brute force: x1 + x2 = 2 over -1..3 has 5
    // solutions, with costs 8, 6, 6, 6, 8 for a = -2, b = 1 (spread 50, 26, 18, 26, 50), and all 8
    // (spread 32) for a = 0, b = -4
    String[][] cases = {
      {"jacop_deviation", "-2", "1", "7"}, {"jacop_spread", "-2", "1", "26"},
      {"jacop_deviation", "0", "-4", "8"}, {"jacop_spread", "0", "-4", "32"}
    };
    int[] solutions = {2, 4, 5, 5};
    for (int k = 0; k < cases.length; k++) {
      String model =
          "predicate "
              + cases[k][0]
              + "(array [int] of var int: x, int: a, int: b, int: s, var int: d);\n"
              + "var -1..3: x1 :: output_var;\nvar -1..3: x2 :: output_var;\n"
              + "var 0..100: d :: output_var;\n"
              + "constraint int_le("
              + cases[k][3]
              + ", d);\nconstraint "
              + cases[k][0]
              + "([x1, x2], "
              + cases[k][1]
              + ", "
              + cases[k][2]
              + ", 2, d);\nsolve satisfy;\n";
      String out = run(model, "-a")[0];
      assertEquals(
          solutions[k] + 1, out.split("----------", -1).length, String.join(" ", cases[k]) + out);
      assertTrue(out.contains("=========="), out);
    }
  }

  @Test
  void valueBasedSoftGccCostsASoftCounterAboveTheNumberOfVariables() throws IOException {
    // soft_global_cardinality_int(x, values, hc, sc, cost) with one variable x and a soft counter
    // that may be 2: the flow network sent back at most n per counted value from the sink, and
    // the decomposition of a repeated value bounded each cost by n, so the assignments with
    // sc = 2 and cost |count - 2| = 2 were lost; brute force: 12 solutions each
    String head =
        "predicate jacop_softgcc(array [int] of var int: x, array [int] of int: values,"
            + " array [int] of var int: hc, array [int] of var int: sc, var int: cost);\n"
            + "var 0..3: x :: output_var;\nvar 0..1: h1 :: output_var;\n"
            + "var 0..1: h2 :: output_var;\nvar 0..2: s1 :: output_var;\n"
            + "var 0..2: s2 :: output_var;\nvar 0..9: cost :: output_var;\n"
            + "constraint int_eq(h1, h2);\nconstraint int_eq(s1, s2);\n";
    String out =
        run(head + "constraint jacop_softgcc([x], [2], [h1], [s1], cost);\nsolve satisfy;\n", "-a")[
            0];
    assertEquals(13, out.split("----------", -1).length, out);
    assertTrue(out.contains("=========="), out);
    out =
        run(
            head
                + "constraint jacop_softgcc([x], [2, 2], [h1, h2], [s1, s2], cost);\n"
                + "solve satisfy;\n",
            "-a")[0];
    assertEquals(13, out.split("----------", -1).length, out);
    assertTrue(out.contains("cost = 4;") && out.contains("=========="), out);
  }

  @Test
  void listsDifferDetectorKeepsAListOfConstantsComparedWithItself() throws IOException {
    // the short table [p, p] says that the list [p] of a constant differs from itself, which no
    // row allows; the lists differ detector read it as a pair of lists that differ, counted the
    // pair of [p] with itself as the third edge between [p], [x] and [y], and posted one
    // AllDifferentLists over the three lists, which drops the false table and adds x != y:
    // x = 1, y = 2 was printed although no solution exists
    String head =
        "predicate jacop_short_table_int(array [int] of var int: x, array [int] of int: t,"
            + " int: star);\nvar {0}: p :: output_var;\nvar 0..2: x :: output_var;\n"
            + "var 0..2: y :: output_var;\n"
            + "constraint jacop_short_table_int([p,x],[0,1,0,2],-1);\n"
            + "constraint jacop_short_table_int([p,y],[0,1,0,2],-1);\n";
    String out =
        run(head + "constraint jacop_short_table_int([p,p],[1,0],-1);\nsolve satisfy;\n", "-a")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void progressionTilingReadsTheFirstIndexOfEachCoverElement() throws IOException {
    // three progressions s + g, whose cells are marked 1, 2 and 3 in c by element constraints:
    // the first and third from index 0, the second from index 1, so a cell of the second can be
    // one of the others; the tiling detector took the marks as one cover and posted that all the
    // cells differ: =====UNSATISFIABLE===== instead of the one solution of the brute force
    String model =
        "predicate jacop_strictly_increasing(array [int] of var int: x);\n"
            + "predicate jacop_alldiff(array [int] of var int: x);\n"
            + "predicate jacop_array_var_int_element_nonshifted(var int: idx, array [int] of var int: xs, var int: y, int: min_index);\n"
            + "var 0..5: s0 :: output_var;\n"
            + "var 0..5: s1 :: output_var;\n"
            + "var 0..5: s2 :: output_var;\n"
            + "var 1..5: g0 :: output_var;\n"
            + "var 1..5: g1 :: output_var;\n"
            + "var 1..5: g2 :: output_var;\n"
            + "var 0..5: t0 :: output_var;\n"
            + "var 0..5: t1 :: output_var;\n"
            + "var 0..5: t2 :: output_var;\n"
            + "var 1..3: c0 :: output_var;\n"
            + "var 1..3: c1 :: output_var;\n"
            + "var 1..3: c2 :: output_var;\n"
            + "var 1..3: c3 :: output_var;\n"
            + "var 1..3: c4 :: output_var;\n"
            + "var 1..3: c5 :: output_var;\n"
            + "array [1..6] of var int: c = [c0,c1,c2,c3,c4,c5];\n"
            + "constraint jacop_strictly_increasing([s0,s1,s2]);\n"
            + "constraint jacop_alldiff([g0,g1,g2]);\n"
            + "constraint int_lin_eq([1,-1,-1],[t0,s0,g0],0);\n"
            + "constraint int_lin_eq([1,-1,-1],[t1,s1,g1],0);\n"
            + "constraint int_lin_eq([1,-1,-1],[t2,s2,g2],0);\n"
            + "constraint jacop_array_var_int_element_nonshifted(s0,c,1,0);\n"
            + "constraint jacop_array_var_int_element_nonshifted(t0,c,1,0);\n"
            + "constraint array_var_int_element(s1,c,2);\n"
            + "constraint array_var_int_element(t1,c,2);\n"
            + "constraint jacop_array_var_int_element_nonshifted(s2,c,3,0);\n"
            + "constraint jacop_array_var_int_element_nonshifted(t2,c,3,0);\n"
            + "solve satisfy;\n";
    String out = run(model, "-a")[0];
    assertEquals(2, out.split("----------", -1).length, out);
    assertTrue(out.contains("t1 = 3;") && out.contains("=========="), out);
  }

  @Test
  void deviationAndSpreadAcceptANegativeMultiplierWithMinValue() throws IOException {
    // a < 0 was mapped to -a and -b, which an int cannot hold for a or b = -2^31, so these stopped
    // with "Balancing constraint needs a positive multiplier a"; brute force over -1..6 with
    // x1 + x2 = s: one solution each (|-4e8 * 5 + 2^31| = 147483648), none for the last case
    String[][] cases = {
      {"jacop_deviation", "-400000000", "-2147483648", "10", "x1 = 5;", "d = 294967296;"},
      {"jacop_spread", "-2147483647", "-2147483648", "2", "x1 = 1;", "d = 2;"},
      {"jacop_deviation", "-2147483648", "-2147483648", "2", "x1 = 1;", "d = 0;"},
      {"jacop_spread", "-2147483648", "5", "0", "x1 = 0;", "d = 50;"},
      {"jacop_deviation", "-2147483648", "5", "1", "", ""}
    };
    for (String[] c : cases) {
      String model =
          "predicate "
              + c[0]
              + "(array [int] of var int: x, int: a, int: b, int: s, var int: d);\n"
              + "var -1..6: x1 :: output_var;\nvar -1..6: x2 :: output_var;\n"
              + "var 0..536870909: d :: output_var;\nconstraint "
              + String.format(
                  "%s([x1, x2], %s, %s, %s, d);\nsolve satisfy;\n", c[0], c[1], c[2], c[3]);
      String out = run(model, "-a")[0];
      String what = String.join(" ", c) + "\n" + out;
      if (c[4].isEmpty()) {
        assertTrue(out.contains("=====UNSATISFIABLE====="), what);
      } else {
        assertEquals(2, out.split("----------", -1).length, what);
        assertTrue(out.contains(c[4]) && out.contains(c[5]) && out.contains("=========="), what);
      }
    }
  }

  @Test
  void networkFlowKeepsFlowsWhoseSumAtANodeLeavesInt() throws IOException {
    // five arcs 1 -> 2 with flows -5e8 or 5e8 and balances 5e8, -5e8: three flows of 5e8, ten
    // solutions; the network simplex started node 1 at 5e8 + 5 * 5e8, beyond int, and the
    // default (rows and NetworkFlow) printed =====UNSATISFIABLE=====
    StringBuilder model =
        new StringBuilder("array [1..10] of int: arcs = [1,2,1,2,1,2,1,2,1,2];\n");
    for (int i = 1; i <= 5; i++) {
      model.append("var {-500000000, 500000000}: f").append(i).append(" :: output_var;\n");
    }
    model.append("var -536870000..536870000: cost :: output_var;\n");
    model.append("constraint jacop_networkflow(arcs, [f1,f2,f3,f4,f5], [1,1,1,1,1], ");
    model.append("[500000000,-500000000], cost);\nsolve satisfy;\n");
    for (String mode : new String[] {"auto", "global"}) {
      String previous = System.setProperty("org.jacop.fz.networkFlow", mode);
      try {
        String out = run(model.toString(), "-a")[0];
        assertEquals(11, out.split("----------", -1).length, mode + "\n" + out);
        assertTrue(out.contains("=========="), out);
      } finally {
        if (previous == null) {
          System.clearProperty("org.jacop.fz.networkFlow");
        } else {
          System.setProperty("org.jacop.fz.networkFlow", previous);
        }
      }
    }
  }

  @Test
  void setsOfReplacedUnionsThatSymmetryBreakingChannelsAreMirroredForLcg() throws IOException {
    // u = s1 union ... union s8 with s_i = {x_i}: the set union detector replaces the chain and
    // leaves the s_i without constraints, then symmetry breaking (the x_i are interchangeable)
    // channels them by Booleans; LCG had no mirror for them and stopped with "LcgSolver supports
    // only integer variables and mirrored set variables, not s1" (gt-sort 2025)
    StringBuilder model = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 1; i <= 8; i++) {
      model.append("var 0..9: x").append(i).append(" :: output_var;\n");
      model.append("var set of 0..9: s").append(i).append(";\n");
      xs.append(i == 1 ? "" : ",").append('x').append(i);
    }
    for (int i = 2; i < 8; i++) {
      model.append("var set of 0..9: u").append(i).append(";\n");
    }
    model.append("var set of 0..9: u :: output_var;\nvar 0..10: c :: output_var;\n");
    for (int i = 1; i <= 8; i++) {
      model.append("constraint set_in(x").append(i).append(",s").append(i).append(");\n");
      model.append("constraint set_card(s").append(i).append(",1);\n");
    }
    String previous = "s1";
    for (int i = 2; i <= 8; i++) {
      String result = i < 8 ? "u" + i : "u";
      model.append("constraint set_union(").append(previous).append(",s").append(i);
      model.append(',').append(result).append(");\n");
      previous = result;
    }
    model.append("constraint set_card(u,c);\nconstraint int_le(3,c);\n");
    model.append("solve :: seq_search([set_search([u],input_order,indomain_min,complete),");
    model.append("int_search([").append(xs).append("],input_order,indomain_min,complete)])");
    model.append(" minimize c;\n");
    for (String[] options :
        new String[][] {
          {"--lcg", "on", "--symmetry", "on"}, {"--lcg", "on", "--symmetry", "on", "-f"}
        }) {
      String out = run(model.toString(), options)[0];
      assertFalse(out.contains("Error"), String.join(" ", options) + "\n" + out);
      assertTrue(out.contains("c = 3;") && out.contains("=========="), out);
    }
  }

  // x1, x2 with y_i = x_i + 1 (MiniZinc's defining equations), y1 + y2 <= 4, x1 != x2, and a
  // chain over z beside them; the fields are the offset of y and the bound of y1 + y2
  private static String foldedBlockSwapModel(int sign, int offset, int bound) {
    StringBuilder model = new StringBuilder();
    model.append("var 0..2: x1 :: output_var;\nvar 0..2: x2 :: output_var;\n");
    model.append("var -30..30: y1 :: var_is_introduced :: is_defined_var;\n");
    model.append("var -30..30: y2 :: var_is_introduced :: is_defined_var;\n");
    for (int i = 1; i <= 7; i++) {
      model.append("var 0..5: z").append(i).append(" :: output_var;\n");
    }
    for (int i = 1; i <= 2; i++) {
      model.append("constraint int_lin_eq([1,").append(sign).append("],[y").append(i);
      model.append(",x").append(i).append("],").append(offset).append(") :: defines_var(y");
      model.append(i).append(");\n");
    }
    model.append("constraint int_lin_le([1,1],[y1,y2],").append(bound).append(");\n");
    model.append("constraint int_ne(x1,x2);\nconstraint int_lt(z1,z2);\n");
    model.append("constraint int_lt(z2,z3);\nconstraint int_lt(z3,z4);\n");
    model.append("constraint int_lin_le([1,2],[z4,z5],9);\n");
    model.append("constraint int_lin_le([2,1],[z5,z6],9);\n");
    model.append("constraint int_lin_le([3,1],[z6,z7],9);\nsolve satisfy;\n");
    return model.toString();
  }

  // the printed x1, x2 of a run of foldedBlockSwapModel, checked with y_i = offset - sign * x_i
  private static void assertFoldedBlockSwapSolution(
      String out, int sign, int offset, int bound, String context) {
    Matcher x1 = Pattern.compile("(?m)^x1 = (-?\\d+);").matcher(out);
    Matcher x2 = Pattern.compile("(?m)^x2 = (-?\\d+);").matcher(out);
    assertTrue(x1.find() && x2.find(), context + "\n" + out);
    int a = Integer.parseInt(x1.group(1));
    int b = Integer.parseInt(x2.group(1));
    assertTrue(a != b && 2 * offset - sign * (a + b) <= bound, context + "\n" + out);
  }

  @Test
  void clausalModelImposesNoValueOfADroppedVariableThatSymmetryBreakingConstrains()
      throws IOException {
    // affine folding drops y1, y2 (y = x + 1); symmetry breaking posts the lex-leader of the block
    // swap over [x1, y1], [x2, y2], which constrains them again. Removing them from the unused
    // variables made the CNF of the whole model take the value y2 = 1 that the component split
    // fixed in the store (where y is free), against y2 = x2 + 1 = 2 in the CNF: UNSAT
    String model = foldedBlockSwapModel(-1, 1, 4);
    System.setProperty("org.jacop.fz.clausal.symmetry", "all");
    try {
      for (String[] options :
          new String[][] {
            {"--symmetry", "on"},
            {"--symmetry", "on", "-f"},
            {"--symmetry", "on", "--lcg", "on"},
            {"--symmetry", "on", "--lcg", "on", "-f"}
          }) {
        String out = run(model, options)[0];
        assertFoldedBlockSwapSolution(out, -1, 1, 4, String.join(" ", options));
      }
    } finally {
      System.clearProperty("org.jacop.fz.clausal.symmetry");
    }
  }

  @Test
  void clausalModelTakesNoSymmetryBreakingOverADroppedVariable() throws IOException {
    // affine folding drops y1, y2 (y = 3 - x), and the lex-leader [y1, x1] <=lex [y2, x2] of the
    // block swap leaves y free in the store, while the CNF, which defines y = 3 - x, broke the
    // swap the other way; the component split fixed x1 = 0, x2 = 1 in the store, which the CNF's
    // lex-leader (y1 = 3 > y2 = 2) rejected: UNSAT
    String model = foldedBlockSwapModel(1, 3, 5);
    System.setProperty("org.jacop.fz.clausal.symmetry", "all");
    try {
      for (String[] options :
          new String[][] {
            {"--symmetry", "on"},
            {"--symmetry", "on", "-f"},
            {"--symmetry", "on", "--lcg", "on"},
            {"--symmetry", "on", "--lcg", "on", "-f"}
          }) {
        String out = run(model, options)[0];
        assertFoldedBlockSwapSolution(out, 1, 3, 5, String.join(" ", options));
      }
    } finally {
      System.clearProperty("org.jacop.fz.clausal.symmetry");
    }
  }

  @Test
  void clausalModelTakesNoStoreValueOfAVariableAPartialCopyFreed() throws IOException {
    // the partial copy detector merges the second copy (z2 an alias of z1) and leaves c2 without
    // constraints in the store, while the CNF still defines it (c2 or b); the lex-leader c2 <= c1
    // of the copy swap made the component split fix c2 = 0, which the CNF took as its domain:
    // with b = false it needs c2, so JaSAT reported UNSAT; the chain of q is the main component.
    // How the swap is broken varies between runs in one JVM (about 50 % of the runs failed), so it
    // runs 24 times; without -f the search annotation keeps the CNF from being compiled
    StringBuilder model =
        new StringBuilder(
            """
            var 1..3: x :: output_var;
            var bool: b :: output_var;
            var 0..3: z1 :: var_is_introduced;
            var 0..3: z2 :: var_is_introduced;
            var bool: c1 :: var_is_introduced;
            var bool: c2 :: var_is_introduced;
            var 0..3: w :: output_var;
            """);
    for (int i = 0; i < 8; i++) {
      model.append("var 0..3: q").append(i).append(" :: output_var;\n");
    }
    model.append(
        """
        constraint int_eq_imp(z1,x,b);
        constraint int_eq_imp(z1,0,c1);
        constraint bool_clause([c1,b],[]);
        constraint int_eq_imp(z2,x,b);
        constraint int_eq_imp(z2,0,c2);
        constraint bool_clause([c2,b],[]);
        constraint int_lin_le([1,1,-1],[z1,z2,w],0);
        constraint bool_eq(b,false);
        """);
    for (int i = 0; i < 7; i++) {
      model.append("constraint int_lin_le([1,-1],[q" + i + ",q" + (i + 1) + "]," + i % 2 + ");\n");
    }
    model.append("solve :: bool_search([c2,c1],input_order,indomain_min,complete) satisfy;\n");
    System.setProperty("org.jacop.fz.clausal.symmetry", "all");
    try {
      for (int k = 0; k < 24; k++) {
        String out = run(model.toString(), "--symmetry", "on", "--lcg", "on", "-f")[0];
        assertFalse(out.contains("UNSATISFIABLE"), "run " + k + ": " + out);
        assertTrue(
            out.contains("b = false;\n") && out.contains("----------"), "run " + k + ": " + out);
      }
    } finally {
      System.clearProperty("org.jacop.fz.clausal.symmetry");
    }
  }

  @Test
  void clausalModelIsKeptOverAVariableConstrainedOnlyAtTheRoot() throws IOException {
    // x12's only constraint, x12 != x0 with x0 = 1, is entailed at the root, so it has no
    // constraint in the store, as a variable a detector freed; the store constrains it as the CNF
    // does, so the value precedence over 2..4 goes into the CNF and the CNF is kept
    StringBuilder model = new StringBuilder();
    for (int i = 0; i <= 12; i++) {
      model.append("var 1..4: x").append(i).append(" :: output_var;\n");
    }
    int[][] edges = {
      {0, 7}, {1, 2}, {1, 4}, {1, 7}, {1, 8}, {1, 9}, {2, 3}, {2, 5}, {2, 7}, {2, 8}, {2, 10},
      {2, 11}, {3, 6}, {3, 10}, {4, 8}, {4, 9}, {4, 10}, {4, 11}, {5, 6}, {5, 7}, {5, 9}, {5, 11},
      {6, 7}, {6, 10}, {7, 9}, {7, 11}, {8, 11}, {9, 11}, {12, 0}
    };
    for (int[] e : edges) {
      model.append("constraint int_ne(x" + e[0] + ",x" + e[1] + ");\n");
    }
    model.append("constraint int_eq(x0,1);\nsolve satisfy;\n");
    String out = run(model.toString(), "-s", "--symmetry", "on", "--lcg", "on", "-f")[0];
    assertTrue(out.contains("clausalModel=true"), out);
    assertTrue(out.contains("x0 = 1;") && out.contains("----------"), out);
  }

  @Test
  void clausalModelIsKeptOverAVariableWhoseDuplicateConstraintWasRemoved() throws IOException {
    // x12 != x0 is written twice: common subexpression elimination posts it once, which constrains
    // x12 as before, and with x0 = 1 it is entailed at the root; x12 is free in the store only as
    // any variable whose constraints hold at the root, so the value precedence over 2..4 goes into
    // the CNF and the CNF is kept
    StringBuilder model = new StringBuilder();
    for (int i = 0; i <= 12; i++) {
      model.append("var 1..4: x").append(i).append(" :: output_var;\n");
    }
    int[][] edges = {
      {0, 7}, {1, 2}, {1, 4}, {1, 7}, {1, 8}, {1, 9}, {2, 3}, {2, 5}, {2, 7}, {2, 8}, {2, 10},
      {2, 11}, {3, 6}, {3, 10}, {4, 8}, {4, 9}, {4, 10}, {4, 11}, {5, 6}, {5, 7}, {5, 9}, {5, 11},
      {6, 7}, {6, 10}, {7, 9}, {7, 11}, {8, 11}, {9, 11}, {12, 0}, {12, 0}
    };
    for (int[] e : edges) {
      model.append("constraint int_ne(x" + e[0] + ",x" + e[1] + ");\n");
    }
    model.append("constraint int_eq(x0,1);\nsolve satisfy;\n");
    String out = run(model.toString(), "-s", "--symmetry", "on", "--lcg", "on", "-f")[0];
    assertTrue(out.contains("clausalModel=true"), out);
    assertTrue(out.contains("x0 = 1;") && out.contains("----------"), out);
  }

  @Test
  void clausalModelHoldsDeclaredEqualities() throws IOException {
    // q = b0 is a declaration, no constraint item: the CNF had no clause for it, so its solution
    // could break the equality the store posts, and was then thrown away
    String model =
        """
        var 1..3: x1;
        var 1..3: x2;
        var 1..3: x3;
        var bool: b0;
        var bool: b1;
        var bool: b2;
        var bool: q :: output_var = b0;
        constraint int_ne(x1,x2);
        constraint int_ne(x2,x3);
        constraint int_ne_reif(x1,x3,b2);
        constraint bool_clause([q,b1],[]);
        constraint bool_clause([],[b0,b1]);
        constraint bool_clause([b2],[b1]);
        solve satisfy;
        """;
    String[] out = run(model, "-s", "--symmetry", "off", "--lcg", "on", "-f");
    assertTrue(out[0].contains("clausalModel=true"), out[0] + out[1]);
    assertFalse((out[0] + out[1]).contains("rejected"), out[0] + out[1]);
    assertTrue(out[0].contains("----------"), out[0]);
  }

  @Test
  void maximumCliqueConflictsStayUnpostedWhenADuplicateIsRemoved() throws IOException {
    // a model of maximum clique only leaves its conflicts to the bound; common subexpression
    // elimination, which removes the duplicate conflict, replaced the set of skipped constraints,
    // so the other conflicts were posted after all (28 propagators instead of 2)
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 12; i++) {
      model.append("var 0..1: x").append(i).append(" :: output_var;\n");
    }
    model.append("var 0..12: z :: output_var;\n");
    for (int i = 0; i < 12; i++) {
      for (int d = 1; d <= 2; d++) {
        model.append("constraint int_lin_le([1,1],[x" + i + ",x" + (i + d) % 12 + "],1);\n");
      }
    }
    model.append("constraint int_lin_le([1,1],[x0,x1],1);\n");
    model.append("constraint int_lin_eq([1,1,1,1,1,1,1,1,1,1,1,1,-1],");
    model.append("[x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,z],0);\nsolve maximize z;\n");
    String out = run(model.toString(), "-s")[0];
    assertTrue(out.contains("z = 4;") && out.contains("=========="), out);
    assertTrue(out.contains("propagators=2\n"), out);
  }

  @Test
  void infeasibleDeclaredEqualityNextToAnUnboundedAliasIsUnsatisfiable() throws IOException {
    // a is narrowed to JaCoP's range, but it is declared equal to y over 0..3, so it takes none of
    // the values cut off; b = x fails while the model is read, which proved nothing (UNKNOWN)
    String model =
        """
        var 0..3: x :: output_var;
        var 0..3: y :: output_var;
        var int: a :: output_var = y;
        var 5..6: b = x;
        constraint int_ne(x,y);
        solve satisfy;
        """;
    assertTrue(run(model)[0].contains("=====UNSATISFIABLE====="), run(model)[0]);
    // with a declared equal to another unbounded variable the narrowing may matter
    String unbounded = model.replace("var 0..3: y", "var int: y");
    assertTrue(run(unbounded)[0].contains("=====UNKNOWN====="), run(unbounded)[0]);
  }

  @Test
  void initialValueBeyondTheRangeProvesNoUnsatisfiability() throws IOException {
    // a declaration whose initial value lies beyond JaCoP's range failed while the model was read,
    // before its narrowing was noted, and the model printed UNSATISFIABLE although b = 600000000
    // (or the set, the float) is a solution
    String[] declarations = {
      "var int: b :: output_var = 600000000;",
      "var int: b :: output_var = -600000000;",
      "var int: b :: output_var = 536870910;",
      "int: k = 600000000;\nvar int: b :: output_var = k;",
      "array [1..2] of int: k = [600000000, 1];\nvar int: b :: output_var = k[1];",
      "array [1..1] of var int: ys = [600000000];\nvar int: b :: output_var = ys[1];",
      "var -1000000000..1000000000: b :: output_var = 600000000;",
      "var set of int: s :: output_var = {1, 600000000};",
      "array [1..2] of var set of int: ss = [{600000000}, {1}];\n"
          + "var set of int: s :: output_var = ss[1];",
      "var float: f :: output_var = 1.0e300;",
      "float: g = 1.0e300;\nvar float: f :: output_var = g;",
      "array [1..2] of var float: fs = [1.0e300, 1.0];\nvar float: f :: output_var = fs[1];"
    };
    for (String d : declarations) {
      String model = "var 0..3: q :: output_var;\n" + d + "\nsolve satisfy;\n";
      String out = run(model)[0];
      assertTrue(out.contains("=====UNKNOWN====="), model + "\n" + out);
    }
    // an array of variables holds such a value as a constant, which fails nothing: the answers
    // stay complete
    String[] arrays = {
      "array [1..2] of var int: a :: output_array([1..2]) = [600000000, q];",
      "array [1..2] of var set of int: a :: output_array([1..2]) = [{600000000}, {1}];",
      "array [1..2] of var float: a :: output_array([1..2]) = [1.0e300, 1.0];"
    };
    for (String a : arrays) {
      String model = "var 0..3: q :: output_var;\n" + a + "\n";
      String all = run(model + "solve minimize q;\n")[0];
      assertTrue(all.contains("q = 0;") && all.contains("=========="), model + "\n" + all);
      String none = run(model + "constraint int_lt(q, 0);\nsolve satisfy;\n")[0];
      assertTrue(none.contains("=====UNSATISFIABLE====="), model + "\n" + none);
    }
    String all = run("var 0..3: q :: output_var;\n" + arrays[0] + "\nsolve satisfy;\n", "-a")[0];
    assertTrue(all.contains("q = 3;") && all.contains("=========="), all);
    // the declared bounds exclude the value: the failure is the model's
    String bounded = "var 0..3: b :: output_var = 600000000;\nsolve satisfy;\n";
    assertTrue(run(bounded)[0].contains("=====UNSATISFIABLE====="), run(bounded)[0]);
    String set = "var set of 1..3: s :: output_var = {1, 600000000};\nsolve satisfy;\n";
    assertTrue(run(set)[0].contains("=====UNSATISFIABLE====="), run(set)[0]);
  }

  @Test
  void initialValueBeyondTheRangeNextToABoundedAliasProvesNoUnsatisfiability() throws IOException {
    // a = q is narrowed to the range without cutting off a value, but the declaration of b fails
    // because of the range before anything notes it: no proof of unsatisfiability either
    String[] declarations = {
      "var int: b :: output_var = 600000000;",
      "var int: b :: output_var = -600000000;",
      "var int: b :: output_var = 536870910;",
      "int: k = 600000000;\nvar int: b :: output_var = k;",
      "array [1..2] of int: k = [600000000, 1];\nvar int: b :: output_var = k[1];",
      "array [1..1] of var int: ys = [600000000];\nvar int: b :: output_var = ys[1];",
      "var set of int: s :: output_var = {1, 600000000};",
      "array [1..2] of var set of int: ss = [{600000000}, {1}];\n"
          + "var set of int: s :: output_var = ss[1];",
      "var float: f :: output_var = 1.0e300;"
    };
    for (String d : declarations) {
      String model =
          "var 0..3: q :: output_var;\nvar int: a :: output_var = q;\n" + d + "\nsolve satisfy;\n";
      String out = run(model)[0];
      assertTrue(out.contains("=====UNKNOWN====="), model + "\n" + out);
    }
    String optimise =
        "var 0..3: q :: output_var;\nvar int: a :: output_var = q;\n"
            + "var int: b :: output_var = 536870910;\nsolve maximize b;\n";
    assertTrue(run(optimise)[0].contains("=====UNKNOWN====="), run(optimise)[0]);
  }

  @Test
  void constraintGivenAConstantBeyondTheRangeProvesNoUnsatisfiability() throws IOException {
    // an element of an array of variables may be a constant beyond JaCoP's range: int_times kept
    // only the products within the range, array_int_element dropped the index of such a value and
    // alldifferent_except copied it into a variable over the range, so the satisfiable models
    // failed while they were read and printed UNSATISFIABLE
    String[] arrays = {"var int", "var -2000000000..2000000000"};
    String[] models = {
      "var 0..5: x :: output_var;\narray [1..2] of %s: a = [600000000, 1800000000];\n"
          + "constraint int_times(a[1], x, a[2]);",
      "var 1..4: i :: output_var;\narray [1..1] of %s: a = [600000000];\n"
          + "constraint array_int_element(i, [5,600000000,7,8], a[1]);",
      "var 0..5: x :: output_var;\narray [1..2] of %s: a = [600000000, 600000000];\n"
          + "constraint jacop_alldifferent_except([a[1], a[2], x], {600000000});",
      "var 0..5: x :: output_var;\narray [1..4] of %s: a = [600000000, 599999998, -600000000, x];\n"
          + "constraint jacop_alldifferent_except([a[1], a[1], x], {600000000});"
    };
    for (String array : arrays) {
      for (String model : models) {
        String m = String.format(model, array) + "\nsolve satisfy;\n";
        String out = run(m)[0];
        assertTrue(!out.contains("=====UNSATISFIABLE====="), m + "\n" + out);
      }
    }
  }

  @Test
  void initialisedVariableArrayKeepsItsDeclaredElementDomain() throws IOException {
    // the value of an array of variables was taken as it was given, without the element domain of
    // the declaration: x = 7 was printed although the array declares x within 0..3
    String[] models = {
      "var 0..9: x :: output_var;\narray [1..2] of var 0..3: ar = [x, 1];\n"
          + "constraint int_eq(x, 7);",
      "var 0..9: x :: output_var;\narray [1..2] of var {0,3}: ar = [x, 3];\n"
          + "constraint int_eq(x, 2);",
      "var 0..3: x :: output_var;\narray [1..3] of var 0..3: ar = [5, x, x];",
      "var set of 0..9: x :: output_var;\narray [1..2] of var set of 0..3: ar = [x, {1}];\n"
          + "constraint set_in(7, x);",
      "var set of 0..9: x :: output_var;\narray [1..2] of var set of {0,3}: ar = [x, {3}];\n"
          + "constraint set_in(2, x);",
      "var 0.0..9.0: x :: output_var;\narray [1..2] of var 0.0..3.0: ar = [x, 1.0];\n"
          + "constraint float_eq(x, 7.0);"
    };
    for (String m : models) {
      String out = run(m + "\nsolve satisfy;\n")[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), m + "\n" + out);
    }
    String within =
        "var 0..9: x :: output_var;\narray [1..2] of var 0..3: ar :: output_array([1..2]) = [x, 1];\n"
            + "constraint int_le(2, x);\nsolve satisfy;\n";
    String out = run(within, "-a")[0];
    assertTrue(out.contains("x = 2;") && out.contains("x = 3;") && !out.contains("x = 4;"), out);
    // a constant beyond JaCoP's range within the declared domain, whose bounds were narrowed to the
    // range, is an element of it: the model has solutions
    String[] beyond = {
      "array [1..2] of var -1000000000..1000000000: a :: output_array([1..2]) = [600000000, q];",
      "array [1..2] of var {1,3,600000000}: a :: output_array([1..2]) = [q, 600000000];",
      "array [1..2] of var set of -1000000000..1000000000: a :: output_array([1..2]) = "
          + "[{1}, {1,600000000}];",
      "array [1..2] of var -1.0e200..1.0e200: a :: output_array([1..2]) = [1.0, 1.0e160];"
    };
    for (String a : beyond) {
      String m = "var 1..3: q :: output_var;\n" + a + "\nsolve satisfy;\n";
      out = run(m)[0];
      assertTrue(out.contains("q = 1;") && out.contains("----------"), m + "\n" + out);
    }
    // a constant beyond the range outside the declared domain is no solution
    String[] outside = {
      "array [1..2] of var -1000000000..550000000: a :: output_array([1..2]) = [600000000, q];",
      "array [1..2] of var {1,3,600000000}: a :: output_array([1..2]) = [q, 700000000];",
      "array [1..2] of var -1.0e200..1.0e155: a :: output_array([1..2]) = [1.0, 1.0e160];"
    };
    for (String a : outside) {
      String m = "var 1..3: q :: output_var;\n" + a + "\nsolve satisfy;\n";
      out = run(m)[0];
      assertTrue(!out.contains("----------"), m + "\n" + out);
    }
    // the narrowed element domain of an initialised array cuts off no value, so a failure proves
    // unsatisfiability; a narrowed element (y) leaves it open
    String exact =
        "var {2,5}: x :: output_var;\narray [1..1] of var 0..1000000000: a = [x];\n"
            + "array [1..1] of var 0..1: b = [x];\nconstraint int_le(x, 1);\nsolve satisfy;\n";
    out = run(exact)[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    String narrowed =
        "var -1000000000..5: y :: output_var;\narray [1..1] of var {-600000000,7}: a = [y];\n"
            + "solve satisfy;\n";
    out = run(narrowed)[0];
    assertTrue(out.contains("=====UNKNOWN====="), out);
  }

  @Test
  void emptyArrayOfAnEmptyElementDomainConstrainsNothing() throws IOException {
    // an array of variables over an empty element domain failed before its size was looked at, so
    // an array without elements made the model unsatisfiable
    String[] models = {
      "array [1..0] of var 1..0: a :: output_array([1..0]);",
      "array [1..0] of var 1..0: a :: output_array([1..0]) = [];\nconstraint int_lin_le([],a,0);",
      "array [1..0] of var 5..3: a = [];",
      "array [1..0] of var 700000000..600000000: a :: output_array([1..0]);",
      "array [1..0] of var 700000000..600000000: a :: output_array([1..0]) = [];",
      "array [1..0] of var set of 5..3: a :: output_array([1..0]);",
      "array [1..0] of var set of 700000000..600000000: a :: output_array([1..0]) = [];",
      "array [1..0] of var {1,3}: a :: output_array([1..0]) = [];",
      "array [1..0] of var set of {1,3}: a :: output_array([1..0]);",
      "array [1..0] of var 2.0..1.0: a :: output_array([1..0]);",
      "array [1..0] of var 2.0..1.0: a :: output_array([1..0]) = [];",
      "array [1..0] of var 1.0e300..2.0e300: a :: output_array([1..0]);",
      "array [1..0] of 5..3: p = [];",
      "array [1..0] of 2.0..1.0: p = [];"
    };
    for (String model : models) {
      String m = "var 0..2: x :: output_var;\n" + model + "\nsolve satisfy;\n";
      String out = run(m)[0];
      assertTrue(out.contains("x = 0;") && out.contains("----------"), m + "\n" + out);
    }
    // with an element the empty domain still fails, and so does an empty scalar
    String[] empty = {
      "array [1..1] of var 1..0: a :: output_array([1..1]);",
      "array [1..1] of var 2.0..1.0: a :: output_array([1..1]);",
      "var 1..0: y;",
      "var 2.0..1.0: y;"
    };
    for (String model : empty) {
      String m = "var 0..2: x :: output_var;\n" + model + "\nsolve satisfy;\n";
      String out = run(m)[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), m + "\n" + out);
    }
  }

  @Test
  void emptyDeclaredDomainBeyondTheRangeStaysEmpty() throws IOException {
    // both bounds of an empty domain beyond one end of JaCoP's range were narrowed to that end, so
    // the declaration was read as a singleton and the models printed a solution
    String[] models = {
      "var 700000000..600000000: x :: output_var;",
      "var -700000000..-800000000: x :: output_var;",
      "array [1..2] of var 700000000..600000000: a :: output_array([1..2]) = "
          + "[550000000, 550000000];",
      "var set of 0..3: t :: output_var;\narray [1..2] of var set of 700000000..600000000: a :: "
          + "output_array([1..2]) = [{550000000}, t];"
    };
    for (String model : models) {
      String m = model + "\nsolve satisfy;\n";
      String out = run(m)[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), m + "\n" + out);
    }
  }

  @Test
  void hexadecimalBoundBeyondTheRangeIsRead() throws IOException {
    // the rows that show a narrowed domain harmless read its declared bounds as decimal numbers, so
    // a hexadecimal bound beyond JaCoP's range ended the run with an error
    String model =
        "var 0..3: x :: output_var;\nvar -0x40000000..0x40000000: y :: output_var;\n"
            + "constraint int_lin_eq([1,-1],[x,y],0);\nsolve minimize y;\n";
    String out = run(model)[0];
    assertTrue(out.contains("y = 0;") && out.contains("=========="), out);
  }

  @Test
  void varSetElementOverElementsOfASetVariableArray() throws IOException {
    // an element of an array of set variables in the array literal of array_var_set_element was
    // read as an element of a set parameter array, which ended the run with a NullPointerException
    String model =
        "var 1..4: i :: output_var;\nvar set of 0..3: t :: output_var;\n"
            + "var set of 0..3: u :: output_var;\n"
            + "array [1..3] of var set of 0..3: ss :: output_array([1..3]) = [{1,3}, t, u];\n"
            + "constraint array_var_set_element(i,[ss[3],ss[1],t],ss[1]);\nsolve satisfy;\n";
    String out = run(model, "-a")[0];
    // i = 2 with any t and u (256), i = 1 with u = {1,3} (16), i = 3 with t = {1,3} (16)
    assertEquals(288, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void numberedPathWithoutSuccessorOrFirstCellIsUnsatisfiable() throws IOException {
    // a cell whose successor literals are all false and that cannot hold N, or no cell that can
    // hold 1, gave the detector's successor variable an empty domain and ended the run with an
    // internal error instead of UNSATISFIABLE; with lo = 1, x0 has no successor and cannot hold N,
    // with lo = 2, x0 can hold N but no cell can hold 1
    for (String lo : new String[] {"1", "2"}) {
      StringBuilder v = new StringBuilder();
      StringBuilder m = new StringBuilder("constraint jacop_alldiff([x0,x1,x2,x3]);\n");
      v.append("var ").append(lo).append("..").append("1".equals(lo) ? 3 : 4);
      v.append(": x0 :: output_var;\n");
      for (int c = 1; c < 4; c++) {
        v.append("var ").append(lo).append("..4: x").append(c).append(" :: output_var;\n");
      }
      for (int c = 0; c < 4; c++) {
        v.append("var 0..2: a").append(c).append(";\nvar bool: q").append(c);
        v.append(";\nvar bool: r").append(c).append(";\n");
        if (c == 0) {
          m.append("constraint jacop_among([0,0],{1},a0);\n");
        } else {
          int next = c == 3 ? 0 : c + 1;
          v.append("var bool: b").append(c).append(";\nvar 0..1: i").append(c).append(";\n");
          m.append("constraint bool2int(b").append(c).append(",i").append(c).append(");\n");
          m.append("constraint int_lin_eq_reif([1,-1],[x").append(next).append(",x").append(c);
          m.append("],1,b").append(c).append(");\n");
          m.append("constraint jacop_among([i").append(c).append("],{1},a").append(c);
          m.append(");\n");
        }
        m.append("constraint int_le_imp(1,a").append(c).append(",r").append(c).append(");\n");
        m.append("constraint int_eq_imp(x").append(c).append(",4,q").append(c).append(");\n");
        m.append("constraint bool_clause([q").append(c).append(",r").append(c);
        m.append("],[]);\n");
      }
      String model = v + m.toString() + "solve satisfy;\n";
      String out = run(model)[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), model + "\n" + out);
    }
  }

  @Test
  void latticeReformulationStopsAtTheTimeOut() throws IOException {
    // 4 equalities over 300 binary variables with coefficients up to 7·10^6: the lattice reduction
    // of the reformulation takes about 12 s and ignored -t in process, where no watchdog ends the
    // run; at the time-out no lattice variable is made
    Random r = new Random(1);
    int n = 300;
    int[] solution = new int[n];
    for (int j = 0; j < n; j++) {
      solution[j] = r.nextInt(2);
    }
    StringBuilder model = new StringBuilder();
    model.append("array [1..").append(n).append("] of var 0..1: x :: output_array([1..");
    model.append(n).append("]);\n");
    for (int i = 0; i < 4; i++) {
      StringBuilder a = new StringBuilder();
      long b = 0;
      for (int j = 0; j < n; j++) {
        int c = 10 + r.nextInt(7_000_000);
        a.append(j == 0 ? "" : ",").append(c);
        b += (long) c * solution[j];
      }
      model.append("constraint int_lin_eq([").append(a).append("],x,").append(b).append(");\n");
    }
    model.append("solve satisfy;\n");
    long start = System.nanoTime();
    String out = run(model.toString(), "-s", "-v", "-t", "4000")[0];
    long millis = (System.nanoTime() - start) / 1_000_000;
    assertTrue(out.contains("%%%mzn-stat: latticeVars=0\n"), out);
    assertTrue(millis < 10_000, "run took " + millis + " ms");
  }

  @Test
  void clausalCompilationStopsAtTheTimeOut() throws IOException, ParseException {
    // the CNF of a satisfaction model was compiled whatever the time-out: 150 sums of 300 terms
    // over 0..9 took 7 s under -t 1000 in process, where no watchdog ends the run. The time-out
    // passes here at the first check of one place in the compiler: before the first domain is
    // read, before a constraint, before a product is narrowed, before a layer of a decision
    // diagram and after 4096 clauses
    StringBuilder model =
        new StringBuilder("array [1..12] of var 0..9: x :: output_array([1..12]);\n");
    model.append("var 0..81: p;\nconstraint int_times(x[1],x[2],p);\n");
    model.append("constraint int_lin_eq([1,2,3,4,5,6,7,8,9,10,11,12],x,200);\nsolve satisfy;\n");
    Path fzn = tmp.resolve("clausalTimeOut.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String[] places = {null, "first", "compile", "narrowProducts", "diagram", "addClause"};
    for (String place : places) {
      // the place of each check: the method of the compiler that called checkTimeOut, or "first"
      List<String> checks = new ArrayList<>();
      Options opt =
          new Options(new String[] {"-t", "60000", fzn.toString()}) {
            @Override
            public boolean timeOutPassed() {
              String caller =
                  StackWalker.getInstance()
                      .walk(
                          frames ->
                              frames
                                  .dropWhile(
                                      f ->
                                          !f.getClassName().equals(ClausalCompiler.class.getName())
                                              || !f.getMethodName().equals("checkTimeOut"))
                                  .skip(1)
                                  .findFirst()
                                  .map(StackWalker.StackFrame::getMethodName)
                                  .orElse(null));
              if (caller == null) {
                // a check of the front end outside the compiler
                return false;
              }
              checks.add(checks.isEmpty() && caller.equals("compile") ? "first" : caller);
              return checks.getLast().equals(place);
            }
          };
      try (java.io.FileInputStream input = new java.io.FileInputStream(fzn.toFile())) {
        Parser parser = new Parser(input);
        parser.setOptions(opt);
        parser.cc.setOptions(opt);
        SimpleNode tree = parsedItems(parser);
        Object cnf = ClausalCompiler.compile(parser.cc.support, tree);
        if (place == null) {
          // every place is checked on the way to the CNF
          assertNotNull(cnf);
          for (int i = 1; i < places.length; i++) {
            assertTrue(checks.contains(places[i]), places[i] + " in " + checks);
          }
        } else {
          // the optional CNF is given up at the first check after the time-out
          assertNull(cnf, place);
          assertEquals(place, checks.getLast(), place);
          assertEquals(1, checks.stream().filter(place::equals).count(), place);
        }
      }
    }
  }

  /**
   * Free search bisects a float objective with a gap of the float_search precision times |best|,
   * and took a refuted bound of best - gap as the proof of the optimum: with the precision 1.0 of a
   * float_search over an unconstrained variable, -f printed o = 4.25 as the maximum of x + 2.25
   * with x in 2..5 (gap 4.25, optimum 7.25), and o = 2.0 as the maximum of x / 2 (optimum 2.5).
   */
  @Test
  void floatObjectiveUnderCoarseFloatSearchPrecisionIsProved() throws IOException {
    String[][] cases = {{"-1.0], [o, g], 2.25", "o = 7.25;"}, {"-0.5], [o, g], 0.0", "o = 2.5;"}};
    for (String[] c : cases) {
      String model =
          """
          var 2..5: x :: output_var;
          var -1000.0..1000.0: f :: output_var;
          var -1000.0..1000.0: g;
          var -1000.0..1000.0: o :: output_var;
          constraint int2float(x, g);
          constraint float_lin_eq([1.0, %s);
          solve :: float_search([f], 1.0, input_order, indomain_split, complete) maximize o;
          """
              .formatted(c[0]);
      for (String[] options : new String[][] {{"-f"}, {"-f", "--lcg", "on"}, {}}) {
        String out = run(model, options)[0];
        assertTrue(out.contains("=========="), out);
        String last = out.substring(out.lastIndexOf("o = "));
        assertTrue(last.startsWith(c[1]), String.join(" ", options) + ": " + out);
      }
    }
  }

  /**
   * The branch and bound that checks a float optimum after the gap stop crawls on a cost that it
   * improves by a few floats per solution: x >= 0 minimizing -x under float_search precision 1e-6
   * stopped it at 1,001 solutions, the next gap stop started it again with a budget of its own, and
   * the search ran to the time-out without ==========. The verification has one budget over all its
   * starts, and best is optimal within the precision once it is spent.
   */
  @Test
  void floatObjectiveVerificationThatCrawlsEnds() throws IOException {
    String model =
        """
        var float: x :: output_var;
        var float: o :: output_var;
        constraint float_le(0.0, x);
        constraint float_lin_eq([1.0, 1.0], [o, x], 0.0);
        solve :: float_search([x], 1.0e-6, input_order, indomain_split, complete) minimize o;
        """;
    for (String[] options : new String[][] {{"-t", "20000"}, {"-f", "-t", "20000"}}) {
      String out = run(model, options)[0];
      // the search ends before the time-out; o has no minimum, and its best solution at the end of
      // the float range is not claimed optimal
      assertTrue(out.contains("----------"), String.join(" ", options) + ": " + out);
      assertFalse(out.contains("TIME-OUT"), String.join(" ", options) + ": " + out);
      assertFalse(out.contains("=========="), String.join(" ", options) + ": " + out);
    }
    // with x bounded the check reaches the bound and proves it (a budget for each start of the
    // check took 9 to 13 s to get there)
    String bounded = model.replace("var float: x", "var 0.0..1.0e6: x");
    for (String[] options : new String[][] {{"-t", "5000"}, {"-f", "-t", "5000"}}) {
      String out = run(bounded, options)[0];
      assertFalse(out.contains("TIME-OUT"), String.join(" ", options) + ": " + out);
      assertTrue(out.contains("=========="), String.join(" ", options) + ": " + out);
    }
  }

  /**
   * The budget of the float optimum check counted only the nodes of the outermost search: when the
   * float search is a child of an int search (seq_search, or -f with an int variable left), each
   * start of the check cost it one node. With an int_search over b before the crawling float_search
   * the check started about 5,000 times, 1,001 solutions each, and ran to the time-out; on product
   * with the same int_search before its float_search, -f ran 1.4 million nodes of an unbounded
   * check (18 s against 2 s). The budget counts the nodes of every search of the chain and each
   * start costs at least the solutions of a crawl.
   */
  @Test
  void floatObjectiveVerificationUnderIntSearchHasOneBudget() throws IOException {
    String crawl =
        """
        var 0..1: b :: output_var;
        var float: x :: output_var;
        var float: o :: output_var;
        constraint float_le(0.0, x);
        constraint float_lin_eq([1.0, 1.0], [o, x], 0.0);
        solve :: seq_search([int_search([b], input_order, indomain_min, complete),
          float_search([x], 1.0e-6, input_order, indomain_split, complete)]) minimize o;
        """;
    String product =
        """
        var 0..1: b :: output_var;
        var float: i1;
        var float: i2;
        var float: i3;
        var float: o1;
        var float: o2;
        var float: o3;
        var float: cost :: output_var;
        constraint float_le(0.0, i1);
        constraint float_le(0.0, i2);
        constraint float_le(0.0, i3);
        constraint float_le(0.0, o1);
        constraint float_le(0.0, o2);
        constraint float_le(0.0, o3);
        constraint float_lin_le([0.5, 0.4, 0.3], [i1, i2, i3], 20.0);
        constraint float_lin_le([0.2, 0.4, 0.6], [i1, i2, i3], 40.0);
        constraint float_lin_le([-1.0, -1.0], [i1, o1], -100.0);
        constraint float_lin_le([-1.0, -1.0], [i2, o2], -200.0);
        constraint float_lin_le([-1.0, -1.0], [i3, o3], -300.0);
        constraint float_lin_eq([0.6, 0.8, 0.8, 0.9, 0.3, 0.4, -1.0],
          [i1, o1, i2, o2, i3, o3, cost], 0.0);
        solve :: seq_search([int_search([b], input_order, indomain_min, complete),
          float_search([cost, i1, i2, i3, o1, o2, o3], 0.01, anti_first_fail, indomain_split,
          complete)]) minimize cost;
        """;
    // with x bounded the check reaches the bound and proves it
    String boundedCrawl = crawl.replace("var float: x", "var 0.0..1.0e6: x");
    String[][][] cases = {
      {{crawl}, {"-t", "10000"}},
      {{crawl}, {"-f", "-t", "10000"}},
      {{boundedCrawl}, {"-t", "5000"}},
      {{boundedCrawl}, {"-f", "-t", "5000"}},
      {{product}, {"-f", "-t", "8000"}}
    };
    for (String[][] c : cases) {
      String out = run(c[0][0], c[1])[0];
      assertFalse(out.contains("TIME-OUT"), String.join(" ", c[1]) + ": " + out);
      // the crawl has no minimum: its best solution, at the end of the float range, is not optimal
      assertEquals(
          c[0][0] != crawl, out.contains("=========="), String.join(" ", c[1]) + ": " + out);
    }
  }

  /**
   * A -t time-out during the branch and bound that checks a float optimum after the gap stop turned
   * the ========== of the gap stop into a time-out: the gap stop had already proved best optimal
   * within the precision, as the end of the check's node budget leaves it. On diet2 with each row
   * repeated ten times scaled, the gap stop comes after about 0.3 s and the check needs about 15 s,
   * so a time-out of 4 s falls inside the check.
   */
  @Test
  void floatObjectiveVerificationCutByTimeOutKeepsTheGapStop() throws IOException {
    // diet2: right-hand side, the indices of the foods and their coefficients
    String[][] rows = {
      {
        "3.0",
        "",
        "44.7,36.0,8.4,20.6,7.4,15.7,41.7,2.2,4.4,5.8,2.4,2.6,5.8,14.3,1.1,9.6,8.5,12.8,17.4,26.9"
      },
      {"70.0", "6", "1411,897,422,17,448,661,333,249,705,138,125,166,336,106,138,87,99,1055,1691"},
      {"0.8", "6,14", "2.0,1.7,15.1,0.6,16.4,1.0,0.2,0.3,6.8,3.7,4.0,3.8,1.8,2.7,1.7,2.5,3.7,11.4"},
      {"12.0", "6", "365,99,9,6,19,48,139,37,45,80,36,59,118,138,54,173,154,459,792"},
      {
        "5.0",
        "0,5,8,19",
        "30.9,26.0,55.8,28.1,0.2,169.2,3.5,69.0,7.2,16.6,6.7,918.4,290.7,86.8,85.7,5.1"
      },
      {
        "1.8",
        "6",
        "55.4,17.4,3.0,0.2,0.8,9.6,6.4,18.2,1.0,4.3,9.0,4.7,29.4,5.7,8.4,1.2,3.9,26.9,38.4"
      },
      {
        "2.7",
        "3",
        "33.3,7.9,23.5,10.3,8.1,0.5,50.8,3.6,4.9,5.8,4.5,5.9,7.1,13.8,5.4,4.3,4.3,38.2,24.6"
      },
      {"18.0", "3", "441,106,11,4,471,5,316,79,209,37,26,21,198,33,83,55,65,93,217"},
      {"75.0", "0,1,3,4,5,6,8,9,18,19", "60,525,862,5369,1184,2522,2755,1912,57,257"}
    };
    StringBuilder model = new StringBuilder();
    for (int i = 0; i < 20; i++) {
      model.append("var 0.0..1.0: x").append(i).append(";\n");
    }
    model.append("var 0.0..20.0: cost :: output_var;\n");
    for (String[] row : rows) {
      Set<String> missing = Set.of(row[1].split(","));
      List<String> vars = new ArrayList<>();
      for (int i = 0; i < 20; i++) {
        if (!missing.contains(String.valueOf(i))) {
          vars.add("x" + i);
        }
      }
      String[] coefficients = row[2].split(",");
      for (int k = 0; k <= 10; k++) {
        double f = 1 + 0.5 * k;
        model
            .append("constraint float_lin_eq([")
            .append(
                Arrays.stream(coefficients)
                    .map(c -> String.valueOf(Double.parseDouble(c) * f))
                    .collect(Collectors.joining(",")))
            .append("], [")
            .append(String.join(",", vars))
            .append("], ")
            .append(Double.parseDouble(row[0]) * f)
            .append(");\n");
      }
    }
    List<String> all = new ArrayList<>();
    for (int i = 0; i < 20; i++) {
      all.add("x" + i);
    }
    model
        .append("constraint float_lin_eq([")
        .append("1.0,".repeat(20))
        .append("-1.0], [")
        .append(String.join(",", all))
        .append(", cost], 0.0);\n")
        .append("solve :: float_search([")
        .append(String.join(",", all))
        .append("], 0.01, anti_first_fail, indomain_split, complete) minimize cost;\n");
    String out = run(model.toString(), "-t", "4000")[0];
    assertTrue(out.contains("=========="), out);
    assertFalse(out.contains("TIME-OUT"), out);
  }

  @Test
  void floatObjectiveAtTheEndOfTheFloatRangeIsNotClaimedOptimal() throws IOException {
    // g4 = -6 / g1^3 has no maximum (g1 -> 0 from below); its best solution lies at the end of
    // JaCoP's float range 1e150, which cut off the better values: no proof of optimality
    String unboundedQuotient =
        """
        var 4.0..8.0: y0 :: output_var;
        var -3.0..4.0: y1 :: output_var;
        var float: g1;
        var float: g2;
        var float: g4 :: output_var;
        constraint float_lin_eq([0.25,-1.0,-1.0],[y0,y1,g1],-1.0);
        constraint float_pow(g1,3.0,g2);
        constraint float_div(-6.0,g2,g4);
        solve maximize g4;
        """;
    for (String[] options : new String[][] {{}, {"-f"}}) {
      String out = run(unboundedQuotient, options)[0];
      assertTrue(out.contains("----------"), out);
      assertFalse(out.contains("=========="), out);
    }
    String unbounded = "var float: x :: output_var;\nsolve minimize x;\n";
    String out = run(unbounded)[0];
    assertTrue(out.contains("----------"), out);
    assertFalse(out.contains("=========="), out);
    // a bounded objective is still proved optimal
    out = run("var -1.0e100..2.5: x :: output_var;\nsolve maximize x;\n")[0];
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void floatSolutionWithAnUnboundedVariableAtTheEndOfTheFloatRangeIsNotClaimedOptimal()
      throws IOException {
    // the objective is capped through another var float at the end of JaCoP's float range, which
    // is no bound of the model: o = 0.5 * x, o = sqrt(x) and o = x + 1e149 have no optimum
    String[] unbounded = {
      "constraint float_lin_eq([0.5,-1.0],[x,o],0.0);\nsolve minimize o;\n",
      "constraint float_sqrt(x,o);\nsolve maximize o;\n",
      "constraint float_lin_eq([1.0,-1.0],[x,o],-1.0e149);\nsolve minimize o;\n"
    };
    for (String c : unbounded) {
      String out = run("var float: x :: output_var;\nvar float: o :: output_var;\n" + c)[0];
      assertTrue(out.contains("----------"), out);
      assertFalse(out.contains("=========="), out);
      // with x declared bounded its bound is the model's own and the optimum is proved, unless o,
      // declared without bounds, lies beyond 1e75, the square root of the float range, where the
      // search reaches only from the end of the range (o = x + 1e149)
      out = run("var -1.0e60..1.0e60: x :: output_var;\nvar float: o :: output_var;\n" + c)[0];
      assertEquals(!c.contains("1.0e149"), out.contains("=========="), out);
    }
    // the optimum is -7 (x2 = -7); the search fixed x0 = -1e150 and x1 = -5e149, where the rows
    // hold only within their magnitude, and printed obj = -24 as optimal
    String lp =
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var float: x2 :: output_var;
        var -24.0..24.0: obj :: output_var;
        constraint float_le(x0,8.5);
        constraint float_le(-7.0,x2);
        constraint float_lin_le([0.5,-1.0,2.0],[x0,x1,x2],0.0);
        constraint float_lin_le([1.0,0.5,-1.0],[x0,x1,x2],8.0);
        constraint float_lin_le([-1.0,3.0],[x0,x1],5.0);
        constraint float_lin_eq([-0.5,1.0,-1.0,-1.0],[x0,x1,x2,obj],0.0);
        solve minimize obj;
        """;
    String out = run(lp)[0];
    assertFalse(out.contains("==========") && out.contains("obj = -24.0;"), out);
    // with x0 and x1 bounded the optimum is found and proved
    out =
        run(
            lp.replace("var float: x0", "var -100.0..100.0: x0")
                .replace("var float: x1", "var -100.0..100.0: x1"))[0];
    assertTrue(out.contains("=========="), out);
    String last = out.substring(out.lastIndexOf("obj = ") + 6);
    assertEquals(-7.0, Double.parseDouble(last.substring(0, last.indexOf(';'))), 1e-6, out);
  }

  @Test
  void floatObjectiveDeclaredToTheEndOfTheFloatRangeIsProvedOptimal() throws IOException {
    // a bound declared at the end of the float range is the model's own: the optimum on it is
    // proved
    String[] declared = {
      "var -1.0e150..2.5: x :: output_var;\nsolve minimize x;\n",
      "var -2.5..1.0e150: x :: output_var;\nsolve maximize x;\n",
      // a coarse float_search precision does not widen the end of the range: the costs near it
      // are proved too
      "var -9.9999e149..2.5: x :: output_var;\n"
          + "solve :: float_search([x],0.5,input_order,indomain_split,complete) minimize x;\n",
      "var -1.0e149..2.5: x :: output_var;\n"
          + "solve :: float_search([x],100.0,input_order,indomain_split,complete) minimize x;\n",
      "var 0.0..2.5: x :: output_var;\n"
          + "solve :: float_search([x],1.0e160,input_order,indomain_split,complete) minimize x;\n"
    };
    for (String model : declared) {
      String out = run(model)[0];
      assertTrue(out.contains("=========="), model + out);
    }
  }

  @Test
  void floatSolutionWithAnUnboundedVariableFarFromZeroIsNotClaimedOptimal() throws IOException {
    // the optimum is -1e10 / 70 (x2 = 10, 700 (x0 + x1) = -10); the search printed x0 = -7.5e149,
    // x1 = 7.5e149, where the rows hold only within their rounding errors, and obj = -1e9 as
    // optimal: x0 is not within 1e-5 of the end of the float range, but far beyond any value of
    // the model
    String cancel =
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var 0.0..10.0: x2 :: output_var;
        var -1.0e9..1.0e9: obj :: output_var;
        constraint float_lin_le([-700.0,-700.0,-1.0],[x0,x1,x2],0.0);
        constraint float_lin_eq([1.0e10,1.0e10,-1.0],[x0,x1,obj],0.0);
        solve minimize obj;
        """;
    String out = run(cancel, "-t", "8000")[0];
    assertFalse(out.contains("==========") && out.contains("obj = -1.0E9;"), out);
    // x0 + x1 + x2 <= 1 and >= 1 + 1e-8 have no solution: one was printed at x0 = -7.5e149 as
    // optimal
    String infeasible =
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var 0.0..10.0: x2 :: output_var;
        var -100.0..100.0: obj :: output_var;
        constraint float_lin_le([1.0,1.0,1.0],[x0,x1,x2],1.0);
        constraint float_lin_le([-1.0,-1.0,-1.0],[x0,x1,x2],-1.00000001);
        constraint float_lin_eq([1.0,1.0,2.0,-1.0],[x0,x1,x2,obj],0.0);
        solve minimize obj;
        """;
    out = run(infeasible, "-t", "8000")[0];
    assertFalse(out.contains("=========="), out);
    // obj = x0 has no maximum; the gap stop of the precision 0.1 ended at 9.98e149, not within 1e-5
    // of the end of the float range, which was claimed optimal
    String coarse =
        """
        var float: x0 :: output_var;
        var float: obj :: output_var;
        constraint float_lin_le([-0.5],[x0],11.0);
        constraint float_lin_eq([1.0,-1.0],[x0,obj],0.0);
        solve :: float_search([x0],0.1,first_fail,indomain_split,complete) maximize obj;
        """;
    out = run(coarse, "-t", "5000")[0];
    assertTrue(out.contains("----------"), out);
    assertFalse(out.contains("=========="), out);
  }

  @Test
  void floatRelaxationBoundsRowsThatCancelOverVarFloatsWithoutBounds() throws IOException {
    // the optimum is -7 (x2 = -7, x1 - 0.5 x0 = -14): the relaxation's bound, padded by an ulp at
    // each step, was worthless over the range 1e150 of x0 and x1, and the search printed obj = -24
    // as optimal with x0 = -1e150 and x1 = -5e149, where the rows hold only by cancellation
    String lp =
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var float: x2 :: output_var;
        var -24.0..24.0: obj :: output_var;
        constraint float_le(x0,8.5);
        constraint float_le(-7.0,x2);
        constraint float_lin_le([0.5,-1.0,2.0],[x0,x1,x2],0.0);
        constraint float_lin_le([1.0,0.5,-1.0],[x0,x1,x2],8.0);
        constraint float_lin_le([-1.0,3.0],[x0,x1],5.0);
        constraint float_lin_eq([-0.5,1.0,-1.0,-1.0],[x0,x1,x2,obj],0.0);
        solve minimize obj;
        """;
    // the search still fixes x0 at the end of the float range, which refuses the claim unless the
    // relaxation's bound at the root, which takes no bound beyond 1e12, reaches the cost: it is -7
    String out = run(lp)[0];
    assertTrue(out.contains("=========="), out);
    Matcher m = Pattern.compile("obj = (\\S+);").matcher(out);
    double last = Double.NaN;
    while (m.find()) {
      last = Double.parseDouble(m.group(1));
    }
    assertEquals(-7.0, last, 1e-6, out);
    // 0.75 (x0 + x2) <= -2.5 and x0 + x2 >= 10 have no solution; the Farkas proof had the same
    // padding, and a solution with x0 = 5e149 and x2 = -5e149 was printed
    String infeasible =
        """
        var float: x0 :: output_var;
        var float: x2 :: output_var;
        var float: obj :: output_var;
        constraint float_lin_le([0.75,0.75],[x0,x2],-2.5);
        constraint float_lin_le([-1.0,-1.0],[x0,x2],-10.0);
        constraint float_lin_eq([1.0,3.0,-1.0],[x0,x2,obj],0.0);
        solve minimize obj;
        """;
    out = run(infeasible)[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    assertFalse(out.contains("----------"), out);
    // 0.2 and 0.6 are no doubles, so these rows (infeasible: 3 times the first contradicts the
    // second) do not cancel exactly and the search prints x0 = -1e150, obj = -19: that solution at
    // the end of the float range is not claimed optimal, although -19 is the declared bound of obj
    String decimal =
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var float: x2 :: output_var;
        var -19.0..19.0: obj :: output_var;
        constraint float_lin_le([-0.2,-2.0],[x0,x2],-0.75);
        constraint float_lin_le([0.6,6.0],[x0,x2],1.6);
        constraint float_lin_eq([0.02,2.2,-1.4,-1.0],[x0,x1,x2,obj],0.0);
        solve minimize obj;
        """;
    out = run(decimal)[0];
    assertFalse(out.contains("=========="), out);
  }

  @Test
  void floatRelaxationProvesOnlyTheOptimumOfTheModel() throws IOException {
    // {model, options, optimum}: a claim of optimality must print the optimum
    String[][] cases = {
      // x1 - x0 = 0.4, so obj = 4 in every solution; under -f the relaxation's boxes are widened by
      // the float_search precision, 0.4 became [0.39, 0.41], and obj = 4.11 was claimed optimal
      {
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var float: obj :: output_var;
        constraint float_lin_eq([-1.0,1.0],[x0,x1],0.4);
        constraint float_lin_eq([-10.0,10.0,-1.0],[x0,x1,obj],0.0);
        solve :: float_search([x0],0.01,input_order,indomain_split,complete) maximize obj;
        """,
        "-f",
        "4.0"
      },
      // the optimum -1e10 / 70 is the relaxation's bound; the search printed obj = -1e9 with x0 =
      // -1e150, below the bound, and the one-sided test claimed it
      {
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var 0.0..10.0: x2 :: output_var;
        var -1.0e9..1.0e9: obj :: output_var;
        constraint float_lin_le([-700.0,-1400.0,-1.0],[x0,x1,x2],0.0);
        constraint float_lin_eq([1.0e10,2.0e10,-1.0],[x0,x1,obj],0.0);
        solve minimize obj;
        """,
        "-s",
        Double.toString(-1e10 / 70)
      },
      // the optimum is -2339 / 180 (x0 = -22 / 3, x1 = -3.5, x2 = -389 / 90); with the float_search
      // precision 10 the gap 10 * 1e150 admitted obj = -1e150
      {
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var float: x2 :: output_var;
        var float: obj :: output_var;
        constraint float_le(x1,-3.5);
        constraint float_lin_le([0.75,-1.0],[x0,x1],7.0);
        constraint float_lin_le([1.5,-2.0],[x0,x1],-4.0);
        constraint float_lin_le([-0.5,-3.0,0.5],[x0,x1,x2],18.0);
        constraint float_lin_le([-0.5,-0.25,0.75],[x0,x1,x2],1.3);
        constraint float_lin_eq([1.0,1.0,0.5,-1.0],[x0,x1,x2,obj],0.0);
        solve :: float_search([x0,x1,x2],10.0,input_order,indomain_split,complete) maximize obj;
        """,
        "-s",
        Double.toString(-2339.0 / 180)
      },
      // infeasible by 1e-8 (no optimum): the root point x0 = 1e9, x1 = -999999999, x2 = 0 misses
      // the second row by 1e-8, and the check that let each variable move by its ulp (1.2e-7 at
      // 1e9) accepted it; obj = 1.00000000999 was claimed optimal
      {
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var 0.0..10.0: x2 :: output_var;
        var -100.0..100.0: obj :: output_var;
        constraint float_le(1.0e9,x0);
        constraint float_lin_le([1.0,1.0,1.0],[x0,x1,x2],1.0);
        constraint float_lin_le([-1.0,-1.0,-1.0],[x0,x1,x2],-1.00000001);
        constraint float_lin_eq([1.0,1.0,2.0,-1.0],[x0,x1,x2,obj],0.0);
        solve minimize obj;
        """,
        "-s",
        null
      },
      // the same infeasible by 1e-6 at x0 = 1e11 (ulp 1.5e-5)
      {
        """
        var float: x0 :: output_var;
        var float: x1 :: output_var;
        var 0.0..10.0: x2 :: output_var;
        var -100.0..100.0: obj :: output_var;
        constraint float_le(1.0e11,x0);
        constraint float_lin_le([1.0,1.0,1.0],[x0,x1,x2],1.0);
        constraint float_lin_le([-1.0,-1.0,-1.0],[x0,x1,x2],-1.000001);
        constraint float_lin_eq([1.0,1.0,2.0,-1.0],[x0,x1,x2,obj],0.0);
        solve minimize obj;
        """,
        "-s",
        null
      }
    };
    for (String[] c : cases) {
      String out = run(c[0], c[1], "-t", "8000")[0];
      if (c[2] == null) {
        assertFalse(out.contains("=========="), out);
        continue;
      }
      assertTrue(out.contains("----------"), out);
      if (out.contains("==========")) {
        Matcher m = Pattern.compile("obj = (\\S+);").matcher(out);
        double last = Double.NaN;
        while (m.find()) {
          last = Double.parseDouble(m.group(1));
        }
        double optimum = Double.parseDouble(c[2]);
        assertEquals(optimum, last, 1e-6 * Math.max(1, Math.abs(optimum)), out);
      }
    }
  }

  @Test
  void denormalFloatWeightOfAFreeColumnLeavesTheLpPresolveWhole() throws IOException {
    // the scaling of the float relaxation's simplex took the weight 4.9e-324 of the free w to 0
    // and its presolve, which still counted that entry, threw ArrayIndexOutOfBoundsException
    String model =
        """
        var -100.0..100.0: x;
        var -100.0..100.0: y;
        var -100.0..100.0: z;
        var float: w;
        var -1.0e9..1.0e9: cost :: output_var;
        constraint float_lin_le([1000000.0,1500000.0,4.9e-324],[x,y,w],10000000.0);
        constraint float_lin_le([-1.0,1.0],[x,y],5.0);
        constraint float_lin_le([-1.0,-1.0],[z,x],-1.0);
        constraint float_lin_eq([1.0,-2.0,-3.0,-1.0],[cost,x,y,z],0.0);
        solve minimize cost;
        """;
    String out = run(model)[0];
    assertTrue(out.contains("cost = -398.0;\n----------\n=========="), out);
  }

  @Test
  void setAliasIsInTheSymmetryGraph() throws IOException {
    String direct =
        """
        var set of 0..1: S0 :: output_var;
        var set of 0..1: T0 = S0;
        var bool: B :: output_var;
        constraint set_card(T0,1);
        constraint set_in_reif(1,S0,B);
        constraint bool_eq(B,false);
        solve :: set_search([S0],input_order,indomain_max,complete) satisfy;
        """;
    String element =
        """
        var set of 0..1: S0 :: output_var;
        var set of 0..1: S1 :: output_var;
        array [1..2] of var set of 0..1: A = [S0,S1];
        var set of 0..1: T0 = A[1];
        var bool: B :: output_var;
        constraint set_card(T0,1);
        constraint set_card(S1,1);
        constraint set_in_reif(1,S0,B);
        constraint bool_eq(B,false);
        solve :: set_search([S0,S1],input_order,indomain_max,complete) satisfy;
        """;
    String optimum =
        """
        var set of 0..2: S0 :: output_var;
        var set of 0..2: T0 = S0;
        var 0..2: x :: output_var;
        constraint set_card(T0,1);
        constraint set_in(x,S0);
        solve :: set_search([S0],input_order,indomain_max,complete) minimize x;
        """;
    for (String[] options :
        new String[][] {
          {"--symmetry", "on", "--lcg", "on"},
          {"--symmetry", "on", "--lcg", "on", "-f"},
          {"--symmetry", "on", "--lcg", "off"}
        }) {
      assertEquals("S0 = 0..0;\nB = false;\n----------\n", run(direct, options)[0]);
      assertEquals("S0 = 0..0;\nS1 = 1..1;\nB = false;\n----------\n", run(element, options)[0]);
      String out = run(optimum, options)[0];
      assertTrue(out.endsWith("S0 = 0..0;\nx = 0;\n----------\n==========\n"), out);
    }
  }

  /**
   * The float split gave the branches x <= mid and x >= next(mid): a root of cos between mid and
   * the next double was in neither, and both models below, whose roots are 3139.5 pi and 914 pi,
   * were unsatisfiable.
   */
  @Test
  void floatSplitKeepsARootBetweenTheMiddleAndTheNextDouble() throws IOException {
    String cos =
        """
        var 9861.0..9865.0: x :: output_var;
        var -1.0..1.0: y;
        constraint float_cos(x,y);
        constraint float_eq(y,0.0);
        solve satisfy;
        """;
    String out = run(cos)[0];
    assertFalse(out.contains("UNSATISFIABLE"), out);
    assertTrue(out.contains("x = 9863.03013594"), out);
    String sin =
        """
        var 2871.0..2873.0: x :: output_var;
        var -1.0..1.0: y;
        constraint float_sin(x,y);
        constraint float_eq(y,0.0);
        solve minimize x;
        """;
    out = run(sin)[0];
    assertFalse(out.contains("UNSATISFIABLE"), out);
    assertTrue(out.contains("x = 2871.41568538107"), out);
  }

  /**
   * Both halves of a float split kept the middle, so under -a a solution that propagation narrows
   * to the point at the middle was printed from both halves; the point now belongs to the left half
   * only.
   */
  @Test
  void floatSplitPrintsAPointAtTheMiddleOnceUnderAllSolutions() throws IOException {
    String model =
        """
        var 0.0..8.0: x :: output_var;
        var 0.0..8.0: y :: output_var;
        constraint float_lin_eq([1.0,1.0],[x,y],6.0);
        constraint float_lin_eq([1.0,-1.0],[x,y],2.0);
        solve satisfy;
        """;
    String out = run(model, "-a")[0];
    assertEquals("x = 4.0;\ny = 2.0;\n----------\n==========\n", out);
  }

  @Test
  public void floatRelaxationWithOverflowingCostRatioSolves() throws IOException {
    // the presolve of the simplex of LinearFloatRelaxation divides a cost by the weight 2.5e-323
    // of a column, and the window of ratios around the infinite quotient made TreeMap.subMap throw
    // ("%% Error: fromKey > toKey", no answer). The optimum is about -0.3424, as without the
    // relaxation
    String model =
        """
        var 3.0..7.0: x0 :: output_var;
        var 5.0..13.0: x1 :: output_var;
        var -3.0..5.0: x2 :: output_var;
        var -3.0..7.0: x3 :: output_var;
        var -1.0..8.0: x4 :: output_var;
        var -100.0..100.0: cost :: output_var;
        constraint float_lin_le([-0.8,0.7,-2.5e-323],[x0,x2,x3],-6.195068024716396);
        constraint float_lin_le([1.1125369292536007e-308,-2.5,-2.5e-323,3.0,-0.2],\
        [x0,x1,x2,x3,x4],-13.518057817716015);
        constraint float_lin_eq([2.0,1.0,-2.0,-4.0,4.0,-1.0],[x0,x1,x2,x3,x4,cost],0.0);
        solve minimize cost;
        """;
    String[] result = run(model);
    String out = result[0];
    assertFalse(result[1].contains("Error"), result[1]);
    assertTrue(out.contains("=========="), out);
    java.util.regex.Matcher cost = java.util.regex.Pattern.compile("cost = (\\S+);").matcher(out);
    double last = Double.NaN;
    while (cost.find()) {
      last = Double.parseDouble(cost.group(1));
    }
    assertEquals(-0.3424, last, 1e-3, out);
  }

  @Test
  void gccLibraryHoldsWithoutCountedValues() throws IOException {
    // GCC passed min(index_set(c)), which MiniZinc leaves undefined for an empty c, so GCC([], [])
    // made the model unsatisfiable ("undefined result becomes false"); it holds, as no variable
    // takes a value
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/GCC.mzn"), StandardCharsets.UTF_8);
    assertTrue(
        text.contains("jacop_gcc(x, c, if length(c) = 0 then 1 else min(index_set(c)) endif)"),
        text);
    // what the library now emits for GCC([], []) holds
    String model =
        """
        var 0..1: y :: output_var;
        constraint jacop_gcc([],[],1);
        solve satisfy;
        """;
    String[] result = run(model, "-a");
    assertFalse(result[1].contains("Error"), result[1]);
    assertEquals("y = 0;\n----------\ny = 1;\n----------\n==========\n", result[0]);
  }

  @Test
  void subcircuitCostLibraryHoldsForNoNode() throws IOException {
    // subcircuit_cost took l = min(index_set(x)), which MiniZinc leaves undefined for an empty x,
    // so subcircuit_cost([], [], cost) made the model unsatisfiable instead of cost = 0; the
    // library states cost = 0 itself, so a cost declared var int is fixed and the search complete
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/subcircuit_cost.mzn"),
            StandardCharsets.UTF_8);
    int empty = text.indexOf("if length(x) = 0 then\n      cost = 0\n    else");
    assertTrue(empty >= 0 && empty < text.indexOf("int: l = min(index_set(x))"), text);
    // the native constraint over no node gives cost = 0 as well
    String model =
        """
        var -3..3: c :: output_var;
        constraint jacop_subcircuit_cost([],[],c);
        solve satisfy;
        """;
    String[] result = run(model, "-a");
    assertFalse(result[1].contains("Error"), result[1]);
    assertEquals("c = 0;\n----------\n==========\n", result[0]);
  }

  @Test
  void weightedSubcircuitsLibraryHoldsForNoNode() throws IOException {
    // weighted_subcircuits passed min(index_set(next)), which MiniZinc leaves undefined for an
    // empty next, so weighted_subcircuits([], [], d, tc, cost) made the model unsatisfiable instead
    // of cost = 0 and every tc[k] = 0; the library states these itself, so costs declared var int
    // are fixed and the search complete
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/weighted_subcircuits.mzn"),
            StandardCharsets.UTF_8);
    int empty =
        text.indexOf(
            "if length(next) = 0 then\n"
                + "      cost = 0 /\\ forall(k in index_set(tour_cost))(tour_cost[k] = 0)");
    assertTrue(empty >= 0 && empty < text.indexOf("cost, min(index_set(next))"), text);
    // the native constraint over no node gives the same
    String model =
        """
        var -3..3: c :: output_var;
        var -2..2: t :: output_var;
        constraint jacop_weighted_subcircuits([],[],[],[t],c,1);
        solve satisfy;
        """;
    String[] result = run(model, "-a");
    assertFalse(result[1].contains("Error"), result[1]);
    assertEquals("c = 0;\nt = 0;\n----------\n==========\n", result[0]);
  }

  @Test
  void weightedSubcircuitsWithoutTourLeavesEveryNodeOut() throws IOException {
    // tour_cost = [] is a legal call: every node is left out (next[i] = i, tour[i] = 0) and cost is
    // the sum of the diagonal; WeightedSubcircuits threw "needs at least one tour" (no status)
    String model =
        """
        array [1..4] of int: d = [1,2,3,1];
        var 1..2: n1 :: output_var;
        var 1..2: n2 :: output_var;
        var 0..1: t1 :: output_var;
        var 0..1: t2 :: output_var;
        var -3..3: cost :: output_var;
        constraint jacop_weighted_subcircuits([n1,n2],[t1,t2],d,[],cost,1);
        solve satisfy;
        """;
    String[] result = run(model, "-a");
    assertFalse(result[1].contains("Error"), result[1]);
    assertEquals(
        "n1 = 1;\nn2 = 2;\nt1 = 0;\nt2 = 0;\ncost = 2;\n----------\n==========\n", result[0]);
    // the library states the same itself, so a cost declared var int is fixed
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/weighted_subcircuits.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(
        text.contains(
            "elseif length(tour_cost) = 0 then\n"
                + "      % no tour: every node is left out\n"
                + "      forall(i in index_set(next))(next[i] = i /\\ tour[i] = 0)\n"
                + "      /\\ cost = sum(i in index_set(next))(d[i, i])"),
        text);
  }

  @Test
  void stockingCostLibraryTakesNoOrderAndUnboundedPeriods() throws IOException {
    // with a capacity c >= 2 stocking_cost built the gcc cover lb_array(x)..ub_array(x), which
    // aborted flattening for an empty x ("upper bound of empty array undefined") and for an x
    // without declared bounds ("comprehension iterates over an infinite set"); jacop_stocking_cost
    // checks the capacity of produced orders itself
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/stocking_cost.mzn"),
            StandardCharsets.UTF_8);
    int empty = text.indexOf("elseif length(x) = 0 then");
    int unbounded = text.indexOf("if lo = -infinity then");
    int cover = text.indexOf("periods = lo..hi");
    assertTrue(empty >= 0 && empty < unbounded && unbounded < cover, text);
    assertFalse(text.contains("lb_array(x)..ub_array(x)"), text);
    // without the gcc, StockingCost alone keeps the capacity: three orders due in period 3, in
    // periods 2..3, at most two per period, cost 9 - sum(x): 6 of the 8 assignments
    String model =
        """
        array [1..3] of var int: x :: output_array([1..3]);
        var int: cost :: output_var;
        constraint int_le(x[1],3);
        constraint int_le(x[2],3);
        constraint int_le(x[3],3);
        constraint int_le(2,x[1]);
        constraint int_le(2,x[2]);
        constraint int_le(2,x[3]);
        constraint int_lin_eq([1,1,1,1],[x[1],x[2],x[3],cost],9);
        constraint jacop_stocking_cost(x,[3,3,3],[1,1,1],cost,2);
        solve satisfy;
        """;
    for (String[] options : new String[][] {{"-a"}, {"-a", "-b"}, {"-a", "--lcg", "on"}}) {
      String[] result = run(model, options);
      assertFalse(result[1].contains("Error"), result[1]);
      String out = result[0];
      assertEquals(6, out.split("----------", -1).length - 1, out);
      assertFalse(out.contains("[2, 2, 2]") || out.contains("[3, 3, 3]"), out);
    }
  }

  @Test
  void geostLibraryHoldsForNoObject() throws IOException {
    // jacop_geost_shapes and jacop_geost_kinds took min(index_set_1of2(rect_size)) and
    // min(index_set(shape)), which MiniZinc leaves undefined for no rectangle or no shape, so geost
    // of no object made the model unsatisfiable, while the standard decomposition holds
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/fzn_geost.mzn"), StandardCharsets.UTF_8);
    assertTrue(
        text.contains(
            "int: r0 = if length(rect_size) = 0 then 0 else min(index_set_1of2(rect_size)) - 1 endif"),
        text);
    assertTrue(
        text.contains("int: s0 = if length(shape) = 0 then 0 else min(index_set(shape)) - 1 endif"),
        text);
  }

  @Test
  void geostLibraryDecomposesWithoutDimension() throws IOException {
    // geost and geost_bb with k = 0 passed the objects to jacop_geost, which counts the objects as
    // length(x) / k and stopped with "kind has 1 elements, not one kind per object" (no status);
    // the standard decomposition holds for one object and fails for two
    for (String file : new String[] {"fzn_geost.mzn", "fzn_geost_bb.mzn"}) {
      String text =
          Files.readString(
              Path.of("src/main/minizinc/org/jacop/minizinc/" + file), StandardCharsets.UTF_8);
      assertTrue(text.contains("if k > 0 /\\ jacop_geost_positive_sizes(rect_size) then"), text);
    }
  }

  @Test
  void matrixCountsWithoutColumnsHold() throws IOException {
    // symmetric_gcc and cardinality_matrix of a matrix with rows and no column (the library posts
    // the row sums, all 0): the argument check took the number of rows as 0 and rejected the row
    // counts ("row_count has 2 elements, not one count per row"), with no status
    String symmetric =
        """
        array [1..2] of var 0..1: r :: output_array([1..2]);
        constraint int_eq(r[1], 0);
        constraint int_eq(r[2], 0);
        constraint jacop_symmetric_gcc([],0,r,[]);
        solve satisfy;
        """;
    String[] result = run(symmetric, "-a");
    assertFalse(result[1].contains("Error"), result[1]);
    assertEquals("r = array1d(1..2, [0, 0]);\n----------\n==========\n", result[0]);
    String matrix =
        """
        var 0..1: y :: output_var;
        constraint jacop_cardinality_matrix([],0,[3],[0,0],[]);
        solve satisfy;
        """;
    result = run(matrix, "-a");
    assertFalse(result[1].contains("Error"), result[1]);
    assertEquals("y = 0;\n----------\ny = 1;\n----------\n==========\n", result[0]);
    // the row counts still come in whole rows of one count per value
    result = run(matrix.replace("[3],[0,0]", "[3,4],[0,0,0]"), "-a");
    assertTrue(
        (result[0] + result[1]).contains("3 elements do not split into rows of 2 counts"),
        result[0] + result[1]);
  }

  @Test
  void stockingCostLibraryWithUnitCostsKeepsTheIndexSet() throws IOException {
    // the four-argument stocking_cost built the unit costs as [1 | i in index_set(x)], indexed
    // from 1, so an x indexed from 0 stopped flattening at the predicate's own assertion "x, d and
    // h must have the same index set"
    String text =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/stocking_cost.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(
        text.contains(
            "stocking_cost(x, d, array1d(index_set(x), [1 | i in index_set(x)]), cost, c);"),
        text);
  }

  @Test
  void subcircuitCostLibrariesBoundTheirCosts() throws IOException {
    // with a cost declared var int, subcircuit_cost and weighted_subcircuits left it unbounded, so
    // the search found the optimum but could not tell it was complete (no "=========="), while the
    // standard decomposition bounds the cost by its sum; each node takes one cost of its row
    String sub =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/subcircuit_cost.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(
        sub.contains(
            "cost in sum(i in index_set(x))(min(j in index_set(x))(d[i, j]))\n"
                + "           .. sum(i in index_set(x))(max(j in index_set(x))(d[i, j]))"),
        sub);
    String weighted =
        Files.readString(
            Path.of("src/main/minizinc/org/jacop/minizinc/weighted_subcircuits.mzn"),
            StandardCharsets.UTF_8);
    assertTrue(
        weighted.contains(
            "cost in sum(i in index_set(next))(min(j in index_set(next))(d[i, j]))\n"
                + "           .. sum(i in index_set(next))(max(j in index_set(next))(d[i, j]))"),
        weighted);
    assertTrue(weighted.contains("tour_cost[k] in sum(i in index_set(next))(min(0,"), weighted);
  }

  /**
   * multi_inter_distance(x, m, p) holds when every window v..v+p-1 has at most m starts: with m < 0
   * not even an empty window (p <= 0) does, but the builder returned for p <= 0 before it failed
   * for a negative m and printed all 9 assignments.
   */
  @Test
  void multiInterDistanceWithNegativeMachinesAndEmptyWindowFails() throws IOException {
    for (String p : new String[] {"0", "-1", "2"}) {
      String model =
          """
          predicate jacop_multi_inter_distance(array [int] of var int: x, int: m, int: p);
          array [1..2] of var 0..2: x :: output_array([1..2]);
          constraint jacop_multi_inter_distance(x, -1, P);
          solve satisfy;
          """
              .replace("P", p);
      String out = run(model, "-a")[0];
      assertTrue(out.endsWith("=====UNSATISFIABLE=====\n") && !out.contains("----------"), out);
    }
    String zero =
        """
        predicate jacop_multi_inter_distance(array [int] of var int: x, int: m, int: p);
        array [1..1] of var 0..2: x :: output_array([1..1]);
        constraint jacop_multi_inter_distance(x, 0, 0);
        solve satisfy;
        """;
    assertEquals(3, run(zero, "-a")[0].split("----------", -1).length - 1);
  }

  /**
   * A pure clause model whose sum s is left out with bound rows that always hold leaves the terms
   * of s in no clause; fixStore fixed them and s to their least values without propagating, and
   * printed b1 = 0, b2 = 0, s = 0, which breaks s + b1 + 2 b2 = 3.
   */
  @Test
  void pureClauseModelComputesALeftOutSumFromItsTerms() throws IOException {
    String model =
        """
        var 0..1: b1 :: output_var;
        var 0..1: b2 :: output_var;
        var 0..3: s :: output_var;
        var bool: p :: output_var;
        var bool: q :: output_var;
        constraint int_lin_eq([1,1,2],[s,b1,b2],3);
        constraint bool_clause([p,q],[]);
        solve satisfy;
        """;
    String out = run(model, "--lcg", "on", "--lp", "off", "--symmetry", "on", "-s")[0];
    assertTrue(out.contains("pureClauseModel=true"), out);
    java.util.regex.Matcher m =
        java.util.regex.Pattern.compile("b1 = (\\d);\nb2 = (\\d);\ns = (\\d);").matcher(out);
    assertTrue(m.find(), out);
    int b1 = Integer.parseInt(m.group(1));
    int b2 = Integer.parseInt(m.group(2));
    int sum = Integer.parseInt(m.group(3));
    assertEquals(3, sum + b1 + 2 * b2, out);
  }

  /**
   * The sums left out may nest: t = 5 - s - b3 over s = b1 + 2 b2 has the bounds 1..5 of its
   * domain, so b1, b2 and b3 are in no clause, and fixStore printed t = 1 with b1 = b2 = b3 = 0.
   * Every printed solution meets the relation, and -a finds the 8 assignments of b1, b2 and b3 for
   * each of the 3 models of the clause.
   */
  @Test
  void pureClauseModelComputesASumOfSumsFromItsTerms() throws IOException {
    String model =
        """
        var 0..1: b1 :: output_var;
        var 0..1: b2 :: output_var;
        var 0..1: b3 :: output_var;
        var 0..3: s;
        var 1..5: t :: output_var;
        var bool: p :: output_var;
        var bool: q :: output_var;
        constraint int_lin_eq([1,-1,-2],[s,b1,b2],0);
        constraint int_lin_eq([1,1,1],[t,s,b3],5);
        constraint bool_clause([p,q],[]);
        solve satisfy;
        """;
    java.util.regex.Pattern solution =
        java.util.regex.Pattern.compile("b1 = (\\d);\nb2 = (\\d);\nb3 = (\\d);\nt = (\\d);");
    String out = run(model, "--lcg", "on", "--lp", "off", "--symmetry", "on", "-s")[0];
    assertTrue(out.contains("pureClauseModel=true"), out);
    java.util.regex.Matcher m = solution.matcher(out);
    assertTrue(m.find(), out);
    int[] v = new int[4];
    for (int i = 0; i < 4; i++) {
      v[i] = Integer.parseInt(m.group(i + 1));
    }
    assertEquals(5, v[3] + v[0] + 2 * v[1] + v[2], out);
    out = run(model, "--lcg", "on", "--lp", "off", "-a")[0];
    m = solution.matcher(out);
    int count = 0;
    while (m.find()) {
      for (int i = 0; i < 4; i++) {
        v[i] = Integer.parseInt(m.group(i + 1));
      }
      assertEquals(5, v[3] + v[0] + 2 * v[1] + v[2], out);
      count++;
    }
    assertEquals(24, count, out);
  }

  /** The solutions of an output (the text between separators), in the order printed. */
  private static List<String> printedSolutions(String stdout) {
    List<String> solutions = new ArrayList<>();
    StringBuilder current = new StringBuilder();
    for (String line : stdout.split("\n")) {
      if (line.equals("----------")) {
        solutions.add(current.toString());
        current.setLength(0);
      } else if (!line.startsWith("%") && !line.startsWith("=")) {
        current.append(line).append('\n');
      }
    }
    return solutions;
  }

  /**
   * Free search without its own engine (relax_and_reconstruct, --free-engine legacy) labelled every
   * variable under -a and -n N of a satisfaction model, so an output was printed once per
   * assignment of the hidden variables: 16 solutions for the 4 values of x2 with two free Booleans,
   * the same solution three times for -n 3, and without end with a hidden float. Each output is now
   * printed once, as without -f.
   */
  @Test
  void legacyFreeSearchPrintsEachOutputOnceUnderAllSolutions() throws IOException {
    String model =
        """
        var bool: x0;
        var bool: x1;
        var {-3,1,2,4}: x2;
        var 0.0..1.0: f;
        array [1..2] of var int: a0 :: output_array([0..1]) = [-1,x2];
        constraint int_ne(x2,3);
        solve :: int_search([x2],input_order,indomain_min,complete)
          :: relax_and_reconstruct([x2],50) satisfy;
        """;
    String bools = model.replace("var 0.0..1.0: f;\n", "");
    String noAnnotation =
        bools.replace(
            "solve :: int_search([x2],input_order,indomain_min,complete)\n"
                + "  :: relax_and_reconstruct([x2],50) satisfy;",
            "solve satisfy;");
    String[][] runs = {
      {bools, "-a", "-f", "--lcg", "off"},
      {noAnnotation, "-a", "-f", "--lcg", "off", "--free-engine", "legacy"},
      {bools, "-n", "3", "-f", "--lcg", "off"},
      {model, "-n", "3", "-f"},
    };
    for (String[] r : runs) {
      String out = run(r[0], Arrays.copyOfRange(r, 1, r.length))[0];
      List<String> solutions = printedSolutions(out);
      assertEquals(solutions.size(), new HashSet<>(solutions).size(), Arrays.toString(r) + out);
      if ("-a".equals(r[1])) {
        assertEquals(4, solutions.size(), Arrays.toString(r) + out);
        assertTrue(out.contains("=========="), Arrays.toString(r) + out);
      } else {
        assertEquals(3, solutions.size(), Arrays.toString(r) + out);
      }
    }
    // the outputs are fixed at the root (x2 = x4 = -1): the one output was printed once for each
    // assignment of x0, x1 and x5
    String fixedOutputs =
        """
        var {-3,-2,2}: x0;
        var bool: x1;
        var {-2,-1}: x2 :: output_var;
        var 3..3: x3;
        var -1..1: x4;
        var -2..1: x5;
        array [1..1] of var int: a0 :: output_array([-3..-3]) = [x4];
        constraint int_max(x2,x0,x4);
        constraint int_min(x4,x3,x2);
        solve :: int_search([x5,x0],anti_first_fail,indomain_median,complete)
          :: relax_and_reconstruct([x2,x5,x3,x0],100) satisfy;
        """;
    String out = run(fixedOutputs, "-a", "-f", "--lcg", "off")[0];
    assertEquals(1, printedSolutions(out).size(), out);
    assertTrue(out.contains("=========="), out);
  }

  /**
   * LCG enumerates every solution whatever the exploration of the annotation, but after 1000
   * solutions found almost without conflicts it gave the rest to the annotation's search without
   * learning, which applied lds(1) and stopped: -a printed 1001 of the 6^4 = 1296 solutions and no
   * status, -n 1200 printed 1001. An LDS or credit annotation now keeps LCG to the end.
   */
  @Test
  void lcgEnumerationIsNotCutByAnLdsAnnotation() throws IOException {
    String model =
        """
        var 1..6: a :: output_var; var 1..6: b :: output_var;
        var 1..6: c :: output_var; var 1..6: d :: output_var;
        constraint int_lin_le([1,1,1,1],[a,b,c,d],100);
        solve :: int_search([a,b,c,d],input_order,indomain_min,lds(1)) satisfy;
        """;
    String out = run(model, "--lcg", "on", "-a")[0];
    List<String> solutions = printedSolutions(out);
    assertEquals(1296, new HashSet<>(solutions).size(), out.substring(out.length() - 200));
    assertEquals(1296, solutions.size());
    assertTrue(out.endsWith("==========\n"), out.substring(out.length() - 200));
    out = run(model, "--lcg", "on", "-n", "1200")[0];
    solutions = printedSolutions(out);
    assertEquals(1200, new HashSet<>(solutions).size(), out.substring(out.length() - 200));
    assertEquals(1200, solutions.size());
  }

  /**
   * -n N with N > 1 sets all solutions, so a restart annotation on a satisfaction model stopped
   * with the error of -a ("cannot be used in restart search") although -a was not given. -n N now
   * searches without restarts: 7 distinct solutions for -n 7, and the 78 of the model (brute force)
   * with the status for -n 100.
   */
  @Test
  void numberOfSolutionsWithARestartAnnotationOnASatisfactionModel() throws IOException {
    String model =
        """
        var 1..4: a :: output_var; var 1..4: b :: output_var;
        var 1..4: c :: output_var; var 1..4: d :: output_var;
        constraint int_lin_le([1,1,1,1],[a,b,c,d],9);
        constraint int_ne(a,b);
        solve :: int_search([a,b,c,d],input_order,indomain_min,complete) :: restart_luby(1)
          satisfy;
        """;
    for (String lcg : new String[] {"on", "off"}) {
      String out = run(model, "--lcg", lcg, "-n", "7")[0];
      List<String> solutions = printedSolutions(out);
      assertEquals(7, new HashSet<>(solutions).size(), out);
      assertEquals(7, solutions.size(), out);
      out = run(model, "--lcg", lcg, "-n", "100")[0];
      solutions = printedSolutions(out);
      assertEquals(78, new HashSet<>(solutions).size(), out);
      assertEquals(78, solutions.size(), out);
      assertTrue(out.endsWith("==========\n"), out);
    }
  }

  /**
   * MiniZinc names in defines_var a variable that the constraint only restricts (int_lin_le(h, x),
   * int_ne(x3, d0)). Taken as fixed by the output, -a printed an output once per value of it: 6
   * lines for the 3 values of x on the search of the annotation, and 40 lines for one output under
   * free search with relax_and_reconstruct. Only a constraint that fixes the variable counts now.
   */
  @Test
  void nonFunctionalDefinitionsDoNotRepeatOutputsUnderAllSolutions() throws IOException {
    String restricts =
        """
        var 1..3: x :: output_var;
        var 1..5: h :: is_defined_var;
        var 1..3: g;
        constraint int_lin_le([1,-1],[h,x],0) :: defines_var(h);
        constraint int_ne(g,h);
        solve :: int_search([h],input_order,indomain_min,complete)
          :: relax_and_reconstruct([x,h],50) satisfy;
        """;
    String out = run(restricts, "-a", "--lcg", "off")[0];
    List<String> solutions = printedSolutions(out);
    assertEquals(3, solutions.size(), out);
    assertEquals(3, new HashSet<>(solutions).size(), out);
    assertTrue(out.contains("=========="), out);
    String differs =
        """
        var {-2,1,6}: x0 :: output_var;
        var bool: x1;
        var -3..0: x2 :: output_var;
        var {0,3,4,5}: x3;
        array [1..4] of var bool: a1 :: output_array([1..4]) = [x1,x1,x1,false];
        var -20..20: d0 :: is_defined_var;
        constraint int_min(x2,x3,x0);
        constraint int_lin_ne([-2, 2, 1],[x3,x2,x0],7);
        constraint int_times(x2,x0,x3);
        constraint int_le_reif(x0,x2,x1);
        constraint int_ne(x3,d0) :: defines_var(d0);
        solve :: int_search([x0,x3,x2],dom_w_deg,indomain_min,complete)
          :: relax_and_reconstruct([x0,x2],30) satisfy;
        """;
    for (String[] options : new String[][] {{"-a", "-f", "--lcg", "off"}, {"-a", "--lcg", "off"}}) {
      out = run(differs, options)[0];
      assertEquals(1, printedSolutions(out).size(), Arrays.toString(options) + out);
      assertTrue(out.contains("=========="), out);
    }
  }

  /**
   * A defines_var on a constraint that fixes the variable from the others (the result m of
   * jacop_minimum(m, x), y of jacop_array_var_int_element_nonshifted(i, xs, y, min)) lets the
   * output determine it, so -a keeps no output of the solutions to tell repeats apart: without
   * this, a model with millions of solutions ran out of memory. A definition by a variable that
   * occurs twice (int_plus(d, a, d) fixes a = 0, not d) is not trusted, and its output is printed
   * once.
   */
  @Test
  void functionalDefinitionsKeepNoOutputsUnderAllSolutions() throws IOException {
    String[] functional = {
      "constraint jacop_minimum(m,[x,y]) :: defines_var(m);",
      "constraint jacop_maximum(m,[x,y]) :: defines_var(m);",
      "constraint jacop_array_var_int_element_nonshifted(x,[x,y,1,2],m,0) :: defines_var(m);",
      "constraint int_lin_eq([2,-1,-1],[m,x,y],0) :: defines_var(m);",
    };
    for (String definition : functional) {
      String model =
          """
          var 0..3: x :: output_var;
          var 0..3: y :: output_var;
          var -10..10: m :: is_defined_var;
          %s
          solve :: int_search([m,x,y],input_order,indomain_min,complete) satisfy;
          """
              .formatted(definition);
      String out = run(model, "-a", "--lcg", "off", "-s", "--search-statistics")[0];
      assertTrue(out.contains("%%%mzn-stat: solutions="), out);
      List<String> solutions = printedSolutions(out);
      int expected = definition.contains("int_lin_eq") ? 8 : 16;
      assertEquals(expected, new HashSet<>(solutions).size(), definition + out);
      assertEquals(expected, solutions.size(), definition + out);
      assertFalse(out.contains("peakOutputKeys"), definition + out);
    }
    String repeated =
        """
        var 0..3: a :: output_var;
        var 1..3: d :: is_defined_var;
        constraint int_plus(d,a,d) :: defines_var(d);
        solve :: int_search([d,a],input_order,indomain_min,complete) satisfy;
        """;
    String out = run(repeated, "-a", "--lcg", "off", "-s")[0];
    assertEquals(List.of("a = 0;\n"), printedSolutions(out), out);
  }

  /**
   * -p is ignored for all solutions of a satisfaction model, but the single run then enumerated
   * without LCG, as LCG on by default leaves -p to the portfolio: the lds(1) limit of the
   * annotation, which LCG ignores, stopped -a -p 3 after 5 of the 6^4 = 1296 solutions without a
   * status, where the run without -p printed all of them. Under the default LCG both print all.
   */
  @Test
  void allSolutionsWithIgnoredPortfolioEnumerateAsOneThread() throws IOException {
    String model =
        """
        var 1..6: a :: output_var; var 1..6: b :: output_var;
        var 1..6: c :: output_var; var 1..6: d :: output_var;
        constraint int_lin_le([1,1,1,1],[a,b,c,d],100);
        solve :: int_search([a,b,c,d],input_order,indomain_min,lds(1)) satisfy;
        """;
    String lcg = System.clearProperty("jacop.lcg");
    try {
      String out = run(model, "-a", "-p", "3")[0];
      List<String> solutions = printedSolutions(out);
      assertEquals(
          1296, new HashSet<>(solutions).size(), out.substring(0, Math.min(200, out.length())));
      assertEquals(1296, solutions.size());
      assertTrue(out.endsWith("==========\n"), out.substring(Math.max(0, out.length() - 200)));
    } finally {
      restoreProperty("jacop.lcg", lcg);
    }
  }

  /**
   * The completion search after a float_search annotation left out every float MiniZinc introduced,
   * also the f of let {var -1.0..1.0: f} in f * (-f) >= 0.1, which no constraint defines: it was
   * never split, and the unsatisfiable model printed a solution. With
   * org.jacop.fz.splitComputedFloats set to leaf (the default) or solution it is split as the
   * floats of the model; false keeps the completion search as it was.
   */
  @Test
  void completionSplitsAnIntroducedFloatWithoutDefinition() throws IOException {
    for (String mode : SPLIT_MODES) {
      String model =
          """
          var -1.0..1.0: x:: output_var;
          var -1.0..1.0: X_INTRODUCED_0_ ::var_is_introduced ;
          var -1.0..1.0: X_INTRODUCED_2_ ::var_is_introduced :: is_defined_var;
          var 0.1..1.0: X_INTRODUCED_3_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_4_ ::var_is_introduced  = [x];
          constraint float_lin_eq([-1.0,-1.0],[X_INTRODUCED_0_,X_INTRODUCED_2_],-0.0):: defines_var(X_INTRODUCED_2_);
          constraint float_times(X_INTRODUCED_0_,X_INTRODUCED_2_,X_INTRODUCED_3_):: defines_var(X_INTRODUCED_3_);
          solve :: float_search(X_INTRODUCED_4_,0.001,input_order,indomain_split,complete) satisfy;
          """;
      String out = runSplitting(mode, model)[0];
      assertTrue(out.contains("=====UNSATISFIABLE=====") && !out.contains("----------"), out);
    }
  }

  /**
   * The minimum of u = x + f * f with f * f >= 0.25 is 0.25; with f, which no constraint defines,
   * left out of the completion search the optimisation printed u = 0.0 and ==========.
   */
  @Test
  void completionSplitsAnIntroducedFloatOfTheObjective() throws IOException {
    for (String mode : SPLIT_MODES) {
      String model =
          """
          array [1..3] of float: X_INTRODUCED_7_ = [1.0,-1.0,1.0];
          var 0.0..1.0: x:: output_var;
          var 0.0..1.0: u:: output_var:: is_defined_var;
          var -1.0..1.0: X_INTRODUCED_1_ ::var_is_introduced ;
          var -1.0..1.0: X_INTRODUCED_3_ ::var_is_introduced :: is_defined_var;
          var -1.0..1.0: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
          var 0.25..1.0: X_INTRODUCED_8_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_9_ ::var_is_introduced  = [x];
          constraint float_lin_eq(X_INTRODUCED_7_,[u,x,X_INTRODUCED_4_],-0.0):: defines_var(u);
          constraint float_lin_eq([-1.0,-1.0],[X_INTRODUCED_1_,X_INTRODUCED_3_],-0.0):: defines_var(X_INTRODUCED_3_);
          constraint float_times(X_INTRODUCED_1_,X_INTRODUCED_3_,X_INTRODUCED_4_):: defines_var(X_INTRODUCED_4_);
          constraint float_times(X_INTRODUCED_1_,X_INTRODUCED_1_,X_INTRODUCED_8_):: defines_var(X_INTRODUCED_8_);
          solve :: float_search(X_INTRODUCED_9_,0.01,input_order,indomain_split,complete) minimize u;
          """;
      String out = runSplitting(mode, model)[0];
      assertTrue(out.contains("=========="), out);
      java.util.regex.Matcher u = java.util.regex.Pattern.compile("u = (\\S+);").matcher(out);
      double last = Double.NaN;
      while (u.find()) {
        last = Double.parseDouble(u.group(1));
      }
      assertEquals(0.25, last, 0.01, out);
    }
  }

  /**
   * The complementary search (-cs) splits the printed floats and those that no constraint defines:
   * an output y = x * x is a value, not the interval y::{2.249..2.251} that MiniZinc rejects; the f
   * of let {var -1.0..1.0: f} in f * (-f) >= 0.1 is split, so the model stays unsatisfiable; and
   * the minimum of u = x + f * f with f * f >= 0.25 stays 0.25.
   */
  @Test
  void complementarySearchSplitsOutputsAndUndefinedIntroducedFloats() throws IOException {
    for (String mode : SPLIT_MODES) {
      String output =
          """
          var -2.0..2.0: x:: output_var;
          var 1.0..4.0: y:: is_defined_var:: output_var;
          var 0.0..2.0: X_INTRODUCED_0_ ::var_is_introduced ;
          var -1.5..0.5: X_INTRODUCED_3_ ::var_is_introduced :: is_defined_var;
          var 0.0..1.5: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_6_ ::var_is_introduced  = [x];
          constraint float_sqrt(y,X_INTRODUCED_0_);
          constraint float_abs(X_INTRODUCED_3_,X_INTRODUCED_4_):: ctx_neg:: defines_var(X_INTRODUCED_4_);
          constraint float_times(x,x,y):: defines_var(y);
          constraint float_lin_eq([1.0,-1.0],[X_INTRODUCED_0_,X_INTRODUCED_3_],1.5):: defines_var(X_INTRODUCED_3_);
          solve :: float_search(X_INTRODUCED_6_,0.001,input_order,indomain_split,complete) minimize X_INTRODUCED_4_;
          """;
      String out = runSplitting(mode, output, "-cs")[0];
      assertTrue(out.contains("==========") && !out.contains("{"), out);
      String undefined =
          """
          var -1.0..1.0: x:: output_var;
          var -1.0..1.0: X_INTRODUCED_0_ ::var_is_introduced ;
          var -1.0..1.0: X_INTRODUCED_2_ ::var_is_introduced :: is_defined_var;
          var 0.1..1.0: X_INTRODUCED_3_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_4_ ::var_is_introduced  = [x];
          constraint float_lin_eq([-1.0,-1.0],[X_INTRODUCED_0_,X_INTRODUCED_2_],-0.0):: defines_var(X_INTRODUCED_2_);
          constraint float_times(X_INTRODUCED_0_,X_INTRODUCED_2_,X_INTRODUCED_3_):: defines_var(X_INTRODUCED_3_);
          solve :: float_search(X_INTRODUCED_4_,0.001,input_order,indomain_split,complete) satisfy;
          """;
      out = runSplitting(mode, undefined, "-cs")[0];
      assertTrue(out.contains("=====UNSATISFIABLE=====") && !out.contains("----------"), out);
      String objective =
          """
          array [1..3] of float: X_INTRODUCED_7_ = [1.0,-1.0,1.0];
          var 0.0..1.0: x:: output_var;
          var 0.0..1.0: u:: output_var:: is_defined_var;
          var -1.0..1.0: X_INTRODUCED_1_ ::var_is_introduced ;
          var -1.0..1.0: X_INTRODUCED_3_ ::var_is_introduced :: is_defined_var;
          var -1.0..1.0: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
          var 0.25..1.0: X_INTRODUCED_8_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_9_ ::var_is_introduced  = [x];
          constraint float_lin_eq(X_INTRODUCED_7_,[u,x,X_INTRODUCED_4_],-0.0):: defines_var(u);
          constraint float_lin_eq([-1.0,-1.0],[X_INTRODUCED_1_,X_INTRODUCED_3_],-0.0):: defines_var(X_INTRODUCED_3_);
          constraint float_times(X_INTRODUCED_1_,X_INTRODUCED_3_,X_INTRODUCED_4_):: defines_var(X_INTRODUCED_4_);
          constraint float_times(X_INTRODUCED_1_,X_INTRODUCED_1_,X_INTRODUCED_8_):: defines_var(X_INTRODUCED_8_);
          solve :: float_search(X_INTRODUCED_9_,0.01,input_order,indomain_split,complete) minimize u;
          """;
      out = runSplitting(mode, objective, "-cs")[0];
      assertTrue(out.contains("=========="), out);
      java.util.regex.Matcher u = java.util.regex.Pattern.compile("u = (\\S+);").matcher(out);
      double last = Double.NaN;
      while (u.find()) {
        last = Double.parseDouble(u.group(1));
      }
      assertEquals(0.25, last, 0.01, out);
    }
  }

  /**
   * A float that a constraint computes from the printed ones is only as narrow as the precision
   * times the derivative of its definition: with x split to 0.001, h = 2000 x - 617 is 2 wide and h
   * * (-h) >= 0.1 was not refuted, so the completion search, which left every introduced float to
   * propagation, printed a solution of an unsatisfiable model. With
   * org.jacop.fz.splitComputedFloats a computed float is split before the others while it is wider
   * than the precision (leaf), or by a search run when a solution is about to be accepted
   * (solution); a cycle of definitions (f = -nf, nf = -f) defines neither, and a float named by
   * defines_var but not declared introduced is no intermediate result. The same holds with -cs.
   */
  @Test
  void completionSplitsComputedFloatsThatStayWide() throws IOException {
    for (String mode : SPLIT_MODES) {
      String amplified =
          """
          array [1..2] of float: X_INTRODUCED_2_ = [1.0,-2000.0];
          var 0.0..1.0: x:: output_var;
          var -617.0..1383.0: h:: is_defined_var;
          var -1383.0..617.0: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
          var 0.1..853311.0: X_INTRODUCED_5_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_6_ ::var_is_introduced  = [x];
          constraint float_lin_eq(X_INTRODUCED_2_,[h,x],-617.0):: defines_var(h);
          constraint float_lin_eq([-1.0,-1.0],[h,X_INTRODUCED_4_],-0.0):: defines_var(X_INTRODUCED_4_);
          constraint float_times(h,X_INTRODUCED_4_,X_INTRODUCED_5_):: defines_var(X_INTRODUCED_5_);
          solve :: float_search(X_INTRODUCED_6_,0.001,input_order,indomain_split,complete) satisfy;
          """;
      String cycle =
          """
          var -1.0..1.0: x:: output_var;
          var -1.0..1.0: f :: var_is_introduced :: is_defined_var;
          var -1.0..1.0: nf :: var_is_introduced :: is_defined_var;
          var 0.1..1.0: p :: var_is_introduced :: is_defined_var;
          constraint float_lin_eq([1.0,1.0],[f,nf],0.0):: defines_var(nf);
          constraint float_lin_eq([1.0,1.0],[nf,f],0.0):: defines_var(f);
          constraint float_times(f,nf,p):: defines_var(p);
          solve :: float_search([x],0.001,input_order,indomain_split,complete) satisfy;
          """;
      String plain =
          """
          array [1..2] of float: X_INTRODUCED_2_ = [1.0,-2000.0];
          var 0.0..1.0: x:: output_var;
          var -617.0..1383.0: h;
          var -1383.0..617.0: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
          var 0.1..853311.0: X_INTRODUCED_5_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_6_ ::var_is_introduced  = [x];
          constraint float_lin_eq(X_INTRODUCED_2_,[h,x],-617.0):: defines_var(h);
          constraint float_lin_eq([-1.0,-1.0],[h,X_INTRODUCED_4_],-0.0):: defines_var(X_INTRODUCED_4_);
          constraint float_times(h,X_INTRODUCED_4_,X_INTRODUCED_5_):: defines_var(X_INTRODUCED_5_);
          solve :: float_search(X_INTRODUCED_6_,0.001,input_order,indomain_split,complete) satisfy;
          """;
      for (String model : new String[] {amplified, cycle, plain}) {
        for (String[] options : new String[][] {{}, {"-cs"}}) {
          String out = runSplitting(mode, model, options)[0];
          assertTrue(out.contains("=====UNSATISFIABLE=====") && !out.contains("----------"), out);
        }
      }
    }
  }

  /**
   * The optimum of minimize t with h * (-h) >= 0.1 - t, h = 2000 x - 617, is 0.1, and that of
   * maximize obj = h * (-h) is 0: with h left wide the search claimed t = 0.0005 and obj = 0.33
   * optimal, values no solution has. The printed x is a point of the box the check of a float
   * objective found, not of the wider box above it: x = 0.30810546875, printed with t = 0.1001 and
   * obj = -1.4e-5, has h * (-h) = -0.62.
   */
  @Test
  void completionSplitsComputedFloatsOfTheObjective() throws IOException {
    for (String mode : SPLIT_MODES) {
      String minimize =
          """
          array [1..2] of float: X_INTRODUCED_7_ = [-1.0,-1.0];
          var 0.0..1.0: x:: output_var;
          var 0.0..1.0: t:: output_var;
          var -617.0..1383.0: X_INTRODUCED_2_ ::var_is_introduced :: is_defined_var;
          var -1383.0..617.0: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
          var -1912689.0..853311.0: X_INTRODUCED_5_ ::var_is_introduced :: is_defined_var;
          array [1..2] of var float: X_INTRODUCED_8_ ::var_is_introduced  = [x,t];
          constraint float_lin_le(X_INTRODUCED_7_,[X_INTRODUCED_5_,t],-0.1);
          constraint float_lin_eq([2000.0,-1.0],[x,X_INTRODUCED_2_],617.0):: defines_var(X_INTRODUCED_2_);
          constraint float_lin_eq([-2000.0,-1.0],[x,X_INTRODUCED_4_],-617.0):: defines_var(X_INTRODUCED_4_);
          constraint float_times(X_INTRODUCED_2_,X_INTRODUCED_4_,X_INTRODUCED_5_):: defines_var(X_INTRODUCED_5_);
          solve :: float_search(X_INTRODUCED_8_,0.001,input_order,indomain_split,complete) minimize t;
          """;
      String maximize =
          """
          var 0.0..1.0: x:: output_var;
          var -10.0..10.0: obj:: is_defined_var:: output_var;
          var -617.0..1383.0: X_INTRODUCED_2_ ::var_is_introduced :: is_defined_var;
          var -1383.0..617.0: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_6_ ::var_is_introduced  = [x];
          constraint float_times(X_INTRODUCED_2_,X_INTRODUCED_4_,obj):: defines_var(obj);
          constraint float_lin_eq([2000.0,-1.0],[x,X_INTRODUCED_2_],617.0):: defines_var(X_INTRODUCED_2_);
          constraint float_lin_eq([-2000.0,-1.0],[x,X_INTRODUCED_4_],-617.0):: defines_var(X_INTRODUCED_4_);
          solve :: float_search(X_INTRODUCED_6_,0.001,input_order,indomain_split,complete) maximize obj;
          """;
      for (String[] options : new String[][] {{}, {"-cs"}}) {
        String out = runSplitting(mode, minimize, options)[0];
        assertTrue(out.contains("=========="), out);
        assertEquals(0.1, lastValue(out, "t"), 0.001, out);
        // every printed point is a solution: h * (-h) >= 0.1 - t with h = 2000 x - 617
        for (String solution : out.split("----------")) {
          if (solution.contains("x = ")) {
            double h = 2000 * lastValue(solution, "x") - 617;
            assertTrue(-h * h >= 0.1 - lastValue(solution, "t") - 0.002, solution);
          }
        }
        out = runSplitting(mode, maximize, options)[0];
        assertTrue(out.contains("=========="), out);
        assertEquals(0.0, lastValue(out, "obj"), 0.001, out);
        // and its obj is h * (-h) at the printed x
        for (String solution : out.split("----------")) {
          if (solution.contains("x = ")) {
            double h = 2000 * lastValue(solution, "x") - 617;
            assertEquals(-h * h, lastValue(solution, "obj"), 0.002, solution);
          }
        }
      }
    }
  }

  /**
   * The printed x0 of sin(2400004 x0 + 735982.44) = 1 is a point where the sine is 1: the computed
   * argument, 2400 wide when x0 is 0.001 wide, is split to the precision, and the box it is split
   * to narrows x0. The solution check used to undo that box, and x0 = -1.9996, with a sine of 0.83,
   * was printed.
   */
  @Test
  void completionPrintsTheFloatsOfTheBoxOfTheComputedOnes() throws IOException {
    String model =
        """
        array [1..1] of float: X_INTRODUCED_0_ = [600000.0];
        var -2.0..3.0: x0:: output_var;
        var -4064025.56..7935994.439999999: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
        array [1..1] of var float: X_INTRODUCED_8_ ::var_is_introduced  = [x0];
        constraint float_sin(X_INTRODUCED_4_,1.0);
        constraint float_lin_le(X_INTRODUCED_0_,[x0],-183995.6);
        constraint float_lin_eq([2400004.0,-1.0],[x0,X_INTRODUCED_4_],-735982.4399999999):: defines_var(X_INTRODUCED_4_);
        solve :: float_search(X_INTRODUCED_8_,0.001,input_order,indomain_split,complete) satisfy;
        """;
    for (String mode : SPLIT_MODES) {
      String out = runSplitting(mode, model)[0];
      assertTrue(out.contains("----------"), out);
      assertEquals(1.0, Math.sin(2400004.0 * lastValue(out, "x0") + 735982.4399999999), 0.01, out);
    }
  }

  /**
   * Without org.jacop.fz.splitComputedFloats the completion search splits the floats MiniZinc
   * introduced as leaf does: the unsatisfiable model of {@link
   * #completionSplitsAnIntroducedFloatWithoutDefinition()} printed a solution by default.
   */
  @Test
  void completionSplitsIntroducedFloatsByDefault() throws IOException {
    String previous = System.getProperty("org.jacop.fz.splitComputedFloats");
    System.clearProperty("org.jacop.fz.splitComputedFloats");
    try {
      assertEquals("leaf", Tables.splitComputedFloatsMode());
      String model =
          """
          var -1.0..1.0: x:: output_var;
          var -1.0..1.0: X_INTRODUCED_0_ ::var_is_introduced ;
          var -1.0..1.0: X_INTRODUCED_2_ ::var_is_introduced :: is_defined_var;
          var 0.1..1.0: X_INTRODUCED_3_ ::var_is_introduced :: is_defined_var;
          array [1..1] of var float: X_INTRODUCED_4_ ::var_is_introduced  = [x];
          constraint float_lin_eq([-1.0,-1.0],[X_INTRODUCED_0_,X_INTRODUCED_2_],-0.0):: defines_var(X_INTRODUCED_2_);
          constraint float_times(X_INTRODUCED_0_,X_INTRODUCED_2_,X_INTRODUCED_3_):: defines_var(X_INTRODUCED_3_);
          solve :: float_search(X_INTRODUCED_4_,0.001,input_order,indomain_split,complete) satisfy;
          """;
      String out = run(model)[0];
      assertTrue(out.contains("=====UNSATISFIABLE=====") && !out.contains("----------"), out);
    } finally {
      if (previous != null) {
        System.setProperty("org.jacop.fz.splitComputedFloats", previous);
      }
    }
  }

  /** The values of org.jacop.fz.splitComputedFloats that split the computed floats. */
  private static final String[] SPLIT_MODES = {"leaf", "solution"};

  /** Runs the model with org.jacop.fz.splitComputedFloats set to the mode. */
  private String[] runSplitting(String mode, String model, String... options) throws IOException {
    String previous = System.getProperty("org.jacop.fz.splitComputedFloats");
    System.setProperty("org.jacop.fz.splitComputedFloats", mode);
    try {
      return run(model, options);
    } finally {
      if (previous == null) {
        System.clearProperty("org.jacop.fz.splitComputedFloats");
      } else {
        System.setProperty("org.jacop.fz.splitComputedFloats", previous);
      }
    }
  }

  private static double lastValue(String out, String name) {
    java.util.regex.Matcher m =
        java.util.regex.Pattern.compile("(?m)^" + name + " = (\\S+);").matcher(out);
    double last = Double.NaN;
    while (m.find()) {
      last = Double.parseDouble(m.group(1));
    }
    return last;
  }

  // a var float declared without bounds is created over JaCoP's float range, -1e150..1e150, without
  // being noted as narrowed: f >= 1e200 failed while it was read and answered UNSATISFIABLE, and
  // so did g = f * f with f >= 1e100, and a search that failed only because g cannot pass 1e150
  @Test
  void floatDeclaredWithoutBoundsProvesNoUnsatisfiability() throws IOException {
    String search =
        """
        var float: f :: output_var;
        var float: g :: output_var;
        var bool: c1 :: output_var;
        var bool: c2 :: output_var;
        var bool: c3 :: output_var;
        array [1..4] of var 1..3: x :: output_array([1..4]);
        var bool: e12;
        var bool: e13;
        var bool: e14;
        var bool: e23;
        var bool: e24;
        var bool: e34;
        constraint int_ne_reif(x[1],x[2],e12);
        constraint int_ne_reif(x[1],x[3],e13);
        constraint int_ne_reif(x[1],x[4],e14);
        constraint int_ne_reif(x[2],x[3],e23);
        constraint int_ne_reif(x[2],x[4],e24);
        constraint int_ne_reif(x[3],x[4],e34);
        constraint array_bool_and([e12,e13,e14,e23,e24,e34],c3);
        constraint float_times(f,f,g);
        constraint float_le_reif(1.0e100,f,c1);
        constraint float_le_reif(f,-1.0e100,c2);
        constraint bool_clause([c1,c2,c3],[]);
        solve satisfy;
        """;
    String[] models = {
      "var float: f :: output_var;\nconstraint float_le(1.0e200,f);\nsolve satisfy;\n",
      "array [1..2] of var float: a :: output_array([1..2]);\n"
          + "constraint float_lin_le([1.0,-1.0],a,-3.0e150);\nsolve satisfy;\n",
      "var float: f :: output_var;\nvar float: g :: output_var;\nconstraint float_times(f,f,g);\n"
          + "constraint float_le(1.0e100,f);\nsolve minimize f;\n",
      search,
      // f = 0, fixed by g = 1e140 f + 1e150 at the end of the range, was folded into the row
      // x0 + x2 - f <= 0 as a constant, so the relaxation's proof over its rows rested on the range
      // too; f = 20 and x0 = x2 = 5 is a solution
      """
      var float: f :: output_var;
      var float: g :: output_var;
      var float: x0 :: output_var;
      var float: x2 :: output_var;
      var float: obj :: output_var;
      constraint float_le(0.0,f);
      constraint float_lin_eq([1.0,-1.0e140],[g,f],1.0e150);
      constraint float_lin_le([1.0,1.0,-1.0],[x0,x2,f],0.0);
      constraint float_lin_le([-1.0,-1.0],[x0,x2],-10.0);
      constraint float_lin_eq([1.0,3.0,-1.0],[x0,x2,obj],0.0);
      solve minimize obj;
      """,
      // a var float equal to one without bounds, and an element of an array with a value
      "var float: f :: output_var;\nvar float: g :: output_var = f;\n"
          + "constraint float_le(1.0e200,g);\nsolve satisfy;\n",
      "var float: f;\narray[1..2] of var float: a :: output_array([1..2]) = [1.0,f];\n"
          + "constraint float_le(1.0e200,a[2]);\nsolve satisfy;\n",
      // exp of an integer image may pass the range: g = exp(1e6) is no proof
      "var 0..1000000: x;\nvar float: f;\nvar float: g :: output_var;\n"
          + "constraint int2float(x,f);\nconstraint float_exp(f,g);\n"
          + "constraint float_le(1.0e200,g);\nsolve satisfy;\n",
      // images of bounded arguments beyond 1e140: a product, a quotient by a small divisor and a
      // power with a negative exponent of a small base, each reaching 1e160 or more
      "var 0.0..1.0e100: a;\nvar 0.0..1.0e100: b;\nvar float: c;\n"
          + "constraint float_times(a,b,c);\nconstraint float_le(1.0e160,c);\nsolve satisfy;\n",
      "var 1.0e-100..1.0: b;\nvar 0.0..1.0e100: a;\nvar float: c;\n"
          + "constraint float_div(a,b,c);\nconstraint float_le(1.0e160,c);\nsolve satisfy;\n",
      "var 1.0e-100..1.0: x;\nvar -2.0..-1.0: y;\nvar float: z;\n"
          + "constraint float_pow(x,y,z);\nconstraint float_le(1.0e160,z);\nsolve satisfy;\n"
    };
    for (String model : models) {
      for (String[] options : new String[][] {{}, {"--lcg", "off"}}) {
        String out = run(model, options)[0];
        assertTrue(out.contains("=====UNKNOWN=====\n"), out);
        assertFalse(out.contains("UNSATISFIABLE"), out);
      }
    }
    // a var float equal to a bounded one, or declared with bounds, still proves
    String bounded =
        """
        var 0.0..1.0: g :: output_var;
        var float: f :: output_var = g;
        constraint float_le(2.0,f);
        solve satisfy;
        """;
    assertTrue(run(bounded)[0].contains("=====UNSATISFIABLE=====\n"));
    // a var float that no constraint names, or that only int2float sets from an integer, takes no
    // value beyond the range: the unsatisfiable integer part still proves
    String channel =
        """
        var float: f :: output_var;
        var float: u :: output_var;
        var 0..3: x :: output_var;
        var 0..3: y :: output_var;
        constraint int2float(x,f);
        constraint int_lt(x,y);
        constraint int_lt(y,x);
        solve satisfy;
        """;
    // the int2float image of an integer is bounded by it, also when other constraints name it
    // (FloatBuiltinsFuzzTest); a var float with a value is a constant that the rows of the
    // relaxation may take as one
    String image =
        """
        var 2..3: x0;
        var float: f0;
        var 0..2: x1;
        var -10.0..10.0: f1;
        constraint int2float(x0,f0);
        constraint int2float(x1,f1);
        constraint float_lin_eq([-0.25,-3.00],[f0,f1],-1.50);
        solve satisfy;
        """;
    String constant =
        """
        var float: x :: output_var;
        var float: y :: output_var;
        var float: obj :: output_var;
        var float: k :: output_var = 3.0;
        constraint float_lin_le([1.0,1.0],[x,y],0.0);
        constraint float_lin_le([-1.0,-1.0],[x,y],-10.0);
        constraint float_lin_eq([1.0,3.0,-1.0],[x,y,obj],0.0);
        solve minimize obj;
        """;
    // the logarithm of an integer image is bounded too, whatever constraints name it
    String logarithm =
        """
        var -1..-1: x0 :: output_var;
        var float: f0;
        var bool: b :: output_var;
        var float: r;
        constraint int2float(x0,f0);
        constraint float_log2(f0,r);
        constraint float_le_reif(r,-3.50,b);
        solve satisfy;
        """;
    for (String model : new String[] {channel, image, constant, logarithm}) {
      for (String[] options : new String[][] {{}, {"--lcg", "off"}, {"--lcg", "on"}}) {
        String out = run(model, options)[0];
        assertTrue(out.contains("=====UNSATISFIABLE=====\n"), out);
      }
    }
  }

  // an initial value a[i] beyond the array threw ArrayIndexOutOfBoundsException, reported as a
  // JaCoP internal error, and x[1] on a variable that is no array a NullPointerException with its
  // stack trace; reached by the goals too, whose copies are declared equal to the goal
  @Test
  void initialValueOfAnElementOutsideAnArrayIsAnError() throws IOException {
    String[][] cases = {
      {
        "array[1..2] of var 0..3: a;\nvar int: g :: output_var = a[3];\nsolve satisfy;\n",
        "%% Error: Index out of bound for a[3]"
      },
      {
        "var 0..3: x :: output_var;\nvar int: g :: output_var = x[1];\nsolve satisfy;\n",
        "%% Error: Symbol \"x\" does not have assigned value when refered; execution aborted"
      },
      {
        "array[1..2] of var 0..3: a :: output_array([1..2]);\n"
            + "solve :: goal_hierarchy([max_goal(a[3]),max_goal(a[1])]) satisfy;\n",
        "%% Error: Index out of bound for a[3]"
      },
      {
        "array[1..2] of int: a = [1,2];\nvar int: g :: output_var = a[3];\nsolve satisfy;\n",
        "%% Error: Index out of bound for a[3]"
      },
      {
        "array[1..2] of float: a = [1.0,2.0];\nvar float: g :: output_var = a[3];\nsolve satisfy;\n",
        "%% Error: Index out of bound for a[3]"
      },
      {
        "var 0..3: x :: output_var;\n"
            + "solve :: goal_hierarchy([max_goal(x[1]),min_goal(x)]) satisfy;\n",
        "%% Error: Symbol \"x\" does not have assigned value when refered; execution aborted"
      }
    };
    for (String[] c : cases) {
      String[] out = run(c[0]);
      String all = out[0] + out[1];
      assertTrue(all.contains(c[1] + "\n"), all);
      assertFalse(all.contains("Exception"), all);
    }
  }

  // float_pow with a variable exponent pruned a negative base, posting x^y as exp(y * ln(x)):
  // (-2)^2 = 4 and (-2)^3 = -8 were lost and the model answered UNSATISFIABLE. A negative base has
  // a power for an integral exponent, |x|^y with the sign of the parity of y
  @Test
  void floatPowerOfANegativeBaseWithAVariableIntegralExponent() throws IOException {
    String model =
        """
        var -2..-2: x :: output_var;
        var 2..3: y :: output_var;
        var float: f;
        var float: g;
        var float: z;
        var bool: b :: output_var;
        constraint int2float(x,f);
        constraint int2float(y,g);
        constraint float_pow(f,g,z);
        constraint float_lt_reif(z,0.0,b);
        solve :: seq_search([int_search([x,y],input_order,indomain_min,complete),\
        bool_search([b],input_order,indomain_min,complete)]) satisfy;
        """;
    String all =
        "x = -2;\ny = 2;\nb = false;\n----------\nx = -2;\ny = 3;\nb = true;\n----------\n"
            + "==========\n";
    for (String[] options : new String[][] {{"-a"}, {"-a", "-f"}, {"-a", "--presolve", "on"}}) {
      assertEquals(all, run(model, options)[0]);
    }
    // a non-integral exponent leaves a negative base no power
    String fractional =
        """
        var -2.0..-1.0: x;
        var 0.25..0.75: y;
        var float: z;
        constraint float_pow(x,y,z);
        solve satisfy;
        """;
    assertTrue(run(fractional)[0].contains("=====UNSATISFIABLE====="));
  }

  // a comparison of a variable fixed beyond JaCoP's range (a constant element of an array of
  // variables) with a constant beyond the range was decided as if the variable were 0: int_le(
  // 600000000, a[1]) with a[1] = 600000000 answered UNSATISFIABLE and int_le_reif set b to false
  @Test
  void comparisonOfAVariableFixedBeyondTheRangeWithAConstantBeyondIt() throws IOException {
    String[] operators = {"eq", "ne", "le", "lt", "ge", "gt"};
    int[][] pairs = {
      {600000000, 600000000},
      {600000000, 700000000},
      {600000000, -600000000},
      {-600000000, -600000001},
      {Integer.MAX_VALUE, Integer.MAX_VALUE},
      {Integer.MIN_VALUE, 600000000}
    };
    for (int[] pair : pairs) {
      for (String op : operators) {
        for (String form : new String[] {"", "_reif", "_imp"}) {
          if ((op.equals("ge") || op.equals("gt")) && !form.equals("_imp")) {
            continue;
          }
          for (boolean constantFirst : new boolean[] {false, true}) {
            String args = constantFirst ? pair[1] + ",a[1]" : "a[1]," + pair[1];
            int left = constantFirst ? pair[1] : pair[0];
            int right = constantFirst ? pair[0] : pair[1];
            boolean holds =
                switch (op) {
                  case "eq" -> left == right;
                  case "ne" -> left != right;
                  case "le" -> left <= right;
                  case "lt" -> left < right;
                  case "ge" -> left >= right;
                  default -> left > right;
                };
            String model =
                "var 0..1: x :: output_var;\narray [1..2] of var int: a = ["
                    + pair[0]
                    + ", x];\nvar bool: b :: output_var;\nconstraint int_"
                    + op
                    + form
                    + "("
                    + args
                    + (form.isEmpty() ? "" : ",b")
                    + ");\nsolve satisfy;\n";
            Set<String> expected = new TreeSet<>();
            for (int x = 0; x <= 1; x++) {
              for (boolean b : new boolean[] {false, true}) {
                boolean ok =
                    switch (form) {
                      case "" -> holds;
                      case "_reif" -> b == holds;
                      default -> !b || holds;
                    };
                if (ok) {
                  expected.add("x = " + x + ";\nb = " + b + ";\n");
                }
              }
            }
            for (String[] options : new String[][] {{"-a"}, {"-a", "--lcg", "on"}}) {
              String out = run(model, options)[0];
              Set<String> got = new TreeSet<>();
              for (String solution : out.split("----------\n")) {
                if (solution.startsWith("x = ")) {
                  got.add(solution);
                }
              }
              assertEquals(expected, got, model + out);
              assertTrue(
                  out.endsWith(expected.isEmpty() ? "=====UNSATISFIABLE=====\n" : "==========\n"),
                  model + out);
            }
          }
        }
      }
    }
    // a parameter beyond the range, alone or as an element of an int array, compares by its value
    // too, without a warning, and so does a variable fixed beyond it against a fixed Boolean
    String[][] cases = {
      {
        "int: k = 600000000;\nvar 0..1: x :: output_var;\nconstraint int_eq(k, 600000000);\n",
        "x = 0;\n----------\nx = 1;\n----------\n==========\n"
      },
      {
        "array [1..2] of int: kk = [600000000,1];\nvar 0..1: x :: output_var;\n"
            + "constraint int_le(-600000000, kk[1]);\n",
        "x = 0;\n----------\nx = 1;\n----------\n==========\n"
      },
      {
        "array [1..2] of int: kk = [600000000,1];\nvar 0..1: x :: output_var;\n"
            + "var bool: b :: output_var;\nconstraint int_le_reif(600000000, kk[1], b);\n",
        "x = 0;\nb = true;\n----------\nx = 1;\nb = true;\n----------\n==========\n"
      },
      {
        "var 0..1: x :: output_var;\narray [1..2] of var int: a = [600000000, x];\n"
            + "constraint int_le_reif(600000000, a[1], true);\n",
        "x = 0;\n----------\nx = 1;\n----------\n==========\n"
      },
      {
        "var 0..1: x :: output_var;\narray [1..2] of var int: a = [600000000, x];\n"
            + "constraint int_le_reif(600000000, a[1], false);\n",
        "=====UNSATISFIABLE=====\n"
      },
      {
        "var 0..1: x :: output_var;\narray [1..2] of var int: a = [-600000000, x];\n"
            + "var bool: b;\nconstraint bool_eq(b, false);\n"
            + "constraint int_lt_imp(a[1], -600000001, b);\n",
        "x = 0;\n----------\nx = 1;\n----------\n==========\n"
      }
    };
    for (String[] c : cases) {
      String[] out = run(c[0] + "solve satisfy;\n", "-a");
      assertEquals(c[1], out[0].replace("%% problem detected for int_le_reif\n", ""), c[0]);
      assertFalse(out[0].contains("Warning") || out[1].contains("Warning"), c[0] + out[1]);
    }
  }

  // an element outside a set array, of a set variable array, an objective, a float objective or a
  // warm start value outside its array threw ArrayIndexOutOfBoundsException, reported as a JaCoP
  // internal error, and a set element of an unknown array a NullPointerException with its trace
  @Test
  void elementOutsideAnArrayOfSetsObjectiveOrWarmStartIsAnError() throws IOException {
    String sets = "array [1..2] of set of int: s = [{1,2},{3}];\n";
    String[][] cases = {
      {
        sets
            + "set of int: q = s[3];\nvar 1..3: x :: output_var;\nconstraint set_in(x, q);\n"
            + "solve satisfy;\n",
        "%% Error: Index out of bound for s[3]"
      },
      {
        sets + "set of int: q = s[0];\nvar 1..3: x :: output_var;\nsolve satisfy;\n",
        "%% Error: Index out of bound for s[0]"
      },
      {
        sets
            + "array [1..2] of set of int: t = [s[1], s[3]];\nvar 1..3: x :: output_var;\n"
            + "constraint set_in(x, t[1]);\nsolve satisfy;\n",
        "%% Error: Index out of bound for s[3]"
      },
      {
        sets + "var set of 1..3: t :: output_var = s[3];\nsolve satisfy;\n",
        "%% Error: Index out of bound for s[3]"
      },
      {
        "set of int: q = nosuch[1];\nvar 1..3: x :: output_var;\nsolve satisfy;\n",
        "%% Error: Symbol \"nosuch\" does not have assigned value when refered; execution aborted"
      },
      {
        sets
            + "var set of 1..3: u;\n"
            + "array [1..2] of var set of int: t :: output_array([1..2]) = [u, s[3]];\n"
            + "solve satisfy;\n",
        "%% Error: Index out of bound for s[3]"
      },
      {
        "var set of 1..3: u;\narray [1..2] of var set of 1..3: vs = [u,u];\n"
            + "var set of 1..3: w :: output_var = vs[3];\nsolve satisfy;\n",
        "%% Error: Index out of bound for vs[3]"
      },
      {
        "var 1..3: u :: output_var;\narray [1..2] of var int: vs = [u,u];\nsolve minimize vs[3];\n",
        "%% Error: Index out of bound for vs[3]"
      },
      {
        "var 1.0..2.0: u :: output_var;\narray [1..2] of var float: vs = [u,u];\n"
            + "solve minimize vs[3];\n",
        "%% Error: Index out of bound for vs[3]"
      },
      {
        "array [1..2] of int: ps = [1,2];\nvar 1..3: u :: output_var;\n"
            + "solve :: int_search([u],input_order,indomain_min,complete)"
            + " :: warm_start([u],[ps[3]]) satisfy;\n",
        "%% Error: Index out of bound for ps[3]"
      }
    };
    for (String[] c : cases) {
      String[] out = run(c[0]);
      String all = out[0] + out[1];
      assertTrue(all.contains(c[1] + "\n"), c[0] + all);
      assertFalse(all.contains("Exception"), c[0] + all);
    }
    // the presolve freezes the objective before the model is read
    String floats =
        "var 1.0..2.0: u :: output_var;\nvar 3.0..4.0: u2 :: output_var;\n"
            + "array [1..2] of var float: fs = [u,u2];\n";
    for (String objective : new String[] {"minimize fs[3]", "maximize fs[0]"}) {
      String[] out = run(floats + "solve " + objective + ";\n", "--presolve", "on");
      String all = out[0] + out[1];
      String index = objective.substring(objective.indexOf("fs"));
      assertTrue(all.contains("%% Error: Index out of bound for " + index + "\n"), all);
      assertFalse(all.contains("Exception"), all);
    }
  }

  /**
   * float_pow of a negative base and a variable exponent kept only the exponents within JaCoP's
   * integer range: (-1)^536870910 = 1 was cut and the model reported unsatisfiable. The parity of
   * an exponent beyond the range is exact up to 2^53, and every double from 2^53 up is even.
   */
  @Test
  void floatPowOfANegativeBaseKeepsExponentsBeyondTheIntegerRange() throws IOException {
    String template =
        "var -1.0..-1.0: x :: output_var;\nvar %s..%s: y :: output_var;\n"
            + "var -10.0..10.0: z :: output_var;\nconstraint float_pow(x,y,z);\n%s"
            + "solve satisfy;\n";
    // {low, high, extra constraint, expected output}
    String[][] cases = {
      {"536870900.0", "600000010.0", "constraint float_le(536870910.0, y);\n", "z = "},
      {"600000000.0", "600000010.0", "constraint float_lt(z, 0.0);\n", "z = -1.0;"},
      {"600000000.0", "600000010.0", "constraint float_lt(0.0, z);\n", "z = 1.0;"},
      {"-600000010.0", "-600000000.0", "constraint float_lt(z, 0.0);\n", "z = -1.0;"},
      {"9007199254740982.0", "9007199254741002.0", "constraint float_lt(z, 0.0);\n", "z = -1.0;"},
      {"9007199254740993.0", "1.0e30", "constraint float_lt(0.0, z);\n", "z = 1.0;"},
      {"9007199254740993.0", "1.0e30", "constraint float_lt(z, 0.0);\n", "UNSATISFIABLE"},
      {"-1.0e30", "-9007199254740993.0", "constraint float_lt(z, 0.0);\n", "UNSATISFIABLE"},
      {"1099511627776.25", "1099511627776.75", "", "UNSATISFIABLE"}
    };
    for (String[] c : cases) {
      String model = String.format(template, c[0], c[1], c[2]);
      String out = run(model)[0];
      assertTrue(out.contains(c[3]), model + out);
      assertFalse(c[3].equals("UNSATISFIABLE") == out.contains("----------"), model + out);
    }
    // every exponent of 600000000..600000005, with the sign of its parity
    String out = run(String.format(template, "600000000.0", "600000005.0", ""), "-a")[0];
    for (int k = 0; k <= 5; k++) {
      assertTrue(
          out.contains(
              "y = " + (600000000.0 + k) + ";\nz = " + (k % 2 == 0 ? "1.0" : "-1.0") + ";"),
          out);
    }
    assertTrue(out.endsWith("==========\n"), out);
    // the parity of exponents next to -2^53, |k| = 2^28 a + b keeping every term below 2^53
    double low = -0x1p53 + 2;
    String band = String.format(template, low, low + 7, "constraint float_lt(z, 0.0);\n");
    out = run(band.replace("satisfy", "maximize y"))[0];
    assertTrue(out.endsWith("y = " + (low + 7) + ";\nz = -1.0;\n----------\n==========\n"), out);
    out =
        run(band.replace("float_lt(z, 0.0)", "float_lt(0.0, z)").replace("satisfy", "minimize y"))[
            0];
    assertTrue(out.endsWith("y = " + low + ";\nz = 1.0;\n----------\n==========\n"), out);
    out = run(String.format(template, low, low + 6, ""), "-a")[0];
    assertEquals(7, out.split("----------", -1).length - 1, out);
    for (int k = 0; k <= 6; k++) {
      assertTrue(
          out.contains("y = " + (low + k) + ";\nz = " + (k % 2 == 0 ? "1.0" : "-1.0") + ";"), out);
    }
    assertTrue(out.endsWith("==========\n"), out);
    // 2^53 - 2 .. 2^53 counts as one value and prints as the odd 2^53 - 1: no claim of completeness
    String[] edge = run(String.format(template, 0x1p53 - 9, 0x1p53, ""), "-a");
    assertTrue(edge[0].contains("y = " + (0x1p53 - 9) + ";\nz = -1.0;"), edge[0]);
    assertFalse(edge[0].contains("=========="), edge[0]);
    assertTrue(edge[1].contains("cannot tell those exponents apart"), edge[1]);
    assertEquals(1, edge[1].split("cannot tell", -1).length - 1, edge[1]);
    // |z| = |x|^y: exp(y ln |x|) of a ranged base is far from the power for a huge y, so the sign
    // alone left z = 0.5 for |x| >= 1 and a search with z near 0 that did not end
    String ranged =
        "var %s: x :: output_var;\nvar %s: y :: output_var;\nvar -0.5..0.5: z :: output_var;\n"
            + "constraint float_pow(x,y,z);\n%ssolve satisfy;\n";
    out = run(String.format(ranged, "-2.0..-1.0", "5.0..9007199254740978.0", ""))[0];
    assertTrue(out.endsWith("=====UNSATISFIABLE=====\n"), out);
    out =
        run(
            String.format(
                ranged,
                "-1.0..0.0",
                "-4503599627370494.0..4503599627370494.0",
                "constraint float_le(y,1935923875027709.0);\n"),
            "-t",
            "20000")[0];
    assertTrue(out.endsWith("----------\n"), out);
    // the edge is noted only once the search reaches it, not for a wide declared exponent
    String[] wide =
        run(
            "var -2.0..2.0: x :: output_var;\nvar -1e30..1e30: y :: output_var;\n"
                + "var -10.0..10.0: z :: output_var;\nconstraint float_pow(x,y,z);\n"
                + "constraint float_le(y,5.0);\nconstraint float_le(1.0,y);\n"
                + "constraint float_lt(z,-17.5);\nsolve satisfy;\n");
    assertTrue(wide[0].endsWith("=====UNSATISFIABLE=====\n"), wide[0]);
    assertFalse(wide[1].contains("cannot tell"), wide[1]);
    // 2^53 - 1 .. 2^53 counts as a value too, so a positive power there needs y >= 2^53: y = w +
    // 9007199254740000 with w in 991..991.5 holds only y = 2^53 - 1, whose power is -1
    String linked =
        "var -1.0..-1.0: x :: output_var;\nvar %s..%s: y :: output_var;\nvar %s..%s: w :: output_var;\n"
            + "var -10.0..10.0: z :: output_var;\nconstraint float_pow(x,y,z);\n"
            + "constraint float_plus(y,%s,w);\n%s";
    out =
        run(
            String.format(
                linked,
                "9007199254740000.0",
                "9007199254741002.0",
                "991.0",
                "991.5",
                "-9007199254740000.0",
                "solve maximize z;\n"))[0];
    assertTrue(out.endsWith("z = -1.0;\n----------\n==========\n"), out);
    out =
        run(
            String.format(
                linked,
                "-9007199254741002.0",
                "-9007199254740000.0",
                "-991.5",
                "-991.0",
                "9007199254740000.0",
                "solve maximize z;\n"))[0];
    assertTrue(out.endsWith("z = -1.0;\n----------\n==========\n"), out);
    out =
        run(
            String.format(
                linked,
                "9007199254740000.0",
                "9007199254741002.0",
                "991.0",
                "991.5",
                "-9007199254740000.0",
                "constraint float_lt(0.0,z);\nsolve satisfy;\n"))[0];
    assertTrue(out.endsWith("=====UNSATISFIABLE=====\n"), out);
    out =
        run(
            String.format(
                linked,
                "9007199254740000.0",
                "9007199254741002.0",
                "991.0",
                "1000.0",
                "-9007199254740000.0",
                "constraint float_lt(0.0,z);\nsolve minimize w;\n"))[0];
    assertTrue(out.contains("w = 992.0;"), out);
    assertTrue(out.endsWith("==========\n"), out);
  }

  /**
   * The bounds of ln x were one ulp of x too wide, about 1.1e-16 absolute in ln x: behind the
   * factor 1e16, or the exponent of x^y = exp(y ln x), JaCoP claimed 1e16 ln x = -0.55 for x >= 1
   * as the optimum and x^y = 0.7 for x >= 1, y >= 5 as a solution.
   */
  @Test
  void logarithmBehindALargeFactorStaysInItsRange() throws IOException {
    String ln =
        "var 1.0..2.0: x :: output_var;\nvar -1e100..1e100: t :: output_var;\n"
            + "var -1e100..1e100: u :: output_var;\nconstraint float_ln(x,t);\n"
            + "constraint float_times(t,1e16,u);\n";
    String out = run(ln + "constraint float_le(u,-0.5);\nsolve satisfy;\n")[0];
    assertTrue(out.endsWith("=====UNSATISFIABLE=====\n"), out);
    out = run(ln + "solve minimize u;\n")[0];
    assertTrue(out.endsWith("==========\n"), out);
    String u = out.substring(out.lastIndexOf("u = ") + 4, out.lastIndexOf(";\n----------"));
    assertTrue(Math.abs(Double.parseDouble(u)) < 1e-6, out);
    out =
        run(
            "var 1.0..2.0: x :: output_var;\nvar 5.0..9007199254740978.0: y :: output_var;\n"
                + "var 0.0..0.7: z :: output_var;\nconstraint float_pow(x,y,z);\nsolve satisfy;\n")[
            0];
    assertTrue(out.endsWith("=====UNSATISFIABLE=====\n"), out);
  }

  /**
   * exp(p) for p below -745 underflows to the box [0, 4.9e-324], whose inverse is every p below
   * -744.4: r = ln(exp(p)) minimised for p in -1000..-800 printed r = -1e100 (the exact optimum is
   * -1000) and claimed it optimal. A best solution with an exponent where exp underflows and a
   * result read back makes no claim; one without (p in -700..-600) keeps it, and so does an optimum
   * reached after such a solution (maximise -x ln x, whose first leaves have ln x below -708) or
   * one whose underflowed result is only the objective (minimise exp(p)).
   */
  @Test
  void expUnderflowInASolutionClaimsNoOptimum() throws IOException {
    String lnOfExp =
        "var %s: p :: output_var;\nvar 0.0..1.0: q :: output_var;\n"
            + "var -1e100..1e100: r :: output_var;\nconstraint float_exp(p,q);\n"
            + "constraint float_ln(q,r);\nsolve %s r;\n";
    for (String objective : new String[] {"minimize", "maximize"}) {
      String[] out = run(String.format(lnOfExp, "-1000.0..-800.0", objective));
      assertTrue(out[0].endsWith("----------\n"), out[0]);
      assertTrue(out[1].contains("exp underflows"), out[1]);
      out = run(String.format(lnOfExp, "-700.0..-600.0", objective));
      assertTrue(out[0].endsWith("----------\n==========\n"), out[0]);
      assertFalse(out[1].contains("exp underflows"), out[1]);
    }
    // exp(-800) / exp(-801) is e, but both are the box [0, 4.9e-324]: r = 0.99999 was claimed
    String ratio =
        run(
            "var -800.0..-800.0: p1 :: output_var;\nvar -801.0..-801.0: p2 :: output_var;\n"
                + "var 0.0..1.0: q1 :: output_var;\nvar 0.0..1.0: q2 :: output_var;\n"
                + "var 0.0..1000.0: r :: output_var;\nconstraint float_exp(p1,q1);\n"
                + "constraint float_exp(p2,q2);\nconstraint float_div(q1,q2,r);\n"
                + "solve maximize r;\n")[0];
    assertTrue(ratio.endsWith("----------\n"), ratio);
    // 0.5^y for y in 1000..5000 is 2^-1000 at the optimum, no underflow: the claim stays
    String pow =
        run(
            "var 0.5..0.5: x :: output_var;\nvar 1000.0..5000.0: y :: output_var;\n"
                + "var 0.0..1.0: z :: output_var;\nvar -1e100..1e100: r :: output_var;\n"
                + "constraint float_pow(x,y,z);\nconstraint float_log2(z,r);\n"
                + "solve maximize r;\n")[0];
    assertTrue(pow.endsWith("----------\n==========\n"), pow);
    // superseded solutions in the underflow region do not withhold the claim of the optimum: the
    // lower half of p is searched first, and its first leaf p = -1000 underflows
    String[] superseded =
        run(
            "var -1000.0..0.0: p :: output_var;\nvar 0.0..1.0: q :: output_var;\n"
                + "var -1e100..1e100: r :: output_var;\nconstraint float_exp(p,q);\n"
                + "constraint float_ln(q,r);\nsolve :: float_search([p],1.0E-11,input_order,"
                + "indomain_split,complete) maximize r;\n");
    assertTrue(superseded[1].contains("exp underflows"), superseded[1]);
    assertTrue(superseded[0].endsWith("----------\n==========\n"), superseded[0]);
    String plusLn =
        run(
            "var 1.0e-320..2.0: x :: output_var;\nvar -1e100..1e100: l :: output_var;\n"
                + "var -1e100..1e100: c :: output_var;\nconstraint float_ln(x,l);\n"
                + "constraint float_plus(x,l,c);\nsolve maximize c;\n")[0];
    assertTrue(plusLn.endsWith("----------\n==========\n"), plusLn);
    // an underflowed result that is only the objective is exact within the float precision
    String[] minExp =
        run(
            "var -1000.0..0.0: p :: output_var;\nvar 0.0..1.0: q :: output_var;\n"
                + "constraint float_exp(p,q);\nsolve minimize q;\n");
    assertTrue(minExp[0].endsWith("----------\n==========\n"), minExp[0]);
    assertFalse(minExp[1].contains("exp underflows"), minExp[1]);
    // q y = 1e-200 divides by q even written as a product: y is a variable, not a constant
    // factor, though every variable is a singleton in a solution (y = 2e123 was claimed for the
    // minimum 2.7e147)
    String times =
        run(
            "var -1000.0..-800.0: p :: output_var;\nvar 0.0..1.0: q :: output_var;\n"
                + "var 0.0..1e150: y :: output_var;\nconstraint float_exp(p,q);\n"
                + "constraint float_times(q,y,1e-200);\nsolve minimize y;\n")[0];
    assertTrue(times.endsWith("----------\n"), times);
    // the result followed through 3,000 sums with a constant: no stack overflow, and the claim
    // stays
    StringBuilder chain =
        new StringBuilder(
            "var -1000.0..-800.0: p :: output_var;\nvar 0.0..1.0: q;\n"
                + "constraint float_exp(p,q);\nconstraint float_plus(q,1.0,s0);\n");
    for (int i = 0; i < 3000; i++) {
      chain.insert(0, "var -1e9..1e9: s" + i + ";\n");
      if (i > 0) {
        chain.append("constraint float_plus(s" + (i - 1) + ",1.0,s" + i + ");\n");
      }
    }
    chain.append("solve minimize s2999;\n");
    String[] chained = run(chain.toString());
    assertFalse(chained[1].contains("verflow"), chained[1]);
    assertTrue(chained[0].endsWith("----------\n==========\n"), chained[0]);
    // q + 1.0000001 q is a cycle that scales q up: it counts at once, the scan does not go round
    // it until the factor reaches 1e200
    String[] cycle =
        run(
            "var -1000.0..-800.0: p :: output_var;\nvar 0.0..1.0: q :: output_var;\n"
                + "var 0.0..1.0: w :: output_var;\nvar 0.0..2.0: r :: output_var;\n"
                + "constraint float_exp(p,q);\nconstraint float_times(q,1.0000001,w);\n"
                + "constraint float_plus(q,w,r);\nsolve minimize r;\n");
    assertTrue(cycle[0].endsWith("----------\n"), cycle[0]);
    assertTrue(cycle[1].contains("exp underflows"), cycle[1]);
    // a declared bound of a scaled result bounds q away from 0: 1e60 q >= 1e-280 needs q >= 1e-340,
    // p >= -782.9 (p = -1000 was claimed)
    String declared =
        run(
            "var -1000.0..-700.0: p :: output_var;\nvar 0.0..1.0: q :: output_var;\n"
                + "var 1e-280..1e100: u :: output_var;\nconstraint float_exp(p,q);\n"
                + "constraint float_times(q,1e60,u);\nsolve minimize p;\n")[0];
    assertTrue(declared.endsWith("----------\n"), declared);
  }

  /**
   * float_div moves a divisor bound 0 to 4.9e-324, which cuts the reals in (0, 4.9e-324) that an
   * underflowed exp or product stands for: exp(p1) / exp(p2) with p1 = -800, p2 = -799 and x1 * x1
   * / (x2 * x2) with x1 = 1e-200, x2 = 2e-200 claimed UNSATISFIABLE. Such a cut now makes no claim,
   * whatever the order of the constraints; a divisor that is no underflowed result, x in y = x * x,
   * z = y / x, still proves.
   */
  @Test
  void floatDivisionByAnUnderflowedDivisorClaimsNoUnsatisfiability() throws IOException {
    String[] models = {
      """
      var -801.0..-799.0: p1 :: output_var;
      var -799.5..-798.5: p2 :: output_var;
      var 0.0..1.0: q1 :: output_var;
      var 0.0..1.0: q2 :: output_var;
      var 0.0..1000.0: r :: output_var;
      constraint float_exp(p1,q1);
      constraint float_exp(p2,q2);
      constraint float_div(q1,q2,r);
      solve satisfy;
      """,
      """
      var 1.0e-200..1.0e-200: x1 :: output_var;
      var 2.0e-200..2.0e-200: x2 :: output_var;
      var 0.0..1.0: z1 :: output_var;
      var 0.0..1.0: z2 :: output_var;
      var 0.0..1000.0: r :: output_var;
      constraint float_times(x1,x1,z1);
      constraint float_times(x2,x2,z2);
      constraint float_div(z1,z2,r);
      solve satisfy;
      """,
      // the division posted before the exps
      """
      var -801.0..-799.0: p1 :: output_var;
      var -799.5..-798.5: p2 :: output_var;
      var 0.0..1.0: q1 :: output_var;
      var 0.0..1.0: q2 :: output_var;
      var 0.0..1000.0: r :: output_var;
      constraint float_div(q1,q2,r);
      constraint float_exp(p1,q1);
      constraint float_exp(p2,q2);
      solve satisfy;
      """,
      // the products posted after the division
      """
      var 1.0e-200..1.0e-200: x1 :: output_var;
      var 2.0e-200..2.0e-200: x2 :: output_var;
      var 0.0..1.0: z1 :: output_var;
      var 0.0..1.0: z2 :: output_var;
      var 0.0..1000.0: r :: output_var;
      constraint float_div(z1,z2,r);
      constraint float_times(x1,x1,z1);
      constraint float_times(x2,x2,z2);
      solve satisfy;
      """
    };
    for (String model : models) {
      String out = run(model)[0];
      assertFalse(out.contains("UNSATISFIABLE"), out);
    }
    String ordinary =
        """
        var 0.0..1.0: x :: output_var;
        var 0.0..1.0: y :: output_var;
        var 5.0..1000.0: z :: output_var;
        constraint float_times(x,x,y);
        constraint float_div(y,x,z);
        solve satisfy;
        """;
    assertTrue(run(ordinary)[0].contains("=====UNSATISFIABLE=====\n"));
  }

  /**
   * Under LCG the annotation's runs take an assignment as a solution only once every unfixed
   * variable is free of open constraints, Boolean variables included, which the store's variable
   * array does not hold. A hidden Boolean b1 with b1 <-> (2 * b1 <= v2) left open printed v2 = 0 as
   * the optimum, a sum of hidden Booleans printed y = 13, which no subset of {3, 5, 7, 9, 11}
   * gives, and 2 * b2 = 1 printed a solution.
   */
  @Test
  void lcgCompletionDoesNotLeaveHiddenBooleansOpen() throws IOException {
    String reified =
        """
        array [1..2] of int: w = [2,-1];
        var 0..5: v1;
        var 0..3: v2:: output_var;
        var 0..3: v3:: output_var;
        var bool: b1;
        var 0..1: i1 :: var_is_introduced :: is_defined_var;
        constraint int_lin_le_reif(w,[i1,v2],0,b1);
        constraint bool2int(b1,i1) :: defines_var(i1);
        solve :: int_search([v1],first_fail,indomain_max,complete) minimize v1;
        """;
    String out = run(reified, "--lcg", "on")[0];
    assertTrue(out.contains("v2 = 2;"), out);
    assertFalse(out.contains("v2 = 0;") || out.contains("v2 = 1;"), out);
    String sum =
        """
        var {13,16}: y :: output_var;
        array [1..5] of var bool: b;
        array [1..5] of var 0..1: i;
        constraint int_lin_eq([3,5,7,9,11,-1],[i[1],i[2],i[3],i[4],i[5],y],0);
        constraint bool2int(b[1],i[1]);
        constraint bool2int(b[2],i[2]);
        constraint bool2int(b[3],i[3]);
        constraint bool2int(b[4],i[4]);
        constraint bool2int(b[5],i[5]);
        solve :: int_search([y],input_order,indomain_min,complete) satisfy;
        """;
    out = run(sum, "--lcg", "on")[0];
    assertTrue(out.contains("y = 16;"), out);
    String twice =
        """
        var 0..1: x1 :: output_var;
        var bool: b2;
        constraint bool_lin_eq([1,1],[b2,b2],1);
        solve :: int_search([x1],input_order,indomain_min,complete) satisfy;
        """;
    out = run(twice, "--lcg", "on")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  /**
   * The objective statistic of LCG is the cost of the last solution printed, also when search
   * without learning printed it: the annotation's search before LCG (fixedSearchFirst) found the
   * optimum o = 5 at once, and the LP probe, an LCG solver that printed nothing better, proved it.
   * The statistic printed objective=0, which lcgLastCost held as no solution was printed while an
   * LCG solver existed. Here o = 6 holds 9 values pairwise different (their differences d are
   * nonzero) in 1..8, which the search without learning does not refute in its slice.
   */
  @Test
  void theLcgObjectiveStatisticIsTheCostOfSolutionsPrintedWithoutLearning() throws IOException {
    int n = 9;
    StringBuilder declarations = new StringBuilder();
    StringBuilder constraints = new StringBuilder();
    declarations.append(
        "array [1..%d] of var 1..%d: x :: output_array([1..%d]);\n".formatted(n, n, n));
    declarations.append("var 5..6: o :: output_var;\n");
    StringJoiner differences = new StringJoiner(",");
    for (int v = -n; v <= n; v++) {
      if (v != 0) {
        differences.add(String.valueOf(v));
      }
    }
    for (int i = 1; i <= n; i++) {
      constraints.append("constraint int_lin_le([1,1],[x[%d],o],%d);\n".formatted(i, n + 5));
      for (int j = i + 1; j <= n; j++) {
        declarations.append("var {%s}: d%d_%d;\n".formatted(differences, i, j));
        constraints.append(
            "constraint int_lin_eq([1,-1,-1],[x[%d],x[%d],d%d_%d],0);\n".formatted(i, j, i, j));
      }
    }
    String model = declarations + constraints.toString() + "solve maximize o;\n";
    String probe = System.getProperty("org.jacop.fz.lpProbe");
    String probeSize = System.getProperty("org.jacop.fz.lpProbeSize");
    System.setProperty("org.jacop.fz.lpProbe", "20000");
    System.setProperty("org.jacop.fz.lpProbeSize", "0");
    try {
      // the annotation's first slice, at most 20 ms, finds o = 5 and must not decide the model
      // (250 ms); in 5 ms it often found no solution in a cold JVM
      String out =
          run(
              model,
              "--lcg",
              "on",
              "-f",
              "-s",
              "-t",
              "20000",
              "--free-config",
              "fixed-first-max=20")[0];
      assertTrue(out.contains("o = 5;"), out);
      assertTrue(out.contains("=========="), out);
      assertTrue(out.contains("%%%mzn-stat: objective=5\n"), out);
    } finally {
      restoreProperty("org.jacop.fz.lpProbe", probe);
      restoreProperty("org.jacop.fz.lpProbeSize", probeSize);
    }
  }

  /**
   * A variable that IntensionTableDetector dropped with the constraints that defined it keeps no
   * channel: m = x mod 2 and its reifications b0 <-> m = 0, b1 <-> m = 1 became one table over x,
   * b0 and b1, yet the reifications collected for the channel of m posted ChannelReif on m, which
   * the list of unused variables (LCG's setUnusedVariables) says is in no constraint. The same with
   * the implications b0 -> m = 0, b1 -> m = 1 and ChannelImply.
   */
  @Test
  void aVariableDroppedByTheIntensionTableKeepsNoChannel() throws Exception {
    for (String kind : new String[] {"reif", "imp"}) {
      String model =
          """
          var 0..8: x :: output_var;
          var 0..1: m :: var_is_introduced;
          var bool: b0 :: output_var;
          var bool: b1 :: output_var;
          constraint int_mod(x,2,m);
          constraint int_eq_%s(m,0,b0);
          constraint int_eq_%s(m,1,b1);
          solve satisfy;
          """
              .formatted(kind, kind);
      Path fzn = tmp.resolve("channel.fzn");
      Files.writeString(fzn, model, StandardCharsets.UTF_8);
      PrintStream out = System.out;
      FlatzincLoader loader;
      try (PrintStream quiet = new PrintStream(OutputStream.nullOutputStream())) {
        System.setOut(quiet);
        loader = new FlatzincLoader(new String[] {fzn.toString()});
        loader.load();
      } finally {
        System.setOut(out);
      }
      IntVar m = (IntVar) loader.getStore().findVariable("m");
      assertTrue(
          loader.getTables().unusedVariables.contains(m),
          kind + ": " + loader.getTables().unusedVariables);
      assertEquals(0, m.dom().sizeConstraints(), kind + ": " + m.dom().constraints());
      String solution = run(model, "--lcg", "on")[0];
      Matcher x = Pattern.compile("x = (\\d+);").matcher(solution);
      assertTrue(x.find(), solution);
      boolean even = Integer.parseInt(x.group(1)) % 2 == 0;
      // b0 holds only for an even x and b1 only for an odd one, both when reified
      assertFalse(solution.contains("b0 = true;") && !even, solution);
      assertFalse(solution.contains("b1 = true;") && even, solution);
      if ("reif".equals(kind)) {
        assertTrue(solution.contains("b0 = " + even + ";"), solution);
        assertTrue(solution.contains("b1 = " + !even + ";"), solution);
      }
    }
  }

  /**
   * Under a float objective the leaf completion checks each box by a find-one search of its own,
   * whose nodes no budget counted: under a cost bound infeasible by less than the precision it
   * enumerated precision-size boxes, and the bisection and the verification of the optimum, whose
   * node budgets stop the run, never got control back (m2759: no answer without -t, a time-out with
   * it, where the old default proves 281.25 in a second). The check now counts its nodes into the
   * chain and has a budget of its own. The run has no -t, whose dive cut would make the answer
   * depend on the clock; the test's own time-out stops a regression.
   */
  @Test
  void floatCompletionCheckCountsIntoTheChainBudget() throws IOException {
    String model =
        """
        array [1..2] of float: X_INTRODUCED_5_ = [1.0,1.0];
        array [1..3] of float: X_INTRODUCED_7_ = [1.0,1.0,-1.0];
        array [1..3] of float: X_INTRODUCED_9_ = [1.0,-1.0,-1.0];
        var -2.75..0.75: x1:: output_var;
        var -2.5..2.5: x2:: output_var;
        var bool: b1:: output_var;
        var bool: b2:: output_var;
        var -13750.0..13750.0: X_INTRODUCED_0_:: is_defined_var;
        var -6.875..6.875: X_INTRODUCED_1_ ::var_is_introduced :: is_defined_var;
        var -10000.0..10000.0: X_INTRODUCED_3_ ::var_is_introduced ;
        var -1.0..1.0: X_INTRODUCED_4_ ::var_is_introduced :: is_defined_var;
        var -1.0..100000000.0: X_INTRODUCED_10_ ::var_is_introduced :: is_defined_var;
        array [1..1] of var float: X_INTRODUCED_12_ ::var_is_introduced  = [x1];
        constraint float_cos(x1,X_INTRODUCED_4_):: defines_var(X_INTRODUCED_4_);
        constraint float_lin_le(X_INTRODUCED_7_,[X_INTRODUCED_4_,x2,X_INTRODUCED_3_],-0.0);
        constraint float_lin_le(X_INTRODUCED_9_,[X_INTRODUCED_3_,x2,X_INTRODUCED_4_],1.0);
        constraint float_lin_eq(X_INTRODUCED_5_,[x1,x2],0.75);
        constraint float_lin_eq([2000.0,-1.0],[X_INTRODUCED_1_,X_INTRODUCED_0_],-0.0)\
        :: defines_var(X_INTRODUCED_0_);
        constraint float_times(x2,x1,X_INTRODUCED_1_):: defines_var(X_INTRODUCED_1_);
        constraint float_times(X_INTRODUCED_3_,X_INTRODUCED_3_,X_INTRODUCED_10_)\
        :: defines_var(X_INTRODUCED_10_);
        solve :: float_search(X_INTRODUCED_12_,1e-07,input_order,indomain_split,complete)\
         maximize X_INTRODUCED_0_;
        """;
    String out = assertTimeoutPreemptively(Duration.ofSeconds(60), () -> run(model)[0]);
    assertTrue(out.contains("==========") && !out.contains("TIME-OUT"), out);
    assertEquals(0.375, lastValue(out, "x1"), 1e-3, out);
  }

  /**
   * The leaf completion split the floats without a definition before the computed ones, so every
   * box of a free float was paired with the same refutation of the computed ones: X12 = sqrt(X10),
   * X13 = X12 * X12 and X13 != X10 timed out where splitting the computed floats first refutes each
   * x1 at once (unsatisfiable over the reals; the old default printed x1 = 3 as optimal), and
   * maximising f1 * f1 found no solution in 60 s.
   */
  @Test
  void floatCompletionSplitsComputedFloatsFirst() throws IOException {
    String sqrt =
        """
        var {0,1,2,3}: x1 :: output_var;
        var {0,2,3}: x2 :: output_var;
        var -10.0..10.0: X_INTRODUCED_54_ :: var_is_introduced;
        var float: X_INTRODUCED_10_ :: var_is_introduced :: is_defined_var;
        var -1000.0..1000.0: X_INTRODUCED_11_ :: var_is_introduced :: is_defined_var;
        var float: X_INTRODUCED_12_ :: var_is_introduced :: is_defined_var;
        var float: X_INTRODUCED_13_ :: var_is_introduced :: is_defined_var;
        constraint float_sqrt(X_INTRODUCED_10_,X_INTRODUCED_12_) :: defines_var(X_INTRODUCED_12_);
        constraint float_lt(X_INTRODUCED_54_,-2.0);
        constraint float_le(X_INTRODUCED_54_,X_INTRODUCED_12_);
        constraint int2float(x1,X_INTRODUCED_10_) :: defines_var(X_INTRODUCED_10_);
        constraint float_div(X_INTRODUCED_10_,0.5,X_INTRODUCED_11_) :: defines_var(X_INTRODUCED_11_);
        constraint float_times(X_INTRODUCED_12_,X_INTRODUCED_12_,X_INTRODUCED_13_)\
         :: defines_var(X_INTRODUCED_13_);
        constraint float_lin_le([-1.0,-1.0,-2.0],[X_INTRODUCED_11_,X_INTRODUCED_10_,X_INTRODUCED_10_],8.0);
        constraint float_ne(X_INTRODUCED_13_,X_INTRODUCED_10_);
        solve :: seq_search([int_search([x2,x1],first_fail,indomain_split,complete),\
        int_search([x1],input_order,indomain_split,complete)]) maximize x1;
        """;
    String out = run(sqrt, "-t", "10000")[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    String square =
        """
        var 1.0..4.5: f1 :: output_var;
        var 1..3: i1 :: output_var;
        var 2..5: i2 :: output_var;
        var 0.5..1001.5: X_INTRODUCED_52_ :: var_is_introduced;
        var 0.5..2.5: X_INTRODUCED_53_ :: var_is_introduced;
        var -1000.0..1000.0: X_INTRODUCED_10_ :: var_is_introduced :: is_defined_var;
        var -1000.0..1000.0: X_INTRODUCED_11_ :: var_is_introduced :: is_defined_var;
        constraint float_le(X_INTRODUCED_53_,X_INTRODUCED_10_);
        constraint float_ne(f1,X_INTRODUCED_11_);
        constraint float_le(f1,X_INTRODUCED_10_);
        constraint array_var_float_element(i1,[f1,f1],X_INTRODUCED_10_) :: defines_var(X_INTRODUCED_10_);
        constraint float_le(X_INTRODUCED_53_,X_INTRODUCED_11_);
        constraint float_le(X_INTRODUCED_52_,X_INTRODUCED_10_);
        constraint float_le(X_INTRODUCED_52_,f1);
        constraint float_times(f1,f1,X_INTRODUCED_11_) :: defines_var(X_INTRODUCED_11_);
        solve :: seq_search([int_search([i2,i1],first_fail,indomain_min,complete),\
        int_search([i2],first_fail,indomain_min,complete)]) maximize X_INTRODUCED_11_;
        """;
    out = run(square, "-t", "10000")[0];
    assertTrue(out.contains("==========") && !out.contains("TIME-OUT"), out);
    assertEquals(4.5, lastValue(out, "f1"), 1e-6, out);
  }

  /**
   * A box the leaf completion does not decide within its node budget is not reported, and the run
   * claims neither unsatisfiability nor optimality from the boxes it gave up: without X54 <= X12,
   * the computed floats of X13 = sqrt(X10)^2 != X10 are refuted at no x1 within the budget, and the
   * run ended at the time-out (or never without -t); it now answers UNKNOWN at once.
   */
  @Test
  void floatCompletionThatGivesUpClaimsNothing() throws IOException {
    String model =
        """
        var {0,1,2,3}: x1 :: output_var;
        var {0,2,3}: x2 :: output_var;
        var float: X_INTRODUCED_10_ :: var_is_introduced :: is_defined_var;
        var float: X_INTRODUCED_12_ :: var_is_introduced :: is_defined_var;
        var float: X_INTRODUCED_13_ :: var_is_introduced :: is_defined_var;
        constraint float_sqrt(X_INTRODUCED_10_,X_INTRODUCED_12_) :: defines_var(X_INTRODUCED_12_);
        constraint float_times(X_INTRODUCED_12_,X_INTRODUCED_12_,X_INTRODUCED_13_)\
         :: defines_var(X_INTRODUCED_13_);
        constraint float_ne(X_INTRODUCED_13_,X_INTRODUCED_10_);
        solve :: seq_search([int_search([x2,x1],first_fail,indomain_split,complete),\
        int_search([x1],input_order,indomain_split,complete)]) maximize x1;
        """;
    String out = run(model, "-t", "20000")[0];
    assertTrue(out.contains("=====UNKNOWN====="), out);
    assertFalse(
        out.contains("TIME-OUT")
            || out.contains("=====UNSATISFIABLE=====")
            || out.contains("=========="),
        out);
  }

  /**
   * float_ne(f3, f3 * f3) removes one value from a domain of f3 already within the precision, which
   * leaves two intervals: the search takes f3 as fixed, but its domain is no singleton and the
   * solution printed f3::{1.0000000000068208, 1.000000000009095}; and a[1] the same braces in an
   * output array, neither of them a FlatZinc value. The value is printed as for any float within
   * the precision, the middle of its hull, or the hull itself under -i.
   */
  @Test
  void aFloatWithinThePrecisionWithAHoleIsPrintedAsAValue() throws IOException {
    String declarations =
        """
        var 0.5..11.5: g1;
        var float: X_INTRODUCED_10_ :: var_is_introduced :: is_defined_var;
        var -1000.0..1000.0: X_INTRODUCED_11_ :: var_is_introduced :: is_defined_var;
        constraint float_ne(f3,X_INTRODUCED_11_);
        constraint float_le(g1,X_INTRODUCED_11_);
        constraint float_times(f3,f3,X_INTRODUCED_10_) :: defines_var(X_INTRODUCED_10_);
        constraint float_times(f3,f3,X_INTRODUCED_11_) :: defines_var(X_INTRODUCED_11_);
        solve satisfy;
        """;
    String single = "var 1.0..6.0: f3 :: output_var;\n" + declarations;
    String out = run(single, "-t", "10000")[0];
    assertTrue(Pattern.compile("(?m)^f3 = 1\\.0000000000\\d*;$").matcher(out).find(), out);
    assertFalse(out.contains("::"), out);
    out = run(single, "-i", "-t", "10000")[0];
    assertTrue(
        Pattern.compile("(?m)^f3 = 1\\.0000000000\\d*\\.\\.1\\.0000000000\\d*;$")
            .matcher(out)
            .find(),
        out);
    String array =
        "var 1.0..6.0: f3;\narray [1..1] of var float: a :: output_array([1..1]) = [f3];\n"
            + declarations;
    out = run(array, "-t", "10000")[0];
    assertTrue(out.contains("a = array1d(1..1, [1.0000000000"), out);
    assertFalse(out.contains("{"), out);
  }

  /**
   * float_lt(x2, 0.0) narrowed the image x2 of atan to below 0 before its argument x1 was fixed;
   * once int2float fixed x1 to exactly 0, satisfied() took x2 = -4.9E-324 as atan(0) within the
   * precision and the constraint was dropped, although its propagation gives exactly 0: x1 = 0 with
   * x2 < 0 was printed as a solution. The same for sin, tan and asin at 0 and acos at 1.
   */
  @Test
  void anExactImageOfZeroOrOneIsNotTakenAsAFloatNextToIt() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(120),
        () -> {
          for (String function : List.of("float_atan", "float_asin", "float_sin", "float_tan")) {
            String model =
                """
                var -1..1: i :: output_var;
                var -1.0..1.0: x1 :: output_var;
                var -1.0e-13..1.0: x2 :: output_var;
                constraint %s(x1, x2);
                constraint float_lt(x2, 0.0);
                constraint int2float(i, x1);
                solve satisfy;
                """
                    .formatted(function);
            for (String[] options : List.of(new String[] {"-a"}, new String[] {"-a", "-f"})) {
              String out = run(model, options)[0];
              assertTrue(out.contains("=====UNSATISFIABLE====="), function + "\n" + out);
            }
          }
          String acos =
              """
              var 0..2: i :: output_var;
              var 0.5..2.0: x1 :: output_var;
              var -1.0e-13..1.0e-13: x2 :: output_var;
              constraint float_acos(x1, x2);
              constraint float_lt(0.0, x2);
              constraint int2float(i, x1);
              solve satisfy;
              """;
          for (String[] options : List.of(new String[] {"-a"}, new String[] {"-a", "-f"})) {
            String out = run(acos, options)[0];
            assertTrue(out.contains("=====UNSATISFIABLE====="), out);
          }
        });
  }

  /**
   * With x2 exactly -4.9E-324 and x1 fixed to exactly 1 by int2float, ExpPeqR.satisfied() took
   * exp(-4.9E-324) = 1.0 as a match, so ln(1) = -4.9E-324 was printed as a solution, although the
   * propagation of ln(1) gives exactly 0.
   */
  @Test
  void theLogarithmOfOneIsExactlyZero() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(120),
        () -> {
          for (String constraint : List.of("float_ln(x1, x2)", "float_exp(x2, x1)")) {
            String model =
                """
                var 0..2: i :: output_var;
                var float: x1 :: output_var;
                var -4.9e-324..1.0e-13: x2 :: output_var;
                constraint %s;
                constraint float_lt(x2, 0.0);
                constraint int2float(i, x1);
                solve satisfy;
                """
                    .formatted(constraint);
            for (String[] options : List.of(new String[] {"-a"}, new String[] {"-a", "-f"})) {
              String out = run(model, options)[0];
              assertTrue(out.contains("=====UNSATISFIABLE====="), constraint + "\n" + out);
            }
          }
        });
  }

  /**
   * The cost of a float solution is the middle of its singleton domain, min / 2 + max / 2, which
   * for the singleton -4.9E-324 rounds to -0.0, above the domain: the next solution was bounded by
   * the float below -0.0, -4.9E-324 again, and -a printed the same solution until the time-out
   * (also for maximize, whose cost is the negated objective). The middle is now kept within the
   * domain, and the bound of the bisection is below the best cost also with a precision of 0.0.
   */
  @Test
  void aSubnormalFloatCostIsBoundedBelowItself() {
    String[] models = {
      """
      var -4.9e-324..1.0: x :: output_var;
      var 0.0..1.0: y :: output_var;
      constraint float_lt(x, 0.0);
      solve :: float_search([y], 0.0, input_order, indomain_split, complete) minimize x;
      """,
      """
      var -1.0..4.9e-324: x :: output_var;
      var 0.0..1.0: y :: output_var;
      constraint float_lt(0.0, x);
      solve :: float_search([y], 0.0, input_order, indomain_split, complete) maximize x;
      """
    };
    assertTimeoutPreemptively(
        Duration.ofSeconds(120),
        () -> {
          for (String model : models) {
            for (String[] options :
                List.of(new String[] {"-a", "-n", "5"}, new String[] {"-a", "-f", "-n", "5"})) {
              String out = run(model, options)[0];
              assertEquals(1, out.split("----------", -1).length - 1, out);
              assertTrue(out.endsWith("==========\n"), out);
            }
          }
          // a cost bound equal to the best cost (precision 0.0, singleton 4.9E-324) found the same
          // solution again: the search ends once the cost is down to the smallest float
          String fine =
              """
              var -1.0e-300..-4.9e-324: x :: output_var;
              var 0.0..1.0: y :: output_var;
              solve :: float_search([y], 0.0, input_order, indomain_split, complete) maximize x;
              """;
          String out = run(fine, "-a")[0];
          assertTrue(out.endsWith("==========\n"), out);
        });
  }

  /**
   * A float cost fixed to zero through int2float and float_abs has the domain [0.0, -0.0]; the cost
   * of such a solution must not fail as an empty range.
   */
  @Test
  void aFloatCostFixedToZeroOfEitherSignIsACost() throws Exception {
    String model =
        """
        var 0..1: i :: output_var;
        var -3.0..3.0: x :: output_var;
        var -3.0..3.0: y :: output_var;
        constraint int2float(i, x);
        constraint float_abs(x, y);
        solve maximize x;
        """;
    for (String[] options :
        List.of(
            new String[0], new String[] {"-a"}, new String[] {"-f"}, new String[] {"-a", "-f"})) {
      String out = run(model, options)[0];
      assertFalse(out.contains("Error"), out);
      assertTrue(out.contains("x = 1.0;"), out);
      assertTrue(out.endsWith("==========\n"), out);
    }
  }

  /**
   * A constant that is not its decimal is widened to the doubles next to it, but the smallest
   * double 4.9e-324 (5.0e-324 in the model) is next to zero: the widening must neither reach zero
   * nor change the sign of the constant, so x = 0.0 satisfies none of these relations.
   */
  @Test
  void theSmallestFloatConstantIsNotWidenedToZero() throws Exception {
    String[][] unsat = {
      {"0.0..2.0", "float_le(x, -5.0e-324)"},
      {"0.0..2.0", "float_le(x, -4.9e-324)"},
      {"0.0..2.0", "float_le_reif(x, -5.0e-324, b)", "bool_eq(b, true)"},
      {"-2.0..0.0", "float_le(5.0e-324, x)"},
      {"-2.0..0.0", "float_le_reif(5.0e-324, x, b)", "bool_eq(b, true)"},
      {"0.0..2.0", "float_lin_le([1.0], [x], -5.0e-324)"},
      {"0.0..2.0", "float_lin_le_reif([1.0], [x], -5.0e-324, b)", "bool_eq(b, true)"},
      {"-1.0..1.0", "float_lin_eq([1.0], [x], 5.0e-324)", "float_le(x, 0.0)"},
      {"-1.0..1.0", "float_eq(x, 5.0e-324)", "float_le(x, 0.0)"},
      {"-1.0..1.0", "float_eq(x, -5.0e-324)", "float_le(0.0, x)"},
      // x = 9.9E-324 is not the decimal 4.9e-324, which lies between 0.0 and 4.9E-324
      {
        "0.0..1.0",
        "float_lin_eq([1.0], [x], 4.9e-324)",
        "float_le(9.9e-324, x)",
        "float_le(x, 9.8e-324)"
      },
      {"0.0..1.0", "float_lin_eq([1.0], [x], 5.0e-324)", "float_lin_eq([1.0], [x], 1.0e-323)"},
      {
        "-1.0..0.0",
        "float_lin_eq([1.0], [x], -4.9e-324)",
        "float_le(x, -9.9e-324)",
        "float_le(-9.8e-324, x)"
      },
      {
        "0.0..1.0",
        "float_lin_ne_reif([1.0], [x], 4.9e-324, b)",
        "bool_eq(b, false)",
        "float_le(9.9e-324, x)",
        "float_le(x, 9.8e-324)"
      },
      {
        "0.0..1.0",
        "float_ne_reif(x, 4.9e-324, b)",
        "bool_eq(b, false)",
        "float_le(9.9e-324, x)",
        "float_le(x, 9.8e-324)"
      },
      {
        "0.0..1.0",
        "float_lin_eq_reif([1.0], [x], 4.9e-324, b)",
        "bool_eq(b, true)",
        "float_le(9.9e-324, x)",
        "float_le(x, 9.8e-324)"
      },
      {
        "0.0..1.0",
        "float_eq_reif(x, 4.9e-324, b)",
        "bool_eq(b, true)",
        "float_le(9.9e-324, x)",
        "float_le(x, 9.8e-324)"
      },
      {
        "-1.0..0.0",
        "float_lin_ne_reif([1.0], [x], -4.9e-324, b)",
        "bool_eq(b, false)",
        "float_le(x, -9.9e-324)",
        "float_le(-9.8e-324, x)"
      },
      {
        "-1.0..0.0",
        "float_lin_eq_reif([1.0], [x], -4.9e-324, b)",
        "bool_eq(b, true)",
        "float_le(x, -9.9e-324)",
        "float_le(-9.8e-324, x)"
      },
      {"-1.0..1.0", "float_eq_reif(x, 5.0e-324, b)", "bool_eq(b, true)", "float_le(x, 0.0)"},
      {"-1.0..1.0", "float_times(x, 5.0e-324, 0.0)", "float_eq(x, 1.0)"},
      {"5.0e-324..5.0e-324", "float_le(x, 0.0)"},
      {"-1.0..1.0 = 5.0e-324", "float_le(x, 0.0)"},
    };
    for (String[] c : unsat) {
      StringBuilder model = new StringBuilder();
      String[] domain = c[0].split(" = ");
      model.append("var ").append(domain[0]).append(": x :: output_var");
      model.append(domain.length > 1 ? " = " + domain[1] : "").append(";\n");
      model.append("var bool: b :: output_var;\n");
      for (int i = 1; i < c.length; i++) {
        model.append("constraint ").append(c[i]).append(";\n");
      }
      model.append("solve satisfy;\n");
      String out = run(model.toString())[0];
      assertTrue(out.contains("=====UNSATISFIABLE====="), model + out);
    }
    String ne =
        """
        var 0.0..0.0: x :: output_var;
        var bool: b :: output_var;
        constraint float_ne_reif(x, 5.0e-324, b);
        solve satisfy;
        """;
    String out = run(ne)[0];
    assertTrue(out.contains("b = true;"), out);
  }

  /**
   * The doubles around a decimal next to zero still hold the decimal: the smallest double is above
   * 4.9e-324, so it satisfies float_lt(4.9e-324, x) and its reification, a product of decimals
   * equal to 4.9e-324 keeps its solution, and a reification of a row with 5.0e-324 is true at x =
   * 0.0 and x = -4.9e-324.
   */
  @Test
  void theSmallestFloatConstantKeepsItsDecimalInside() throws Exception {
    String[][] sat = {
      {
        "var 0.0..1.0: x :: output_var;",
        "float_lt(4.9e-324, x)",
        "float_lt_reif(4.9e-324, x, b)",
        "float_le(x, 4.9e-324)",
        "x = 4.9E-324;",
        "b = true;"
      },
      {
        "var -1.0..0.0: x :: output_var;",
        "float_lt(x, -4.9e-324)",
        "float_lt_reif(x, -4.9e-324, b)",
        "float_le(-4.9e-324, x)",
        "x = -4.9E-324;",
        "b = true;"
      },
      {
        "var 0.0..1.0: x :: output_var;",
        "float_lin_lt([-1.0], [x], -4.9e-324)",
        "float_lin_lt_reif([-1.0], [x], -4.9e-324, b)",
        "float_le(x, 4.9e-324)",
        "x = 4.9E-324;",
        "b = true;"
      },
      {
        "var 0.0..1.0: x :: output_var; var 0.0..1.0: y :: output_var;",
        "float_lin_lt([-1.0, -0.1], [x, y], -4.9e-324)",
        "float_le(x, 4.9e-324)",
        "float_le(y, 0.0)",
        "x = 4.9E-324;",
        "y = 0.0;"
      },
      {
        "var -1.0..1.0: x :: output_var; var 0.0..1.0: a; var 0.0..1.0: c;",
        "float_eq(a, 1.0e-162)",
        "float_eq(c, 4.9e-162)",
        "float_times(a, c, x)",
        "float_eq(x, 4.9e-324)",
        "----------",
        "b = false;"
      },
      {
        "var 0.0..1.0: x :: output_var; var 0.0..1.0: y :: output_var;",
        "float_lin_eq([1.0, 1.0], [x, y], 5.0e-324)",
        "float_le(0.0, x)",
        "float_le(0.0, y)",
        "----------",
        "b = false;"
      },
    };
    for (String[] c : sat) {
      StringBuilder model = new StringBuilder(c[0]).append("\nvar bool: b :: output_var;\n");
      for (int i = 1; i < c.length - 2; i++) {
        model.append("constraint ").append(c[i]).append(";\n");
      }
      model.append("solve satisfy;\n");
      String out = run(model.toString())[0];
      assertTrue(out.contains(c[c.length - 2]) && out.contains(c[c.length - 1]), model + out);
    }
    // the reification of x + y != 5.0e-324 dropped as satisfied on a box holding 0.0 and
    // 4.9E-324, and was not checked once the element made x = 0.0
    String element =
        """
        var 1..5: i :: output_var;
        var -2.0..2.0: x :: output_var;
        var -2.0..2.0: y;
        var bool: b0 :: output_var;
        var bool: b1 :: output_var;
        var bool: b2 :: output_var;
        constraint array_float_element(i, [-1.0, -4.9e-324, 0.0, 4.9e-324, 1.0], x);
        constraint float_eq(y, 0.0);
        constraint float_lin_le_reif([1.0, 1.0], [x, y], -0.5, b0);
        constraint float_lin_ne_reif([1.0, 1.0], [x, y], 5.0e-324, b2);
        constraint float_lin_ne_reif([1.0], [x], 1.0, b1);
        solve satisfy;
        """;
    String out = run(element, "-a")[0];
    assertTrue(out.contains("i = 3;\nx = 0.0;\nb0 = false;\nb1 = true;\nb2 = true;"), out);
    assertTrue(out.contains("i = 2;\nx = -0.0;\nb0 = false;\nb1 = true;\nb2 = true;"), out);
    assertTrue(out.contains("i = 4;\nx = 0.0;\nb0 = false;\nb1 = true;\nb2 = false;"), out);
    assertFalse(out.contains("i = 3;\nx = 0.0;\nb0 = false;\nb1 = true;\nb2 = false;"), out);
  }

  @Test
  void solBeforeTheFirstSolutionIgnoresTheBoundOfOtherThreads() throws Exception {
    // before the first solution sol(x) takes the smallest value x had when the search started; a
    // thread of a portfolio that took the bound of another thread's solution, which raised the
    // smallest value of x, took sol(x) = 1, a value x had in no solution
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar sx = new IntVar(store, "sx", 0, 5);
    OnRestart onRestart = new OnRestart();
    onRestart.addSol(x, sx);
    onRestart.impose(store);
    assertTrue(store.consistency());
    store.setLevel(store.level + 1);
    x.domain.inMin(store.level, x, 1);
    store.setLevel(store.level + 1);
    onRestart.restart(store, RestartHook.START);
    assertEquals(0, sx.value());
    // x = sol(x) maximizing 2 * x + y: every run fixes x to 0, and the best solution is obj = 5
    String model =
        """
        predicate jacop_on_restart_sol_int(var int: input, var int: out);
        var 0..5: x :: output_var;
        var 0..5: y :: output_var;
        var 0..15: obj :: output_var;
        var 0..5: sx;
        constraint jacop_on_restart_sol_int(x, sx);
        constraint int_eq(x,sx);
        constraint int_lin_eq([2,1,-1],[x,y,obj],0);
        solve :: int_search([x,y],input_order,indomain_min,complete) :: restart_luby(3) maximize obj;
        """;
    for (String[] options :
        new String[][] {
          {"-p", "2", "-t", "1000"}, {"-f", "-p", "4", "-t", "1000"}, {"-p", "4", "-t", "1000"}
        }) {
      String out = run(model, options)[0];
      assertTrue(
          out.contains("x = 0;\ny = 5;\nobj = 5;\n----------"), Arrays.toString(options) + out);
      assertFalse(out.contains("=========="), out);
      assertFalse(
          Pattern.compile("x = [1-5];").matcher(out).find(), Arrays.toString(options) + out);
    }
  }

  @Test
  void roundingOfAFloatConstantIsThatOfItsDouble() throws Exception {
    // a constant next to an integer or a half is not widened to the doubles next to it, which
    // reach that integer or half: 0.49999999999999994 also rounded to 1, 2.0000000000000004 had
    // the ceiling 2 and 1.9999999999999998 the floor 2
    String model =
        """
        var -10..10: g :: output_var;
        var -10..10: h :: output_var;
        var -10..10: k :: output_var;
        var -10..10: m :: output_var;
        var -10..10: r :: output_var;
        constraint float_round(0.49999999999999994, g);
        constraint float_ceil(2.0000000000000004, h);
        constraint float_floor(1.9999999999999998, k);
        constraint float_floor(-1.0e-16, m);
        constraint float_round(-2.5000000000000004, r);
        solve satisfy;
        """;
    String out = run(model, "-a")[0];
    assertTrue(
        out.endsWith("g = 0;\nh = 3;\nk = 1;\nm = -1;\nr = -3;\n----------\n==========\n"), out);
  }

  @Test
  void boolLinTakesAVariableRightHandSide() throws Exception {
    // the library declares the right-hand side of every bool_lin relation var int; all but
    // bool_lin_eq read it as a parameter and aborted ("Symbol c does not have assigned value"), as
    // did the pair cover and maximum clique detectors on bool_lin_le
    String[] relations = {"eq", "ne", "lt", "le"};
    Random random = new Random(7);
    for (int k = 0; k < 40; k++) {
      String relation = relations[random.nextInt(relations.length)];
      boolean reified = random.nextBoolean() || relation.equals("eq");
      int bools = 1 + random.nextInt(3);
      int terms = 1 + random.nextInt(4);
      int[] a = new int[terms];
      int[] index = new int[terms];
      for (int j = 0; j < terms; j++) {
        a[j] = random.nextInt(9) - 4;
        index[j] = random.nextInt(bools);
      }
      TreeSet<Integer> domain = new TreeSet<>();
      int low = random.nextInt(9) - 5;
      for (int j = random.nextInt(3); j >= 0; j--) {
        domain.add(low + random.nextInt(7));
      }
      StringBuilder model = new StringBuilder();
      for (int i = 0; i < bools; i++) {
        model.append("var bool: b").append(i).append(" :: output_var;\n");
      }
      StringJoiner values = new StringJoiner(",");
      domain.forEach(v -> values.add(String.valueOf(v)));
      model.append("var {").append(values).append("}: c :: output_var;\n");
      if (reified) {
        model.append("var bool: r :: output_var;\n");
      }
      StringJoiner coefficients = new StringJoiner(",");
      StringJoiner vars = new StringJoiner(",");
      for (int j = 0; j < terms; j++) {
        coefficients.add(String.valueOf(a[j]));
        vars.add("b" + index[j]);
      }
      model.append("constraint bool_lin_").append(relation).append(reified ? "_reif" : "");
      model.append("([").append(coefficients).append("],[").append(vars).append("],c");
      model.append(reified ? ",r);\n" : ");\n").append("solve satisfy;\n");
      int expected = 0;
      for (int bits = 0; bits < 1 << bools; bits++) {
        int sum = 0;
        for (int j = 0; j < terms; j++) {
          sum += a[j] * (bits >> index[j] & 1);
        }
        for (int c : domain) {
          boolean holds =
              switch (relation) {
                case "eq" -> sum == c;
                case "ne" -> sum != c;
                case "lt" -> sum < c;
                default -> sum <= c;
              };
          expected += reified || holds ? 1 : 0;
        }
      }
      String out = run(model.toString(), "-a")[0];
      assertEquals(expected, out.split("\n----------\n", -1).length - 1, model + out);
      assertTrue(
          out.contains(expected == 0 ? "=====UNSATISFIABLE=====" : "=========="), model + out);
    }
    // two unit coefficients, the rows that the pair cover and maximum clique detectors read
    String pair =
        """
        var bool: b0 :: output_var;
        var bool: b1 :: output_var;
        var bool: b2 :: output_var;
        var {0,1,2}: c :: output_var;
        constraint bool_lin_le([1,1],[b0,b1],c);
        constraint bool_lin_le([1,1],[b1,b2],1);
        solve satisfy;
        """;
    String out = run(pair, "-a")[0];
    assertEquals(13, out.split("\n----------\n", -1).length - 1, out);
  }

  @Test
  void disjunctiveOptionalPrunesNegativeDurations() throws Exception {
    // durations are at least 0, also of absent tasks, as in fzn_disjunctive_opt; lazy clause
    // generation dropped the absent task and printed its duration -1, the search without it aborted
    // in CumulativeUnaryOptional
    String model =
        """
        var 0..3: s0 :: output_var;
        var 0..3: s1 :: output_var;
        var {-1,0,1}: d0 :: output_var;
        var bool: o0 :: output_var;
        constraint jacop_disjunctive_optional([s0,s1],[d0,1],[o0,true]);
        solve satisfy;
        """;
    for (String[] options : new String[][] {{"-a"}, {"-a", "--lcg", "on"}}) {
      String out = run(model, options)[0];
      // absent: 16 starts times 2 durations; present: 16 with duration 0, 12 with duration 1
      assertEquals(60, out.split("\n----------\n", -1).length - 1, Arrays.toString(options) + out);
      assertFalse(out.contains("d0 = -1;"), out);
      // an absent task, and o0 then free
      out = run(model.replace("[o0,true]", "[false,true]"), options)[0];
      assertEquals(64, out.split("\n----------\n", -1).length - 1, Arrays.toString(options) + out);
      assertFalse(out.contains("d0 = -1;"), out);
    }
  }

  @Test
  void cumulativePrunesNegativeDurationsAndUses() throws Exception {
    // durations and resource uses are at least 0, as the limit is: a task of use 0, or an absent
    // task, was dropped with its duration -1 and its solutions printed, while a task that uses the
    // resource, or the propagators without learning, aborted on the negative value
    String[][] models = {
      // d0 = 0 anywhere (16), d0 = 1 apart from task 1 (12)
      {"28", "jacop_cumulative([s0,s1],[d0,1],[1,1],1)"},
      // r0 = 0 anywhere (16), r0 = 1 apart from task 1 (12)
      {"28", "jacop_cumulative([s0,s1],[1,1],[r0,1],1)"},
      // the task of use 0 is anywhere with d0 of 0 or 1
      {"32", "jacop_cumulative([s0,s1],[d0,1],[0,1],1)"},
      // the absent task is anywhere with d0 of 0 or 1
      {"32", "jacop_cumulative_optional([s0,s1],[d0,1],[1,1],1,[false,true])"},
      {"60", "jacop_cumulative_optional([s0,s1],[d0,1],[1,1],1,[o0,true])"},
      {"60", "jacop_cumulative_optional([s0,s1],[1,1],[r0,1],1,[o0,true])"},
    };
    for (String[] m : models) {
      String negative = m[1].contains("r0") ? "r0" : "d0";
      String model =
          "var 0..3: s0 :: output_var;\nvar 0..3: s1 :: output_var;\n"
              + "var {-1,0,1}: "
              + negative
              + " :: output_var;\n"
              + (m[1].contains("o0") ? "var bool: o0 :: output_var;\n" : "")
              + "constraint "
              + m[1]
              + ";\nsolve satisfy;\n";
      for (String[] options : new String[][] {{"-a"}, {"-a", "--lcg", "on"}}) {
        String out = run(model, options)[0];
        assertEquals(
            Integer.parseInt(m[0]),
            out.split("\n----------\n", -1).length - 1,
            model + Arrays.toString(options) + out);
        assertFalse(out.contains(negative + " = -1;"), out);
      }
    }
  }

  @Test
  void softGccVariableBasedRepeatedCounterKeepsExplanationsChecked() throws Exception {
    // x3 is a variable and the soft counter of 3: the network gives the counter a copy of x3, and
    // a copy of the network for the explanation checker made a fresh copy of its own, so the atoms
    // of the reasons on the network's copy were left unconstrained and a correct reason was
    // reported wrong (IllegalStateException under -Djacop.lcg.check=true)
    String model =
        "var -1..3: x0 :: output_var;\nvar -1..3: x1 :: output_var;\n"
            + "var -1..3: x2 :: output_var;\nvar -1..3: x3 :: output_var;\n"
            + "var 1..2: x4 :: output_var;\nvar 0..4: x5 :: output_var;\n"
            + "var 1..3: x6 :: output_var;\nvar 0..2: x7 :: output_var;\n"
            + "constraint jacop_softgcc_var([x0,x1,x2,x3],[-1,3],[x4,x5],[x6,x3],x7);\n"
            + "solve satisfy;\n";
    System.setProperty("jacop.lcg.check", "true");
    try {
      for (String[] options :
          new String[][] {{"-a"}, {"-a", "--lcg", "on"}, {"-a", "--lcg", "off"}}) {
        String out = run(model, options)[0];
        assertEquals(
            486, out.split("\n----------\n", -1).length - 1, Arrays.toString(options) + out);
      }
    } finally {
      System.clearProperty("jacop.lcg.check");
    }
  }

  @Test
  void emptySeqSearchNextToOtherSearchAnnotationsIsIgnored() throws IOException {
    // seq_search([]) as one of several search annotations of the solve item was chained as a
    // search of its own: it has none, and the run aborted with a NullPointerException
    String head =
        """
        var 1..3: x :: output_var;
        var 1..2: y :: output_var;
        constraint int_ne(x, y);
        """;
    for (String annotations :
        List.of(
            "seq_search([]) :: int_search([x], input_order, indomain_min, complete)",
            "int_search([x], input_order, indomain_min, complete) :: seq_search([])",
            "int_search([x], input_order, indomain_min, complete) :: seq_search([seq_search([])])"
                + " :: int_search([y], input_order, indomain_max, complete)")) {
      String out = run(head + "solve :: " + annotations + " satisfy;\n", "-a")[0];
      assertEquals(4, out.split("----------", -1).length - 1, annotations + "\n" + out);
      assertTrue(out.contains("=========="), annotations + "\n" + out);
    }
  }

  @Test
  void intPlusBoundsVarIntResultForCompleteEnumeration() throws IOException {
    // z = x + y declared var int is narrowed to JaCoP's range; ClampedBounds did not read
    // int_plus as the row x + y - z = 0, so the narrowing could not be shown harmless and -a
    // printed every solution without ==========
    String fzn =
        """
        var 1..2: x :: output_var;
        var 1..2: y :: output_var;
        var int: z :: var_is_introduced :: is_defined_var;
        constraint int_plus(x, y, z) :: defines_var(z);
        solve satisfy;
        """;
    String out = run(fzn, "-a")[0];
    assertEquals(4, out.split("----------", -1).length - 1, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void bool2intOfDomainWithoutZeroAndOneIsUnsatisfiable() throws IOException {
    // bool2int(b, i) with i declared 2..5 failed while the aliases were read, before the
    // constraints that show the narrowing of the var int d harmless: UNKNOWN instead of
    // UNSATISFIABLE
    String fzn =
        """
        var 1..2: x;
        var int: d :: output_var;
        var bool: b :: output_var;
        var 2..5: i;
        constraint int_lin_eq([1, -1], [x, d], -1);
        constraint bool2int(b, i);
        solve satisfy;
        """;
    String out = run(fzn)[0];
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }

  @Test
  void countingResultsBoundVarIntForCompleteSearch() throws IOException {
    // a var int that only counts (count, among, nvalue, gcc, set_card, bool_lin_eq), indexes
    // (arg_max) or sums (bin_packing loads, subcircuit_cost) is narrowed to JaCoP's range;
    // ClampedBounds took no bound from these, so -a printed every solution without ==========,
    // an optimum was not proven and an unsatisfiable model answered UNKNOWN
    // x and y are printed: the cases over other variables count 9 solutions for each of theirs
    String head = "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\n";
    String[][] cases = {
      {"var int: z :: output_var;\nconstraint jacop_count([x,y],2,z);\n", "9"},
      {"var int: z :: output_var;\nconstraint jacop_count_var([x,y],x,z);\n", "9"},
      {"var int: z :: output_var;\nconstraint jacop_among([x,y],{1,2},z);\n", "9"},
      {"var int: z :: output_var;\nconstraint jacop_nvalue(z,[x,y]);\n", "9"},
      {
        "var int: z :: output_var;\nvar int: w :: output_var;\nconstraint jacop_gcc([x,y],[z,w],1);\n",
        "4"
      },
      {"var int: z :: output_var;\nconstraint jacop_maximum_arg_int([x,y],z,1);\n", "9"},
      {
        "var int: z :: output_var;\nvar int: w :: output_var;\nvar int: u :: output_var;\n"
            + "constraint jacop_bin_packing([x,y],[z,w,u],[2,3],1);\n",
        "9"
      },
      {"var int: z :: output_var;\nconstraint jacop_subcircuit_cost([x,y],[1,2,3,4],z);\n", "2"},
      {
        "var set of 1..3: s :: output_var;\nvar int: z :: output_var;\nconstraint set_card(s,z);\n",
        "72"
      },
      {
        "var bool: a :: output_var;\nvar bool: b :: output_var;\nvar int: z :: output_var;\n"
            + "constraint bool_lin_eq([1,2],[a,b],z);\n",
        "36"
      }
    };
    for (String[] c : cases) {
      String out = run(head + c[0] + "solve satisfy;\n", "-a")[0];
      assertEquals(Integer.parseInt(c[1]), out.split("----------", -1).length - 1, c[0] + out);
      assertTrue(out.contains("=========="), c[0] + out);
    }
    String optimum =
        run(
            head
                + "var int: z :: output_var;\nconstraint jacop_count([x,y],2,z);\nsolve maximize z;\n")[
            0];
    assertTrue(optimum.contains("z = 2;") && optimum.contains("=========="), optimum);
    String unsat =
        run(
            head
                + "var int: z;\nconstraint jacop_count([x,y],2,z);\nconstraint int_ne(z,0);\n"
                + "constraint int_ne(z,1);\nconstraint int_ne(z,2);\nsolve satisfy;\n")[0];
    assertTrue(unsat.contains("=====UNSATISFIABLE====="), unsat);
    String gcc =
        run(
            head
                + "array[1..2] of var int: c :: output_array([1..2]);\n"
                + "constraint jacop_gcc([x,y],c,1);\nconstraint int_lin_le([-1,-1],c,-3);\n"
                + "solve satisfy;\n")[0];
    assertTrue(gcc.contains("=====UNSATISFIABLE====="), gcc);
  }

  @Test
  void countingResultsKeepCutSolutionsIncomplete() throws IOException {
    // the bounds of a count or a Boolean sum do not reach a var int that is only bounded on one
    // side by it: maximising it stops at the end of JaCoP's range without a proof, and a model
    // whose solutions all lie beyond the range is not unsatisfiable
    String head = "var 1..3: x :: output_var;\nvar 1..3: y :: output_var;\n";
    String[] cases = {
      // w >= count, unbounded above
      "var int: z;\nvar int: w :: output_var;\nconstraint jacop_count([x,y],2,z);\n"
          + "constraint int_le(z,w);\n",
      // w >= a, a row read one way only
      "var bool: a :: output_var;\nvar int: w :: output_var;\nconstraint bool_lin_le([1],[a],w);\n",
      // the count bounds z, not the value counted
      "var int: w :: output_var;\nvar int: z;\nconstraint jacop_count_var([x,y],w,z);\n",
      // set_card bounds the cardinality, not a variable above it
      "var set of 1..3: s;\nvar int: z;\nvar int: w :: output_var;\nconstraint set_card(s,z);\n"
          + "constraint int_lin_le([1,-1],[z,w],0);\n",
      // a load bounds the load, not the bin
      "var int: w :: output_var;\nvar int: z;\nvar int: u;\nvar int: v;\nconstraint int_le(x,w);\n"
          + "constraint jacop_bin_packing([x,y],[z,u,v],[2,3],1);\n"
    };
    for (String c : cases) {
      String out = run(head + c + "solve maximize w;\n")[0];
      assertFalse(out.contains("=========="), c + out);
      // every solution has w beyond JaCoP's range
      String beyond = run(head + c + "constraint int_le(536870910,w);\nsolve satisfy;\n")[0];
      assertFalse(beyond.contains("UNSATISFIABLE"), c + beyond);
      assertTrue(beyond.contains("=====UNKNOWN====="), c + beyond);
    }
    // a constant of a Boolean sum that the narrowing makes a singleton is not fixed in the model:
    // c in {0, 1000000000} or 536870909..1073741818 keeps its declared bounds
    String[] narrowedConstants = {
      "var bool: b1 :: output_var;\nvar bool: b2 :: output_var;\nvar {0, 1000000000}: c :: output_var;\n"
          + "constraint bool_lin_le([1,1],[b1,b2],c);\n"
          + "solve :: int_search([b1,b2],input_order,indomain_max,complete) maximize b1;\n",
      "var bool: b1 :: output_var;\nvar 536870909..1073741818: c :: output_var;\n"
          + "constraint bool_lin_le([536870909,536870909],[b1,true],c);\n"
          + "solve :: int_search([b1,c],input_order,indomain_max,complete) maximize b1;\n",
      "var 536870909..1073741818: c :: output_var;\n"
          + "constraint bool_lin_le([536870909,536870909],[true,true],c);\nsolve satisfy;\n",
      "var bool: b1 :: output_var;\nvar {0, 1000000000}: c :: output_var;\n"
          + "constraint bool_lin_le([1],[b1],c);\nsolve satisfy;\n"
    };
    for (String model : narrowedConstants) {
      for (String[] options : new String[][] {{}, {"-a"}}) {
        String out = run(model, options)[0];
        assertFalse(out.contains("==========") || out.contains("UNSATISFIABLE"), model + out);
      }
    }
  }
}
