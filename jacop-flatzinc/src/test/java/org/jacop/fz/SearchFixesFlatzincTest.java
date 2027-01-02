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

import static org.jacop.fz.FlatzincJvm.PLAIN;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNotSame;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Random;
import java.util.StringJoiner;
import java.util.concurrent.TimeUnit;
import java.util.function.IntSupplier;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import org.jacop.constraints.LinearInt;
import org.jacop.core.IntVar;
import org.jacop.core.Store;
import org.jacop.lcg.ShiftExplanation;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMin;
import org.jacop.search.InputOrderSelect;
import org.junit.jupiter.api.Assumptions;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Regression tests of the search that found while rucop, the Rust port of JaCoP, was compared with
 * JaCoP node by node. Each model runs in a JVM of its own, since the switches it needs are read
 * when their classes load.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class SearchFixesFlatzincTest {

  @TempDir Path tmp;

  /**
   * #1029: the second heuristic of {@code tiebreak} was ignored by priority_search. Both priority
   * variables have six values, so the tie goes to y, whose minimum is smaller, and b is labelled
   * before a.
   */
  @Test
  void prioritySearchBreaksTiesWithTheSecondHeuristic() throws Exception {
    String out =
        run(
            """
            var 1..6: x :: output_var;
            var 0..5: y :: output_var;
            var 0..3: a :: output_var;
            var 0..3: b :: output_var;
            array [1..2] of var int: k = [x,y];
            constraint int_ne(a,b);
            solve :: priority_search(k,[
              int_search([a],input_order,indomain_min,complete),
              int_search([b],input_order,indomain_min,complete)],
              tiebreak([anti_first_fail,smallest]),complete) satisfy;
            """,
            List.of(),
            PLAIN);
    assertTrue(out.contains("a = 1;") && out.contains("b = 0;"), out);
  }

  /**
   * #1030: the statistics counted a seq_search below a priority_search twice. A seq_search around a
   * single int_search explores the same tree as the int_search, so both forms report the same.
   */
  @Test
  void sequenceSearchBelowPrioritySearchIsCountedOnce() throws Exception {
    String model =
        """
        array [1..6] of var 1..5: x :: output_array([1..6]);
        array [1..2] of var int: k = [x[1],x[4]];
        constraint int_ne(x[1],x[2]);
        constraint int_ne(x[2],x[3]);
        constraint int_ne(x[1],x[3]);
        constraint int_ne(x[4],x[5]);
        constraint int_lin_eq([1,1,1,1,1,1],[x[1],x[2],x[3],x[4],x[5],x[6]],23);
        solve :: seq_search([priority_search(k,[%s,%s],input_order,complete)]) satisfy;
        """;
    String first = "int_search([x[1],x[2],x[3]],input_order,indomain_min,complete)";
    String second = "int_search([x[4],x[5],x[6]],input_order,indomain_min,complete)";
    String single = run(model.formatted(first, second), List.of(), PLAIN);
    String nested =
        run(
            model.formatted("seq_search([" + first + "])", "seq_search([" + second + "])"),
            List.of(),
            PLAIN);
    for (String s : List.of("nodes", "failures", "peakDepth")) {
      assertEquals(statistic(single, s), statistic(nested, s), s + "\n" + single + nested);
    }
    assertTrue(statistic(single, "nodes") > 0, single);
  }

  /**
   * #1031: the static degree of a set variable left out its constraints on the events BOUND, ANY
   * and CARDINALITY. s2 has three constraints and s1 one, so occurrence branches on s2 first.
   */
  @Test
  void occurrenceCountsEveryConstraintOfSetVariable() throws Exception {
    String out =
        run(
            """
            var set of 1..3: s1 :: output_var;
            var set of 1..3: s2 :: output_var;
            var 0..3: c1;
            var 1..2: c2;
            array [1..2] of var set of int: ss = [s1,s2];
            constraint jacop_disjoint(s1,s2);
            constraint set_card(s2,c1);
            constraint set_card(s2,c2);
            solve :: set_search(ss,occurrence,indomain_min,complete) satisfy;
            """,
            List.of(),
            PLAIN);
    assertTrue(out.contains("s1 = 3..3;") && out.contains("s2 = 1..2;"), out);
  }

  /**
   * #1034: under the virtual clock, free search before LCG on objectives with many squares took the
   * whole time-out instead of its share, and LCG never started.
   */
  @Test
  void freeSearchBeforeLcgKeepsToItsShareOfTheVirtualTimeOut() throws Exception {
    int n = 12;
    StringBuilder s = new StringBuilder();
    StringBuilder squares = new StringBuilder();
    StringBuilder ones = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      s.append("var -20..20: x").append(i).append(" :: output_var;\n");
      s.append("var 0..400: s").append(i).append(";\n");
      String comma = i == 0 ? "" : ",";
      squares.append(comma).append('s').append(i);
      xs.append(comma).append('x').append(i);
      ones.append(comma).append('1');
    }
    s.append("var 0..5000: cost :: output_var;\n");
    for (int i = 0; i < n; i++) {
      s.append("constraint int_times(x").append(i).append(",x").append(i);
      s.append(",s").append(i).append(");\n");
      for (int j = i + 1; j < n; j++) {
        s.append("constraint int_ne(x").append(i).append(",x").append(j).append(");\n");
      }
    }
    s.append("constraint int_lin_eq([").append(ones).append(",-1],[").append(squares);
    s.append(",cost],0);\n");
    s.append("constraint int_lin_eq([").append(ones).append("],[").append(xs).append("],97);\n");
    s.append("constraint int_lin_eq([-2,9,8,-5,2,6,9,-7,-9,6,-1,8],[").append(xs);
    s.append("],211);\n");
    s.append("constraint int_lin_eq([-2,-3,6,8,8,6,3,-5,-2,-5,7,3],[").append(xs);
    s.append("],-187);\n");
    s.append("solve minimize cost;\n");
    String out =
        run(
            s.toString(),
            List.of("-Djacop.virtualClock=true", "-Dorg.jacop.fz.squaredObjectiveTerms=5"),
            List.of(
                "-f", "-debug", "-t", "1000", "--free-config", "ls-auto=0,tabu=0", "--lp", "off"));
    assertTrue(out.contains("% free search first:"), out);
    assertTrue(statistic(out, "lcgSatConflicts") > 0, out);
  }

  /**
   * #1039: the checker of the explanations replayed the reasons of a DiffnK alone, without the
   * presence handles that the front end found by probing the whole model, and called them wrong.
   */
  @Test
  void explanationCheckerLeavesOutDiffnKWithPresenceHandles() throws Exception {
    String out =
        run(
            """
            var bool: p0 :: output_var;
            var 0..7: o0_0 :: output_var;
            var 0..1: l0_0 :: output_var;
            var {2,5,6}: o0_1 :: output_var;
            var 0..4: l0_1 :: output_var;
            var bool: p1 :: output_var;
            var {6,7}: o1_0 :: output_var;
            var {0,1,2,7}: o1_1 :: output_var;
            var 0..3: l1_1 :: output_var;
            var bool: p2 :: output_var;
            var 0..7: o2_0 :: output_var;
            var 0..1: l2_0 :: output_var;
            var 0..7: o2_1 :: output_var;
            var bool: p3 :: output_var;
            var 0..7: o3_0 :: output_var;
            var 0..7: o3_1 :: output_var;
            var {0,2,4}: l3_1 :: output_var;
            var bool: p4 :: output_var;
            var {4,7}: o4_0 :: output_var;
            var 0..2: l4_0 :: output_var;
            var {2,3,4,5}: o4_1 :: output_var;
            var {0,1,3,4}: l4_1 :: output_var;
            var bool: p5 :: output_var;
            var {0,1}: o5_0 :: output_var;
            var 0..1: l5_0 :: output_var;
            var 0..7: o5_1 :: output_var;
            var 0..3: l5_1 :: output_var;
            var 0..7: o6_0 :: output_var;
            var {0,1,2,4}: l6_0 :: output_var;
            var {3,5}: o6_1 :: output_var;
            var 1..4: l6_1 :: output_var;
            var bool: p7 :: output_var;
            var 0..7: o7_0 :: output_var;
            var 0..7: o7_1 :: output_var;
            var {0,2,3}: l7_1 :: output_var;
            var -100000000..100000000: obj :: output_var;
            array [1..28] of var int: s = [l7_1,o4_1,o6_1,l3_1,o6_0,l6_1,l5_0,o2_0,o4_0,o5_1,
              l1_1,o0_0,l4_0,o3_0,o5_0,l5_1,o1_1,l4_1,l0_1,o3_1,o1_0,l0_0,o0_1,o7_0,o7_1,o2_1,
              l2_0,l6_0];
            constraint int_le_reif(1,l0_0,p0);
            constraint int_le_reif(1,l0_1,p0);
            constraint int_le_reif(1,l1_1,p1);
            constraint int_le_reif(1,l2_0,p2);
            constraint int_le_reif(1,l3_1,p3);
            constraint int_le_reif(1,l4_0,p4);
            constraint int_le_reif(1,l4_1,p4);
            constraint int_le_reif(1,l5_0,p5);
            constraint int_le_reif(1,l5_1,p5);
            constraint int_le_reif(1,l7_1,p7);
            constraint jacop_diffn_k([o0_0,o0_1,o1_0,o1_1,o2_0,o2_1,o3_0,o3_1,o4_0,o4_1,o5_0,
              o5_1,o6_0,o6_1,o7_0,o7_1],[l0_0,l0_1,2,l1_1,l2_0,1,2,l3_1,l4_0,l4_1,l5_0,l5_1,
              l6_0,l6_1,0,l7_1],2,false);
            constraint bool_clause([p0,p1,p2,p3,p4,p5,p7],[]);
            constraint int_lin_eq([1,-1,1,3,3,3,3,1,-1,1,2,3,2,1,2,3,1,1,2,1,3,2,-1,3,1,3,1,2,-1],
              [l0_0,l0_1,l1_1,l2_0,l3_1,l4_0,l4_1,l5_0,l5_1,l6_0,l6_1,l7_1,o0_0,o0_1,o1_0,o1_1,
              o2_0,o2_1,o3_0,o3_1,o4_0,o4_1,o5_0,o5_1,o6_0,o6_1,o7_0,o7_1,obj],0);
            solve :: int_search(s,input_order,indomain_max,complete) maximize obj;
            """,
            List.of("-Djacop.lcg.check=true"),
            List.of());
    assertFalse(out.contains("wrong explanation"), out);
    assertTrue(out.contains("=========="), out);
  }

  /**
   * Two runs of a model take the same course: the maps and sets of presolve, the detectors and the
   * bounds are read in the order they were filled. Those keyed by identity hashes, which change
   * from run to run, made this model take 315 or 316 propagations.
   */
  @Test
  void searchDoesNotDependOnIdentityHashes() throws Exception {
    String model;
    try (InputStream in = getClass().getResourceAsStream("movie_scheduling.fzn")) {
      assertNotNull(in);
      model = new String(in.readAllBytes(), StandardCharsets.UTF_8);
    }
    List<String> first = List.of();
    for (int hash = 1; hash <= 3; hash++) {
      String out =
          run(
              model,
              List.of(
                  "-XX:+UnlockExperimentalVMOptions",
                  "-XX:hashCode=" + hash,
                  "-Djacop.virtualClock=true"),
              List.of("--presolve", "on"));
      List<String> counts = new ArrayList<>();
      for (String s : List.of("nodes", "propagations", "failures", "peakDepth")) {
        counts.add(s + "=" + statistic(out, s));
      }
      if (hash == 1) {
        first = counts;
      }
      assertEquals(first, counts, out);
    }
  }

  /**
   * Under the virtual clock the time-out of a depth-first search was a time of the wall clock: the
   * front end gave each search the time left on the wall clock, so box (float_search) ended at
   * 823,521 or 840,433 nodes at -t 5000 from run to run. It now counts the calls of consistency,
   * here one to a millisecond: the search stops after about 2,000 of them, and runs with other
   * settings of the JVM stop at the same node. Before, it ran for the 2 s of the wall clock, some
   * 160,000 calls or more.
   */
  @Test
  void depthFirstSearchTimeOutCountsWorkUnderTheVirtualClock() throws Exception {
    String model =
        Files.readString(Path.of("../jacop-benchmarks/src/test/fz/upTo5sec/box/box.fzn"));
    List<String> clock =
        List.of("-Djacop.virtualClock=true", "-Djacop.virtualClock.propagationsPerMs=1");
    List<String> options = List.of("-t", "2000");
    String first = run(model, clock, options);
    List<String> other = new ArrayList<>(List.of("-XX:+UnlockExperimentalVMOptions"));
    other.addAll(List.of("-XX:hashCode=4", "-Xmx600m"));
    other.addAll(clock);
    String second = run(model, other, options);
    assertTrue(first.contains("=====TIME-OUT====="), first);
    assertTrue(statistic(first, "propagations") < 50_000, first);
    assertEquals(withoutTimes(first), withoutTimes(second));
  }

  /**
   * The split-bounds reasons of the shift explanations are a setting of the store, off under -f;
   * the store presolve derives kept the default, on, so that -f --presolve on explained
   * hakank_two_cube_calendar with them (282 nodes against 374). The derived store takes the setting
   * of the loaded one: the run is the same as with the reasons turned off by the property.
   */
  @Test
  void presolvedStoreKeepsTheSplitReasonsOfFreeSearch() throws Exception {
    String model =
        Files.readString(
            Path.of(
                "../jacop-benchmarks/src/test/fz/upTo5sec/hakank_two_cube_calendar/"
                    + "hakank_two_cube_calendar.fzn"));
    List<String> options = List.of("-s", "-f", "--presolve", "on");
    String byStore = run(model, List.of("-Djacop.virtualClock=true"), options);
    String off =
        run(
            model,
            List.of(
                "-Djacop.virtualClock=true",
                "-D" + ShiftExplanation.SPLIT_BOUNDS_PROPERTY + "=false"),
            options);
    assertTrue(byStore.contains("%%%mzn-stat: nodes="), byStore);
    assertEquals(withoutTimes(off), withoutTimes(byStore));
  }

  /**
   * Under the virtual clock a child search counted its time-out from its first entry: a child
   * entered late ran for up to another time-out, so that a master with a child, both given 300 ms,
   * made 562,182 calls of consistency for a budget of 300,000. The time-outs of the child searches
   * now start with the labeling of the master.
   */
  @Test
  void childSearchTimeOutStartsWithTheMasterUnderTheVirtualClock() throws Exception {
    List<String> line = new ArrayList<>();
    line.add(Path.of(System.getProperty("java.home"), "bin", "java").toString());
    line.add("-Djacop.virtualClock=true");
    line.add("-cp");
    line.add(System.getProperty("java.class.path"));
    line.add(ChildChain.class.getName());
    line.add("300");
    Process p = new ProcessBuilder(line).redirectErrorStream(true).start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    assertTrue(p.waitFor(60, TimeUnit.SECONDS), out);
    Matcher m = Pattern.compile("calls=(\\d+) masterTimeOut=true").matcher(out);
    assertTrue(m.find(), out);
    // the budget, and the calls of the node at which the search notices it
    assertTrue(Long.parseLong(m.group(1)) <= 300_000 + 100, out);
  }

  /**
   * A master search whose first solution needs some 2^17 leaves and a child search without a
   * solution, both given the time-out of the argument before the labeling, as the front end sets
   * them. Prints the calls of consistency at the end.
   */
  static final class ChildChain {

    private ChildChain() {}

    // sum(a) = 2k and sum(a) + a0 = 2j + 1, which only a0 = 1 satisfies; without a0, nothing does
    private static IntVar[] parity(Store store, String name, int n, boolean feasible) {
      IntVar[] a = new IntVar[n];
      IntVar[] even = new IntVar[n + 1];
      IntVar[] odd = new IntVar[n + 2];
      int[] ones = new int[n + 1];
      int[] oddWeights = new int[n + 2];
      for (int i = 0; i < n; i++) {
        a[i] = new IntVar(store, name + i, 0, 1);
        even[i] = a[i];
        odd[i] = a[i];
        ones[i] = 1;
        oddWeights[i] = 1;
      }
      even[n] = new IntVar(store, name + "k", 0, n);
      ones[n] = -2;
      odd[n] = new IntVar(store, name + "j", 0, n);
      oddWeights[n] = -2;
      odd[n + 1] = feasible ? a[0] : new IntVar(store, name + "zero", 0, 0);
      oddWeights[n + 1] = 1;
      store.impose(new LinearInt(even, ones, "==", 0));
      store.impose(new LinearInt(odd, oddWeights, "==", 1));
      return a;
    }

    public static void main(String[] args) {
      long millis = Long.parseLong(args[0]);
      Store store = new Store();
      IntVar[] a = parity(store, "a", 18, true);
      IntVar[] c = parity(store, "c", 40, false);
      DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
      DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
      master.setPrintInfo(false);
      child.setPrintInfo(false);
      child.setSelectChoicePoint(new InputOrderSelect<>(store, c, new IndomainMin<>()));
      master.addChildSearch(child);
      master.setTimeOutMilliseconds(millis);
      child.setTimeOutMilliseconds(millis);
      master.labeling(store, new InputOrderSelect<>(store, a, new IndomainMin<>()));
      IO.println(
          "calls=" + store.numberConsistencyCalls + " masterTimeOut=" + master.timeOutOccured);
    }
  }

  /**
   * Under the virtual clock the probes of the impact heuristic before search stopped after a second
   * of the wall clock (org.jacop.search.impact.probeMillis): 1000 variables, 3000 rows and 3000
   * disequalities made 16,000 probes and printed one solution, and 7,606 probes and another one in
   * an interpreted JVM. The budget now counts calls of consistency, here one to a millisecond: 100
   * ms make fewer than 100 probes, where the wall clock let the 1,279 probes of this model run.
   */
  @Test
  void impactProbesCountWorkUnderTheVirtualClock() throws Exception {
    Random random = new Random(7);
    int n = 80;
    StringBuilder s = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      s.append("var 1..30: x").append(i).append(" :: output_var;\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
    }
    for (int k = 0; k < 120; k++) {
      List<String> cs = new ArrayList<>();
      List<String> vs = new ArrayList<>();
      int sum = 0;
      for (int j = 0; j < 4; j++) {
        int c = 1 + random.nextInt(9);
        sum += c;
        cs.add(Integer.toString(c));
        vs.add("x" + random.nextInt(n));
      }
      s.append("constraint int_lin_le([").append(String.join(",", cs)).append("],[");
      s.append(String.join(",", vs)).append("],").append(sum * (10 + random.nextInt(13)));
      s.append(");\n");
    }
    for (int k = 0; k < 150; k++) {
      int a = random.nextInt(n);
      int b = (a + 1 + random.nextInt(n - 1)) % n;
      s.append("constraint int_ne(x").append(a).append(",x").append(b).append(");\n");
    }
    s.append("solve :: int_search([").append(xs).append("], impact, indomain_max, complete)");
    s.append(" satisfy;\n");
    List<String> clock =
        List.of(
            "-Djacop.virtualClock=true",
            "-Djacop.virtualClock.propagationsPerMs=1",
            "-Dorg.jacop.search.impact.probeMillis=100");
    List<String> options = List.of("--lcg", "off", "--search-statistics");
    String first = run(s.toString(), clock, options);
    List<String> other = new ArrayList<>(List.of("-XX:TieredStopAtLevel=1"));
    other.addAll(clock);
    String second = run(s.toString(), other, options);
    assertTrue(first.contains("----------"), first);
    long probes = statistic(first, "impactProbes");
    assertTrue(probes > 0 && probes < 100, first);
    assertEquals(withoutTimes(first), withoutTimes(second));
  }

  /**
   * Under the virtual clock each subproblem of goal_hierarchy got the time left on the wall clock,
   * so that the second of two goals got -t 3113 or 3147 of 4000 from run to run, and another
   * solution. Each subproblem now gets the time-out less the work of the searches before it. Here,
   * at one call of consistency to a millisecond, the first goal takes some 29,500 of the 40,000
   * calls and the second goal stops at the time-out; on the wall clock it got almost the whole
   * time-out again, and the run took 60,884 calls.
   */
  @Test
  void goalHierarchySubproblemsShareTheVirtualTimeOut() throws Exception {
    String model;
    try (InputStream in = getClass().getResourceAsStream("goal_hierarchy_budget.fzn")) {
      assertNotNull(in);
      model = new String(in.readAllBytes(), StandardCharsets.UTF_8);
    }
    List<String> clock =
        List.of("-Djacop.virtualClock=true", "-Djacop.virtualClock.propagationsPerMs=1");
    List<String> options =
        List.of("--lcg", "off", "--presolve", "off", "--symmetry", "off", "-s", "-t", "40000");
    String first = run(model, clock, options);
    List<String> other = new ArrayList<>(List.of("-XX:TieredStopAtLevel=1"));
    other.addAll(clock);
    String second = run(model, other, options);
    assertTrue(first.contains("c1 = 471;") && first.contains("=====TIME-OUT====="), first);
    assertTrue(statistic(first, "propagations") < 40_000 + 1000, first);
    assertEquals(withoutTimes(first), withoutTimes(second));
  }

  /**
   * Local search leaves the model's own lex-leader constraints to the canonicalizer once a check
   * finds them a symmetry of the model. The check had a wall-time budget, a twentieth of the time
   * left, also under the virtual clock: opd flener_et_al_15_350_100 at -t 90000 -f took 4 s of its
   * 4.5 s and found 25, under load it was cut short and found 45. Under the virtual clock it now
   * counts its steps (4 microseconds each) against a twentieth of the time-out. Here, an optimal
   * design with 5 rows of 20, whose check takes 5056 steps: under -t 1000 (12,500 steps) it ends
   * even in the interpreter, which took more than the 50 ms of the wall-time budget, and under -t
   * 300 (3750 steps) it is cut short at every run. The watchdog waits 40 times the time-out, so
   * that a loaded machine does not end the interpreted run first.
   */
  @Test
  void modelLexCheckIsNotCutByTheWallClockUnderTheVirtualClock() throws Exception {
    int v = 5;
    int b = 20;
    StringBuilder vars = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    String ones = String.join(",", Collections.nCopies(b, "1"));
    for (int i = 0; i < v; i++) {
      StringJoiner row = new StringJoiner(",");
      for (int k = 0; k < b; k++) {
        vars.append("var 0..1: x").append(i).append('_').append(k).append(";\n");
        row.add("x" + i + "_" + k);
      }
      cons.append("constraint int_lin_eq([").append(ones).append("],[").append(row);
      cons.append("],").append(b / 2).append(");\n");
    }
    vars.append("var 0..").append(b).append(": objective :: output_var;\n");
    for (int i = 0; i < v; i++) {
      for (int j = i + 1; j < v; j++) {
        StringJoiner products = new StringJoiner(",");
        for (int k = 0; k < b; k++) {
          String p = "p" + i + "_" + j + "_" + k;
          vars.append("var 0..1: ").append(p).append(";\n");
          cons.append("constraint int_times(x").append(i).append('_').append(k).append(",x");
          cons.append(j).append('_').append(k).append(',').append(p).append(");\n");
          products.add(p);
        }
        cons.append("constraint int_lin_le([").append(ones).append(",-1],[").append(products);
        cons.append(",objective],0);\n");
      }
    }
    for (int i = 0; i + 1 < v; i++) {
      cons.append("constraint jacop_lex_lesseq_int(").append(line(i + 1, -1, b));
      cons.append(',').append(line(i, -1, b)).append(");\n");
    }
    for (int k = 0; k + 1 < b; k++) {
      cons.append("constraint jacop_lex_lesseq_int(").append(line(-1, k + 1, v));
      cons.append(',').append(line(-1, k, v)).append(");\n");
    }
    StringJoiner all = new StringJoiner(",");
    for (int i = 0; i < v; i++) {
      for (int k = 0; k < b; k++) {
        all.add("x" + i + "_" + k);
      }
    }
    String model =
        vars.toString()
            + cons
            + "solve :: seq_search([int_search(["
            + all
            + "],input_order,indomain_max,complete),"
            + "int_search([objective],input_order,indomain_min,complete)]) minimize objective;\n";
    List<String> clock = List.of("-Djacop.virtualClock=true", "-Djacop.virtualClock.wallFactor=40");
    List<String> interpreted = new ArrayList<>(List.of("-Xint"));
    interpreted.addAll(clock);
    String out = run(model, interpreted, List.of("-f", "--search-statistics", "-t", "1000"));
    assertTrue(out.contains("%%%mzn-stat: lsModelLex=23"), out);
    out = run(model, clock, List.of("-f", "--search-statistics", "-t", "300"));
    assertTrue(out.contains("objective = ") && !out.contains("lsModelLex"), out);
  }

  // row i (column -1) or column k (row -1) of the matrix x, of n cells
  private static String line(int i, int k, int n) {
    StringJoiner cells = new StringJoiner(",", "[", "]");
    for (int c = 0; c < n; c++) {
      cells.add("x" + (i < 0 ? c : i) + "_" + (i < 0 ? k : c));
    }
    return cells.toString();
  }

  /**
   * The subproblems of several goals are charged the virtual time they spent on the clock that
   * counts their time-out: with LCG the work of its solver, and not only the calls of consistency
   * of the store (la05_x3 at -t 1000: 561 ms, where the calls count 208).
   */
  @Test
  void subRunReadsTheClockOfLcg() throws Exception {
    String out =
        subRunSpent(
            List.of(),
            "-t",
            "1000",
            Path.of("../jacop-benchmarks/src/test/fz/above10min/rcpsp-data_la_x/la05_x3.fzn")
                .toAbsolutePath()
                .toString());
    assertTrue(subRunValue(out, "spent") > subRunValue(out, "calls"), out);
  }

  /**
   * The workers of a portfolio make their options in threads of their own; they belong to the run
   * in turn all the same, so a subproblem solved with -p is charged the time its workers spent, not
   * nothing.
   */
  @Test
  void subRunReachesThePortfolioWorkers() throws Exception {
    String out =
        subRunSpent(
            List.of("-Djacop.virtualClock.propagationsPerMs=1"),
            "-p",
            "2",
            "--lcg",
            "off",
            "-t",
            "40000",
            firstGoal());
    assertEquals(3, subRunValue(out, "runs"), out);
    long spent = subRunValue(out, "spent");
    assertTrue(spent > 20_000 && spent <= 40_000, out);
  }

  /**
   * A subproblem started with a small rest of the time-out keeps the wall-clock guard of the
   * calling run for its set-up, not wallFactor times its own small -t: here 60 s from the start,
   * not 50 ms.
   */
  @Test
  void subRunKeepsTheWallGuardOfTheCallingRun() throws Exception {
    String out = subRunSpent(List.of(), "-t", "5", firstGoal());
    assertTrue(subRunValue(out, "setUp") > 50_000, out);
  }

  // the first goal of goal_hierarchy_budget.fzn as a model of its own
  private String firstGoal() throws IOException {
    String model;
    try (InputStream in = getClass().getResourceAsStream("goal_hierarchy_budget.fzn")) {
      assertNotNull(in);
      model = new String(in.readAllBytes(), StandardCharsets.UTF_8);
    }
    Path file = tmp.resolve("first_goal.fzn");
    Files.writeString(file, model.replaceAll("(?m)^solve .*$", "solve minimize c1;"));
    return file.toString();
  }

  // runs SubRunSpent under the virtual clock with the properties and arguments given
  private static String subRunSpent(List<String> properties, String... args) throws Exception {
    List<String> line = new ArrayList<>();
    line.add(Path.of(System.getProperty("java.home"), "bin", "java").toString());
    line.add("-Djacop.virtualClock=true");
    line.addAll(properties);
    line.add("-cp");
    line.add(System.getProperty("java.class.path"));
    line.add(SubRunSpent.class.getName());
    line.addAll(List.of(args));
    Process p = new ProcessBuilder(line).redirectErrorStream(true).start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    assertTrue(p.waitFor(120, TimeUnit.SECONDS), out);
    return out;
  }

  private static long subRunValue(String out, String name) {
    Matcher m = Pattern.compile(" " + name + "=(\\d+)").matcher(out);
    assertTrue(m.find(), out);
    return Long.parseLong(m.group(1));
  }

  /**
   * Solves a model as a run in turn ({@link Options.SubRun}) under a guard of the calling run that
   * ends in a minute, with the arguments given, and prints the virtual time the run spent, the most
   * that the clock of the calls of consistency of one of its options counted, the options in the
   * run and the set-up deadline of the first, as milliseconds from the start.
   */
  static final class SubRunSpent {

    private SubRunSpent() {}

    public static void main(String[] args) {
      long start = System.currentTimeMillis();
      Options.SubRun run = new Options.SubRun(start + 60_000);
      List<Options> runs = new ArrayList<>();
      int status =
          Options.solveAsSubRun(
              run,
              () -> {
                int s = new Fz2jacop().callMain(args);
                runs.addAll(run.runs());
                return s;
              });
      long calls = 0;
      for (Options o : runs) {
        calls = Math.max(calls, o.virtualSearchMillisSpent());
      }
      IO.println(
          "status="
              + status
              + " spent="
              + run.spentMillis()
              + " calls="
              + calls
              + " runs="
              + runs.size()
              + " setUp="
              + (runs.get(0).setUpDeadline() - start));
    }
  }

  /**
   * Under the virtual clock the feasibility pump (--free-config pump=1) stopped at a deadline of
   * the wall clock: a multi-knapsack of 300 0/1 variables at -t 3000 made one distance problem when
   * idle and none under load, and the search then took 7,603 or 8,781 nodes. The deadline now
   * counts the work of the pump's simplex. Here a millisecond of it is out of reach, so the pump
   * makes the 3 problems that pump-iterations allows, where the 1 ms of pump-max on the wall clock
   * ended it before the first.
   */
  @Test
  void feasibilityPumpCountsWorkUnderTheVirtualClock() throws Exception {
    Random random = new Random(5);
    int n = 300;
    StringBuilder s = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      s.append("var 0..1: x").append(i).append(" :: output_var;\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
    }
    s.append("var 0..30000: obj :: output_var;\n");
    for (int k = 0; k < 60; k++) {
      StringBuilder w = new StringBuilder();
      int sum = 0;
      for (int i = 0; i < n; i++) {
        int c = 1 + random.nextInt(60);
        sum += c;
        w.append(i == 0 ? "" : ",").append(c);
      }
      s.append("constraint int_lin_le([").append(w).append("],[").append(xs).append("],");
      s.append(sum / 4).append(");\n");
    }
    for (int k = 0; k < 240; k++) {
      StringBuilder vs = new StringBuilder();
      for (int j = 0; j < 7; j++) {
        vs.append(j == 0 ? "" : ",").append('x').append(random.nextInt(n));
      }
      s.append("constraint int_lin_le([-3,-3,-3,-3,-3,-3,-3],[").append(vs).append("],-4);\n");
    }
    for (int k = 0; k < 120; k++) {
      int a = random.nextInt(n);
      int b = (a + 1 + random.nextInt(n - 1)) % n;
      s.append("constraint int_lin_le([1,1],[x").append(a).append(",x").append(b);
      s.append("],1);\n");
    }
    StringBuilder p = new StringBuilder();
    for (int i = 0; i < n; i++) {
      p.append(1 + random.nextInt(99)).append(',');
    }
    s.append("constraint int_lin_eq([").append(p).append("-1],[").append(xs).append(",obj],0);\n");
    s.append("solve maximize obj;\n");
    String out =
        run(
            s.toString(),
            List.of("-Djacop.virtualClock=true", "-Djacop.virtualClock.lpWorkPerMs=1000000000000"),
            List.of(
                "-f",
                "--search-statistics",
                "-t",
                "3000",
                "--free-config",
                "pump=1,pump-max=1,pump-iterations=3"));
    assertEquals(3, statistic(out, "pumpIterations"), out);
  }

  /**
   * Under the virtual clock the watchdog of the command line fired after wallFactor (10) times the
   * time left, so a start of the run that took longer than the time-out left it 10 ms: an
   * interpreted JVM at -t 300 ended after a second with "Model not yet posed" instead of solving.
   * It now fires at the end of the time the set-up may take, wallFactor times the time-out from the
   * start: here a run that started 400 ms ago at -t 300 waits some 2,600 ms, not 10.
   */
  @Test
  void watchdogWaitsTheSetUpTimeUnderTheVirtualClock() throws Exception {
    List<String> line =
        List.of(
            Path.of(System.getProperty("java.home"), "bin", "java").toString(),
            "-Djacop.virtualClock=true",
            "-cp",
            System.getProperty("java.class.path"),
            WatchdogDelay.class.getName());
    Process p = new ProcessBuilder(line).redirectErrorStream(true).start();
    String out = new String(p.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
    assertTrue(p.waitFor(60, TimeUnit.SECONDS), out);
    Matcher m = Pattern.compile("delay=(\\d+)").matcher(out);
    assertTrue(m.find(), out);
    long delay = Long.parseLong(m.group(1));
    assertTrue(delay > 2000 && delay <= 2600, out);
  }

  /** Prints the delay of the watchdog of a run at -t 300 that started 400 ms ago. */
  static final class WatchdogDelay {

    private WatchdogDelay() {}

    public static void main(String[] args) {
      Options opt = new Options(new String[] {"-t", "300", "model.fzn"});
      opt.startedEarlier(400);
      IO.println("delay=" + Fz2jacop.watchdogDelay(opt));
    }
  }

  // the output without the lines of times and memory, which differ from run to run
  private static String withoutTimes(String out) {
    return out.lines()
        .filter(l -> !l.matches("%%%mzn-stat: (\\w*[Tt]ime|peakMem)=.*"))
        .filter(l -> !l.startsWith("Picked up"))
        .collect(Collectors.joining("\n"));
  }

  /**
   * The search takes a stack frame per left branch, and 5000 int_le_imp minimized with {@code -t
   * 600000} overflowed the 1 MB stack of a JVM started without -Xss: with -t at 300 s or more, the
   * search without learning that runs before LCG got a slice of a second (0.5 % of -t, at most 1
   * s), long enough to dive 2600 levels once compiled. The command line and the portfolio threads
   * now solve in a thread with a stack of their own. A JVM with a 256 KB stack and a dive of 5000
   * levels without a time-out reproduce it at once, for one thread and for the threads of a
   * portfolio.
   */
  @Test
  void deepSearchDoesNotOverflowTheStackOfTheJvm() throws Exception {
    int n = 5000;
    StringBuilder model = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var 0..3: x").append(i).append(";\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
    }
    model.append("var 0..3: last :: output_var;\n");
    model.append("array [1..").append(n + 1).append("] of var int: xs = [").append(xs);
    model.append(",last];\nconstraint int_lin_le([1,1],[x0,x1],5);\n");
    model.append("solve :: int_search(xs,input_order,indomain_max,complete) satisfy;\n");
    List<String> portfolio = new ArrayList<>(PLAIN);
    // two threads that split the annotation's search, so that no thread with LCG answers for them
    portfolio.addAll(List.of("-p", "2", "--free-config", "portfolio-dfs-split=2"));
    for (List<String> options : List.of(PLAIN, portfolio)) {
      String out = run(model.toString(), List.of("-Xss256k"), options);
      assertFalse(out.contains("Stack overflow"), out);
      assertTrue(out.contains("last = 3;"), out);
    }
  }

  /**
   * The command line solves on a stack of 100 MB and each thread of a portfolio on one of 32 MB, so
   * a search 150,000 levels deep (int_ne over a chain of 1..3 variables) answered with one thread
   * and printed "Stack overflow" and UNKNOWN with -p 2. A thread of a portfolio now takes its share
   * of the stack of 17 threads of 32 MB, up to that of the command line. Scaled down here: 1 MB for
   * a thread of a portfolio, 16 MB for the command line and 64 MB for all, and a dive of 8000
   * levels.
   */
  @Test
  void smallPortfolioThreadsTakeTheStackOfTheCommandLine() throws Exception {
    int n = 8000;
    StringBuilder model = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      model.append("var 0..3: x").append(i).append(";\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
    }
    model.append("var 0..3: last :: output_var;\n");
    model.append("array [1..").append(n + 1).append("] of var int: xs = [").append(xs);
    model.append(",last];\nconstraint int_lin_le([1,1],[x0,x1],5);\n");
    model.append("solve :: int_search(xs,input_order,indomain_max,complete) satisfy;\n");
    List<String> stacks =
        List.of(
            "-Dorg.jacop.fz.stackMB=16",
            "-Dorg.jacop.fz.portfolioStackMB=1",
            "-Dorg.jacop.fz.portfolioStacksMB=64");
    List<String> portfolio = new ArrayList<>(PLAIN);
    portfolio.addAll(List.of("-p", "2", "--free-config", "portfolio-dfs-split=2"));
    for (List<String> options : List.of(PLAIN, portfolio)) {
      String out = run(model.toString(), stacks, options);
      assertFalse(out.contains("Stack overflow"), out);
      assertTrue(out.contains("last = 3;"), out);
    }
  }

  /**
   * A small portfolio gives its threads more stack than 32 MB; under a limit of address space
   * (ulimit -v 2200000, -p 2) the 100 MB stacks failed to start where 32 MB ones did, the JVM
   * printed a warning on the output and the threads solved on the 1 MB stack of the caller. Under a
   * limit the threads now take 32 MB (read from /proc/self/limits), and a thread that cannot start
   * with its share starts with 32 MB.
   */
  @Test
  void portfolioThreadsFallBackToThirtyTwoMegabytes(@TempDir Path dir) throws Exception {
    Path unlimited = dir.resolve("unlimited");
    Files.writeString(
        unlimited,
        "Max stack size  8388608  unlimited  bytes\nMax address space  unlimited  unlimited  bytes\n");
    Path limited = dir.resolve("limited");
    Files.writeString(limited, "Max address space  2252800000  2252800000  bytes\n");
    assertTrue(SolverStack.addressSpaceUnlimited(unlimited));
    assertFalse(SolverStack.addressSpaceUnlimited(limited));
    assertTrue(SolverStack.addressSpaceUnlimited(dir.resolve("missing")));
    Assumptions.assumeTrue(SolverStack.ADDRESS_SPACE_UNLIMITED);
    int[] runs = new int[1];
    // the share of 8 MB cannot start, the fallback of 2 MB can
    SolverStack.maxStartBytesForTest = 4 << 20;
    SolverStack.Starts run = new SolverStack.Starts();
    try {
      Thread t = SolverStack.startWithFallback(run, () -> runs[0]++, "share", 8 << 20, 2 << 20);
      assertNotNull(t);
      t.join();
      assertTrue(run.shareFailed);
    } finally {
      SolverStack.maxStartBytesForTest = Long.MAX_VALUE;
    }
    assertEquals(1, runs[0]);
    // the share is tried again in another run
    Thread t =
        SolverStack.startWithFallback(
            new SolverStack.Starts(), () -> runs[0]++, "share", 8 << 20, 2 << 20);
    assertNotNull(t);
    t.join();
    assertEquals(2, runs[0]);
  }

  /**
   * One solver thread that could not start (out of memory for the moment) disabled the solver
   * threads for the rest of the JVM: every later model run in process (callMain, a test, the next
   * Fz2jacop.main) solved on the calling thread with its stack, 1 MB without -Xss, and the
   * portfolios took the small stack. A failed start now holds for its run: within the run no later
   * start is tried, and the next run starts its threads again.
   */
  @Test
  void aSolverThreadThatCannotStartDisablesThreadsForItsRunOnly() {
    Thread caller = Thread.currentThread();
    Thread[] ranIn = new Thread[3];
    SolverStack.maxStartBytesForTest = 4 << 20;
    try {
      int status =
          SolverStack.call(
              () -> {
                ranIn[0] = Thread.currentThread();
                // within the run a start is not tried again, even one that would succeed
                SolverStack.maxStartBytesForTest = Long.MAX_VALUE;
                return SolverStack.call(
                    () -> {
                      ranIn[1] = Thread.currentThread();
                      return 7;
                    },
                    "inner",
                    1 << 20);
              },
              "solver",
              8 << 20);
      assertEquals(7, status);
    } finally {
      SolverStack.maxStartBytesForTest = Long.MAX_VALUE;
    }
    assertSame(caller, ranIn[0]);
    assertSame(caller, ranIn[1]);
    int status =
        SolverStack.call(
            () -> {
              ranIn[2] = Thread.currentThread();
              return 7;
            },
            "solver",
            1 << 20);
    assertEquals(7, status);
    assertNotSame(caller, ranIn[2]);
  }

  /**
   * A solver thread that cannot start (out of memory or threads, as under {@code ulimit -v}) left
   * its error uncaught in a portfolio thread, and the portfolio waited for that thread for ever.
   * The calling thread now runs the task itself; an error of the task, raised once the thread runs,
   * is thrown again without running the task a second time.
   */
  @Test
  void solverStackRunsTheTaskInTheCallerWhenItsThreadCannotStart() {
    Thread caller = Thread.currentThread();
    int[] runs = new int[1];
    Thread[] ranIn = new Thread[1];
    IntSupplier task =
        () -> {
          runs[0]++;
          ranIn[0] = Thread.currentThread();
          return 7;
        };
    assertEquals(7, SolverStack.call(task, "solver", 1 << 20));
    assertEquals(1, runs[0]);
    assertNotSame(caller, ranIn[0]);
    SolverStack.failStartForTest = true;
    try {
      assertEquals(7, SolverStack.call(task, "solver", 1 << 20));
    } finally {
      SolverStack.failStartForTest = false;
    }
    assertEquals(2, runs[0]);
    assertSame(caller, ranIn[0]);
    int[] failing = new int[1];
    OutOfMemoryError thrown =
        assertThrows(
            OutOfMemoryError.class,
            () ->
                SolverStack.call(
                    () -> {
                      failing[0]++;
                      throw new OutOfMemoryError("in the task");
                    },
                    "solver",
                    1 << 20));
    assertEquals("in the task", thrown.getMessage());
    assertEquals(1, failing[0]);
  }

  private static long statistic(String out, String name) {
    Matcher m = Pattern.compile("%%%mzn-stat: " + name + "=(\\d+)").matcher(out);
    assertTrue(m.find(), out);
    return Long.parseLong(m.group(1));
  }

  // solves the model in a JVM of its own and returns what it printed
  private String run(String model, List<String> properties, List<String> options)
      throws IOException, InterruptedException {
    return FlatzincJvm.run(tmp, model, properties, options);
  }
}
