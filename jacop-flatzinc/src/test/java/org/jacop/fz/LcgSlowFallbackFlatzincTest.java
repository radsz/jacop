/*
 * LcgSlowFallbackFlatzincTest.java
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
import java.lang.reflect.Field;
import java.lang.reflect.RecordComponent;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.concurrent.TimeUnit;
import java.util.function.LongSupplier;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import org.jacop.jasat.lcg.LcgSolver;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Tests of LCG free search giving way to free search without learning (--free-config
 * lcg-slow-rate). The store must get back the clauses of the model, which under LCG went to the SAT
 * solver only, and free search must improve on the solutions printed before it.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class LcgSlowFallbackFlatzincTest {

  @TempDir Path tmp;

  private static final int N = 21;

  private static final Pattern COST = Pattern.compile("cost = (\\d+);");

  // a smallest set of vertices of a cycle of N with one in every three consecutive ones, N / 3, as
  // clauses
  private static String cover() {
    StringBuilder s = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    StringBuilder ones = new StringBuilder();
    for (int i = 1; i <= N; i++) {
      s.append("var bool: x").append(i).append(":: output_var;\n");
      xs.append(i == 1 ? "" : ",").append('x').append(i);
      ones.append(i == 1 ? "" : ",").append('1');
    }
    s.append("var 0..").append(N).append(": cost:: output_var:: is_defined_var;\n");
    for (int i = 1; i <= N; i++) {
      s.append("constraint bool_clause([x")
          .append(i)
          .append(",x")
          .append(i % N + 1)
          .append(",x")
          .append((i + 1) % N + 1)
          .append("],[]);\n");
    }
    s.append("constraint bool_lin_eq([").append(ones).append("],[").append(xs);
    s.append("],cost):: defines_var(cost);\nsolve minimize cost;\n");
    return s.toString();
  }

  @Test
  void optimumAfterGivingWayAtOnce() throws IOException {
    // without the MaxSAT local search, whose optimal first solution leaves LCG nothing to give way
    // on
    String out = run("lcg-slow-rate=1,lcg-slow-at=0,maxsat=0,fixed-first=0");
    // LCG gives way at its first test; only the core-guided probe's trimming of its first cores
    // can have made a few conflicts by then
    Matcher conflicts = Pattern.compile("lcgSlowConflicts=(\\d+)").matcher(out);
    assertTrue(conflicts.find(), out);
    assertTrue(Long.parseLong(conflicts.group(1)) < 10, out);
    checkOptimum(out);
  }

  // a Golomb ruler of 9 marks below 81, shortest 44: LCG finds solutions within a tenth of a
  // second, and proves the optimum alone in about 3 s, long after its speed check
  private static String golomb() {
    int n = 9;
    StringBuilder vars = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    StringBuilder ds = new StringBuilder();
    for (int i = 1; i <= n; i++) {
      vars.append("var 0..80: m").append(i).append(":: output_var;\n");
    }
    cons.append("constraint int_eq(m1,0);\n");
    for (int i = 1; i < n; i++) {
      cons.append("constraint int_lt(m").append(i).append(",m").append(i + 1).append(");\n");
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        String d = "d" + i + "_" + j;
        vars.append("var 1..80: ").append(d).append(";\n");
        cons.append("constraint int_lin_eq([1,-1,-1],[m")
            .append(j)
            .append(",m")
            .append(i)
            .append(',')
            .append(d)
            .append("],0);\n");
        ds.append(ds.length() == 0 ? "" : ",").append(d);
      }
    }
    cons.append("constraint jacop_alldiff([").append(ds).append("]);\n");
    cons.append("constraint int_lt(d1_2,d").append(n - 1).append('_').append(n).append(");\n");
    return vars + cons.toString() + "solve minimize m" + n + ";\n";
  }

  @Test
  void optimumProvedAcrossOptimisationSlices() throws IOException {
    // LCG gives way with a solution at its speed check, free search without learning runs in
    // slices of a store level the solver lends, and LCG gets the search back under the best cost.
    // The core-guided phase is off: a core found since the last speed check keeps a slow LCG, and
    // whether one falls between two checks depends on the timing.
    String out =
        run(
            golomb(),
            "lcg-slow-rate=1000000000,lcg-slow-at=0.01,lcg-slow-stall=0,maxsat=0,lcg-core=0,"
                + "lcg-cop-slices=1");
    Matcher slices = Pattern.compile("lcgCopSlices=(\\d+)").matcher(out);
    assertTrue(slices.find(), out);
    assertTrue(Long.parseLong(slices.group(1)) >= 1, out);
    List<Integer> costs = new ArrayList<>();
    Matcher m = Pattern.compile("m9 = (\\d+);").matcher(out);
    while (m.find()) {
      costs.add(Integer.parseInt(m.group(1)));
    }
    assertTrue(costs.size() > 1, out);
    for (int k = 1; k < costs.size(); k++) {
      assertTrue(costs.get(k) < costs.get(k - 1), out);
    }
    assertEquals(44, costs.get(costs.size() - 1), out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void solverThatGaveWayIsNotKept() {
    // free search keeps only the conflicts, deadline and clock of the LCG solver that gave way: the
    // solver, with its clauses and three literal maps per variable, held 2.35 million variables'
    // worth while the clauses were posted again (rcpsp-wet-diverse j90_48_4 -f out of 4 GB)
    // the running solver, and the early prober (dropped when search starts)
    Set<String> solvers = Set.of("lcg", "earlyProber");
    for (Field f : Solve.class.getDeclaredFields()) {
      if (LcgSolver.class.isAssignableFrom(f.getType())) {
        assertTrue(solvers.contains(f.getName()), f.toString());
      }
    }
    for (RecordComponent c : Solve.SlowLcg.class.getRecordComponents()) {
      assertTrue(c.getType().isPrimitive() || c.getType() == LongSupplier.class, c.toString());
    }
  }

  @Test
  void optimumAfterGivingWayToLocalSearchSolution() throws IOException {
    // local search prints a solution first, which LCG at its root, or free search without learning,
    // must improve on or prove optimal
    checkOptimum(run("lcg-slow-rate=1,lcg-slow-at=0,ls=0.5,ls-patience=0"));
  }

  private static final int REGULAR_N = 40;

  private static int weight(int i) {
    return 1 + i * 7 % 5;
  }

  // REGULAR_N variables 0..1 with no two consecutive zeros as a regular constraint, minimizing the
  // weighted ones. Under LCG the regular constraint becomes clauses and leaves the store, so free
  // search without learning must get it back, or it prints solutions with consecutive zeros.
  private static String noTwoZeros() {
    StringBuilder s = new StringBuilder();
    s.append("predicate jacop_regular(array[int] of var int: x, int: Q, int: S, ");
    s.append("array[int] of int: d, int: q0, set of int: F, int: min_index);\n");
    StringBuilder xs = new StringBuilder();
    StringBuilder weights = new StringBuilder();
    int total = 0;
    for (int i = 1; i <= REGULAR_N; i++) {
      s.append("var 0..1: x").append(i).append(":: output_var;\n");
      xs.append(i == 1 ? "" : ",").append('x').append(i);
      weights.append(i == 1 ? "" : ",").append(weight(i));
      total += weight(i);
    }
    s.append("var 0..").append(total).append(": cost:: output_var:: is_defined_var;\n");
    // state 1: the last value was 1 (or there is none yet), state 2: it was 0
    s.append("constraint jacop_regular([").append(xs).append("],2,2,[2,1,0,1],1,1..2,0);\n");
    s.append("constraint int_lin_eq([").append(weights).append(",-1],[").append(xs);
    s.append(",cost],0):: defines_var(cost);\nsolve minimize cost;\n");
    return s.toString();
  }

  // the optimum of noTwoZeros by dynamic programming over the last value
  private static int noTwoZerosOptimum() {
    int lastZero = 0;
    int lastOne = weight(1);
    for (int i = 2; i <= REGULAR_N; i++) {
      int zero = lastOne;
      int one = Math.min(lastZero, lastOne) + weight(i);
      lastZero = zero;
      lastOne = one;
    }
    return Math.min(lastZero, lastOne);
  }

  @Test
  void regularKeptAfterGivingWayAtOnce() throws IOException {
    String out = run(noTwoZeros(), "lcg-slow-rate=1,lcg-slow-at=0");
    assertTrue(out.contains("lcgSlowConflicts=0"), out);
    Pattern value = Pattern.compile("x(\\d+) = (\\d);");
    int cost = -1;
    for (String solution : out.split("----------")) {
      Matcher c = COST.matcher(solution);
      if (!c.find()) {
        continue;
      }
      int[] x = new int[REGULAR_N + 1];
      Matcher m = value.matcher(solution);
      while (m.find()) {
        x[Integer.parseInt(m.group(1))] = Integer.parseInt(m.group(2));
      }
      for (int i = 1; i < REGULAR_N; i++) {
        assertTrue(x[i] + x[i + 1] > 0, "x" + i + " and x" + (i + 1) + " are 0:\n" + out);
      }
      cost = Integer.parseInt(c.group(1));
    }
    assertEquals(noTwoZerosOptimum(), cost, out);
    assertTrue(out.contains("=========="), out);
  }

  @Test
  void slowLcgGoesOnWhileItMakesProgress() {
    long s = 1_000_000_000L;
    long none = Long.MIN_VALUE;
    int noCost = Integer.MAX_VALUE;
    // a bound raised inside the window keeps LCG, one raised before it does not
    assertTrue(Solve.stillProgressing(100 * s, 10 * s, 0.01, 95 * s, 500, 500));
    assertFalse(Solve.stillProgressing(100 * s, 10 * s, 0.01, 80 * s, 500, 500));
    // the best cost fell by 1 % of itself over the window (ma-path-finding), or by less
    // (unit-commitment improves by under 0.5 % in 30 s and gives way)
    assertTrue(Solve.stillProgressing(100 * s, 10 * s, 0.01, none, 500, 495));
    assertFalse(Solve.stillProgressing(100 * s, 10 * s, 0.01, none, 4_683_690, 4_661_990));
    // a maximised cost is negated: -500 to -505 is a gain of 1 %
    assertTrue(Solve.stillProgressing(100 * s, 10 * s, 0.01, none, -500, -505));
    // the first solution inside the window counts as progress, none at all does not
    assertTrue(Solve.stillProgressing(100 * s, 10 * s, 0.01, none, noCost, 700));
    assertFalse(Solve.stillProgressing(100 * s, 10 * s, 0.01, none, noCost, noCost));
  }

  @Test
  void slowLcgGoingDeepBetweenConflictsIsKept() {
    // cable_tree_wiring A073 (MiniZinc Challenge 2020): 809 conflicts, 477,188 decisions, 7
    // solutions and 23,956 learnt literals in 57.0 s at the check of a 600 s run
    assertTrue(new Solve.DeepDescents(100, 50, 200).holds(809, 477_188, 7, 23_956, 57.0));
    // warehouse olil4 (2026): 111 decisions per conflict, but learnt clauses of 10,539 literals
    assertFalse(new Solve.DeepDescents(100, 50, 200).holds(1_416, 157_320, 23, 14_924_176, 59.5));
    // rect-euler EU_combined (2026), which gains from the hand-over: 76 decisions per conflict
    assertFalse(new Solve.DeepDescents(100, 50, 200).holds(5_343, 406_301, 10, 160_290, 23.8));
    // unit-commitment L12 (2023): deep descents that end in solutions, not conflicts
    assertFalse(new Solve.DeepDescents(100, 50, 200).holds(126, 3_982_469, 1_074, 3_780, 23.8));
    // celar graph11 (2013): 405 decisions per conflict, but 127 conflicts/s
    assertFalse(new Solve.DeepDescents(100, 50, 200).holds(3_026, 1_226_000, 168, 90_780, 23.8));
    // no conflict yet; 0 turns the rule off
    assertFalse(new Solve.DeepDescents(100, 50, 200).holds(0, 100_000, 0, 0, 23.1));
    assertFalse(new Solve.DeepDescents(0, 50, 200).holds(809, 477_188, 7, 23_956, 57.0));
  }

  @Test
  void theWindowSeesSolutionsFoundBeforeTheFirstCheck() {
    long s = 1_000_000_000L;
    int noCost = Integer.MAX_VALUE;
    // the checks sample the best cost from the first one on: a cost improved from 4,100 to 3,900
    // at 20 s, and the check at 24 s, whose only sample was 3,900, saw no gain over its 12 s
    // window (celar graph11, MiniZinc Challenge 2013, gave way and ended at 13,387, not 3,080)
    List<long[]> improvements = List.of(new long[] {5 * s, noCost}, new long[] {20 * s, 4_100});
    long before = Solve.costAt(improvements, 12 * s, 3_900);
    assertEquals(4_100, before);
    assertTrue(Solve.stillProgressing(24 * s, 12 * s, 0.005, Long.MIN_VALUE, before, 3_900));
    assertFalse(Solve.stillProgressing(24 * s, 12 * s, 0.005, Long.MIN_VALUE, 3_900, 3_900));
    // the first solution inside the window
    assertEquals(noCost, Solve.costAt(improvements, 4 * s, 3_900));
    // nothing improved since the start of the window: the sampled cost
    assertEquals(3_900, Solve.costAt(improvements, 21 * s, 3_900));
    // a sample taken after the improvement inside the window was already the higher cost
    assertEquals(4_500, Solve.costAt(improvements, 12 * s, 4_500));
  }

  @Test
  void aBoundRaiseCountsOnlyWhenItClosesAShareOfTheGap() {
    // CVRPLIB X-n110-k13: the bound rose from 4 to 5 against a best cost of 59,211
    assertFalse(Solve.boundClosesGap(4, 5, 0.005, 59_211));
    assertTrue(Solve.boundClosesGap(4, 400, 0.005, 59_211));
    assertFalse(Solve.boundClosesGap(5, 5, 0.005, 59_211));
    // without a solution any raise counts
    assertTrue(Solve.boundClosesGap(4, 5, 0.005, Integer.MAX_VALUE));
  }

  @Test
  void slowRateGrowsWithLearntClauseLength() {
    // short learnt clauses keep lcg-slow-rate; ttppv circ20 learns about 400 literals a conflict,
    // so 530 conflicts/s counts as slow at 5 conflicts/s per literal (2000)
    assertEquals(300, Solve.slowRate(1000, 20_000, 300, 5), 1e-9);
    assertEquals(2000, Solve.slowRate(1000, 400_000, 300, 5), 1e-9);
    // off, and no conflicts yet
    assertEquals(300, Solve.slowRate(1000, 400_000, 300, 0), 1e-9);
    assertEquals(300, Solve.slowRate(0, 0, 300, 5), 1e-9);
  }

  @Test
  void slowLcgKeptWhenTheWindowCoversTheRun() throws IOException {
    // every check finds LCG slow (rate far above any solver), but the window is the whole time
    // limit and the first solution counts as progress until it is that old: LCG never gives way
    String out = run("lcg-slow-rate=1000000000,lcg-slow-at=0.01,lcg-slow-stall=1,lcg-slow-gain=0");
    assertTrue(!out.contains("lcgSlowConflicts="), out);
    checkOptimum(out);
  }

  @Test
  void optimumWhenLcgIsFastEnough() throws IOException {
    String out = run("lcg-slow-rate=0.001,lcg-slow-at=0.5");
    assertTrue(!out.contains("lcgSlowConflicts="), out);
    checkOptimum(out);
  }

  // a partition of 13 vertices into at most 3 classes minimising the sum of pseudo-random weights
  // of the pairs in one class, as the community-detection models of the MiniZinc Challenge, on
  // which LCG makes conflicts
  private static String pairCost() {
    int n = 13;
    StringBuilder s = new StringBuilder();
    StringBuilder cs = new StringBuilder();
    StringBuilder ws = new StringBuilder();
    StringBuilder vs = new StringBuilder();
    for (int i = 1; i <= n; i++) {
      s.append("var 1..3: x").append(i).append(":: output_var;\n");
    }
    long seed = 7;
    int lo = 0;
    int hi = 0;
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        seed = (seed * 1103515245 + 12345) & 0x7fffffff;
        int w = (int) (seed % 201) - 100;
        lo += Math.min(0, w);
        hi += Math.max(0, w);
        String b = "b" + i + "_" + j;
        s.append("var bool: ").append(b).append(";\nvar 0..1: v").append(b).append(";\n");
        cs.append("constraint int_eq_reif(x").append(i).append(",x").append(j).append(',');
        cs.append(b).append(");\nconstraint bool2int(").append(b).append(",v").append(b);
        cs.append(");\n");
        ws.append(w).append(',');
        vs.append('v').append(b).append(',');
      }
    }
    s.append("var ").append(lo).append("..").append(hi).append(": cost:: output_var;\n");
    s.append(cs);
    s.append("constraint int_lin_eq([").append(ws).append("-1],[").append(vs);
    s.append("cost],0);\nsolve minimize cost;\n");
    return s.toString();
  }

  private static int lastCost(String out) {
    Matcher m = Pattern.compile("cost = (-?\\d+);").matcher(out);
    int cost = Integer.MAX_VALUE;
    while (m.find()) {
      cost = Integer.parseInt(m.group(1));
    }
    return cost;
  }

  @Test
  void fastLcgGivesWayWhenLearningCutsLittle() throws IOException {
    // LCG is fast enough, but every search counts as weak learning (jump below 1000, any LBD) and
    // no window shows progress (a gain of the whole cost): it gives way at the first check with a
    // solution, and free search without learning proves the optimum
    String weak =
        "lcg-slow-rate=0.001,lcg-slow-literal=0,lcg-slow-at=0.05,lcg-slow-stall=0.01,"
            + "lcg-slow-gain=1,lcg-slow-bound-gain=1,lcg-opt-jump=1000,lcg-opt-lbd=0,maxsat=0,"
            + "lns=0,fixed-first=0";
    String handed = run(pairCost(), weak);
    String kept = run(pairCost(), weak + ",lcg-opt-probe=off");
    assertTrue(handed.contains("lcgWeak=true"), handed);
    assertTrue(!kept.contains("lcgSlowConflicts="), kept);
    // the optimum, which LCG alone proves in about 2 s
    assertTrue(handed.contains("=========="), handed);
    assertEquals(-798, lastCost(handed), handed);
  }

  @Test
  void weakLearningKeptWhenTheBoundNearlyClosedTheGap() {
    // MiniZinc Challenge 2025 hitori h14-1 (maximised, so negated) at the check of 600 s: the core
    // phase raised the bound from 1468 to 578 with 572 found, 99 % of the gap; kept, LCG proves 572
    assertTrue(Solve.closesShare(-1468, -578, -572, 0.95));
    // FBDk07: 15 to 103 with 130 found (77 %), proved by search without learning
    assertFalse(Solve.closesShare(15, 103, 130, 0.95));
    // hitori h20-2: 3568 to 1709 with 1590 found (94 %)
    assertFalse(Solve.closesShare(-3568, -1709, -1590, 0.95));
    // community-detection: no raise; no solution; a share above 1 turns it off
    assertFalse(Solve.closesShare(-10, -10, -6, 0.95));
    assertFalse(Solve.closesShare(-1468, -578, Integer.MAX_VALUE, 0.95));
    assertFalse(Solve.closesShare(-1468, -572, -572, 1.01));
  }

  @Test
  void satisfactionProbeTellsWeakLearning() {
    // costas-array 17: conflicts at depth 22 jump back 1.17 levels, LBD 11
    assertTrue(Solve.learningCutsLittle(430_606, 21.8, 1.169, 10.7, 1.3, 0.35));
    // Dominoes-table-45-286 (XCSP 2026): 1.38 levels is too long a jump, learning finds it in 60 s
    assertFalse(Solve.learningCutsLittle(1_844, 18.7, 1.377, 14.2, 1.3, 0.35));
    // nmseq 395: conflicts at depth 1
    assertTrue(Solve.learningCutsLittle(316, 1.0, 0.997, 1.0, 1.3, 0.35));
    // whirlpool d29 and PegSolitaire: long jumps, short clauses
    assertFalse(Solve.learningCutsLittle(7_288, 792.2, 19.8, 63.1, 1.3, 0.35));
    assertFalse(Solve.learningCutsLittle(42_078, 262.0, 12.3, 23.8, 1.3, 0.35));
    // short jumps but clauses far shorter than the depth: learning generalises
    assertFalse(Solve.learningCutsLittle(31_000, 90.8, 1.2, 23.5, 1.3, 0.35));
    // no conflict yet: nothing to tell
    assertFalse(Solve.learningCutsLittle(0, 0, 0, 0, 1.3, 0.35));
  }

  @Test
  void satisfactionSolvedAfterGivingWay() throws IOException {
    // lazy clause generation is under test: the model is not compiled to clauses
    ClausalOff.run(this::satisfactionSolvedAfterGivingWayBody);
  }

  private void satisfactionSolvedAfterGivingWayBody() throws IOException {
    // 40 queens (8 are solved before LCG starts); lcg-sat-at=0 gives way after LCG's root
    // propagation, and search without learning
    // must print a solution of the model
    int n = 40;
    StringBuilder s = new StringBuilder();
    for (int i = 1; i <= n; i++) {
      s.append("var 1..").append(n).append(": q").append(i).append(":: output_var;\n");
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        s.append("constraint int_ne(q").append(i).append(", q").append(j).append(");\n");
        // q_i - q_j != j - i and q_i - q_j != i - j
        for (int d : new int[] {j - i, i - j}) {
          s.append("constraint int_lin_ne([1, -1], [q")
              .append(i)
              .append(", q")
              .append(j)
              .append("], ")
              .append(d)
              .append(");\n");
        }
      }
    }
    s.append("solve satisfy;\n");
    String out = runSatisfaction(s.toString(), "lcg-sat-at=0");
    assertTrue(out.contains("lcgSlowUnsolved=true"), out);
    int[] q = new int[n + 1];
    for (int i = 1; i <= n; i++) {
      Matcher m = Pattern.compile("q" + i + " = (\\d+);").matcher(out);
      assertTrue(m.find(), out);
      q[i] = Integer.parseInt(m.group(1));
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        assertTrue(q[i] != q[j] && Math.abs(q[i] - q[j]) != j - i, out);
      }
    }
  }

  @Test
  void satisfactionSolvedInASliceWithoutLearning() throws IOException {
    // 40 queens with a clause that only the SAT solver holds under LCG: exactly one of q1 and q2 is
    // at most 20. The probe fires at its first conflicts (any jump counts as weak) and search
    // without learning gets a thousand times LCG's time, so it finds the solution in its slice,
    // where the clauses must be posted in the store
    int n = 40;
    StringBuilder s = new StringBuilder();
    for (int i = 1; i <= n; i++) {
      s.append("var 1..").append(n).append(": q").append(i).append(":: output_var;\n");
    }
    s.append("var bool: b1;\nvar bool: b2;\n");
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        s.append("constraint int_ne(q").append(i).append(", q").append(j).append(");\n");
        for (int d : new int[] {j - i, i - j}) {
          s.append("constraint int_lin_ne([1, -1], [q")
              .append(i)
              .append(", q")
              .append(j)
              .append("], ")
              .append(d)
              .append(");\n");
        }
      }
    }
    s.append("constraint int_le_reif(q1, 20, b1);\n");
    s.append("constraint int_le_reif(q2, 20, b2);\n");
    s.append("constraint bool_clause([b1, b2], []);\n");
    s.append("constraint bool_clause([], [b1, b2]);\n");
    s.append("solve satisfy;\n");
    String out =
        runSatisfaction(
            s.toString(),
            "lcg-sat-at=0.0001,lcg-sat-jump=1000,lcg-sat-lbd=0,lcg-sat-cp-share=1000");
    // LCG may find the solution before its first conflict, when the probe cannot fire yet
    assertFalse(out.contains("lcgSlowUnsolved"), out);
    int[] q = new int[n + 1];
    for (int i = 1; i <= n; i++) {
      Matcher m = Pattern.compile("q" + i + " = (\\d+);").matcher(out);
      assertTrue(m.find(), out);
      q[i] = Integer.parseInt(m.group(1));
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        assertTrue(q[i] != q[j] && Math.abs(q[i] - q[j]) != j - i, out);
      }
    }
    assertTrue(q[1] <= 20 != q[2] <= 20, out);
  }

  @Test
  void satisfactionProvedUnsatisfiableAcrossSlices() throws IOException {
    // lazy clause generation is under test: the model is not compiled to clauses
    ClausalOff.run(this::satisfactionProvedUnsatisfiableAcrossSlicesBody);
  }

  private void satisfactionProvedUnsatisfiableAcrossSlicesBody() throws IOException {
    // 9 pigeons in 8 holes, each difference a variable without 0, which presolve does not read as
    // an all-different: the proof needs search. Slices of 1 ms of search without learning
    // alternate with LCG from the first probe, and the answer must be unsatisfiable whichever of
    // them finishes
    int n = 9;
    StringBuilder decl = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    StringBuilder nonZero = new StringBuilder();
    for (int v = 2 - n; v <= n - 2; v++) {
      if (v != 0) {
        nonZero.append(nonZero.isEmpty() ? "" : ",").append(v);
      }
    }
    for (int i = 1; i <= n; i++) {
      decl.append("var 1..").append(n - 1).append(": p").append(i).append(":: output_var;\n");
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        String d = "d" + i + "_" + j;
        decl.append("var {").append(nonZero).append("}: ").append(d).append(";\n");
        cons.append("constraint int_lin_eq([1,-1,-1],[p").append(i).append(",p").append(j);
        cons.append(",").append(d).append("],0);\n");
      }
    }
    String out =
        runSatisfaction(
            decl.toString() + cons + "solve satisfy;\n",
            "lcg-sat-at=0.0001,lcg-sat-jump=1000,lcg-sat-lbd=0,lcg-sat-cp-share=0.0001");
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    assertFalse(out.contains("----------"), out);
    assertTrue(out.contains("lcgSatSlices="), out);
  }

  // n queens, the columns searched in input order, smallest row first
  private static String queensInputOrder(int n) {
    StringBuilder s = new StringBuilder();
    StringBuilder qs = new StringBuilder();
    for (int i = 1; i <= n; i++) {
      s.append("var 1..").append(n).append(": q").append(i).append(":: output_var;\n");
      qs.append(i == 1 ? "" : ",").append('q').append(i);
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        s.append("constraint int_ne(q").append(i).append(", q").append(j).append(");\n");
        for (int d : new int[] {j - i, i - j}) {
          s.append("constraint int_lin_ne([1, -1], [q")
              .append(i)
              .append(", q")
              .append(j)
              .append("], ")
              .append(d)
              .append(");\n");
        }
      }
    }
    s.append("solve :: int_search([").append(qs).append("], input_order, indomain_min, complete)");
    s.append(" satisfy;\n");
    return s.toString();
  }

  // 10 pigeons in 9 holes as in satisfactionProvedUnsatisfiableAcrossSlices, searched in input
  // order
  private static String pigeonsInputOrder() {
    int n = 10;
    StringBuilder decl = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    StringBuilder nonZero = new StringBuilder();
    StringBuilder ps = new StringBuilder();
    for (int v = 2 - n; v <= n - 2; v++) {
      if (v != 0) {
        nonZero.append(nonZero.isEmpty() ? "" : ",").append(v);
      }
    }
    for (int i = 1; i <= n; i++) {
      decl.append("var 1..").append(n - 1).append(": p").append(i).append(":: output_var;\n");
      ps.append(i == 1 ? "" : ",").append('p').append(i);
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        String d = "d" + i + "_" + j;
        decl.append("var {").append(nonZero).append("}: ").append(d).append(";\n");
        cons.append("constraint int_lin_eq([1,-1,-1],[p").append(i).append(",p").append(j);
        cons.append(",").append(d).append("],0);\n");
      }
    }
    return decl.toString()
        + cons
        + "solve :: int_search(["
        + ps
        + "], input_order, indomain_min, complete) satisfy;\n";
  }

  @Test
  void satisfactionWithoutAnnotationDropsTheDefaultSearchsTurns() throws IOException {
    // lazy clause generation is under test: the model is not compiled to clauses
    ClausalOff.run(this::satisfactionWithoutAnnotationDropsTheDefaultSearchsTurnsBody);
  }

  private void satisfactionWithoutAnnotationDropsTheDefaultSearchsTurnsBody() throws IOException {
    // under -f the turns of the search are dropped after 5 conflicts without a solution, those of
    // a search annotation and those of the default search of a satisfaction model without one: 119
    // XCSP CSPs at 90 s on two seeds decided 223 -> 230 with the drop (AlmostMagic-06-100,
    // ChainReaction-60-085, MagicSquare-sum-14, Primes-20-40-3-5 lost without it)
    String annotated = pigeonsInputOrder();
    String withAnnotation = runAnnotationDrop(annotated, "-f");
    assertTrue(withAnnotation.contains("=====UNSATISFIABLE====="), withAnnotation);
    assertTrue(withAnnotation.contains("lcgAnnotationDropped=1"), withAnnotation);
    String plain = annotated.substring(0, annotated.indexOf("solve ")) + "solve satisfy;\n";
    String without = runAnnotationDrop(plain, "-f");
    assertTrue(without.contains("=====UNSATISFIABLE====="), without);
    assertTrue(without.contains("lcgAnnotationDropped=1"), without);
  }

  private String runAnnotationDrop(String model, String mode) throws IOException {
    Path fzn = tmp.resolve("drop.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String[] args = {
      "--lcg",
      mode,
      "-s",
      "--search-statistics",
      "--lp",
      "off",
      "-t",
      "30000",
      "--free-config",
      "lcg-annotation-drop=5",
      fzn.toString()
    };
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
    }
    return out.toString(StandardCharsets.UTF_8);
  }

  private static void checkQueens(String out, int n) {
    int[] q = new int[n + 1];
    for (int i = 1; i <= n; i++) {
      Matcher m = Pattern.compile("q" + i + " = (\\d+);").matcher(out);
      assertTrue(m.find(), out);
      q[i] = Integer.parseInt(m.group(1));
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        assertTrue(q[i] != q[j] && Math.abs(q[i] - q[j]) != j - i, out);
      }
    }
  }

  @Test
  void fixedSatisfactionKeepsTheSearchWithoutLearning() throws IOException {
    // fixed search: the taste at its first decisions, kept whatever the positions (ratio -1), must
    // print a solution of the model from the search without learning, which runs on to the end
    String out = runFixed(queensInputOrder(20), "lcg-fixed-at=0.0001,lcg-fixed-ratio=-1");
    checkQueens(out, 20);
    assertTrue(out.contains("lcgFixedTaste=cp"), out);
  }

  @Test
  void fixedSatisfactionProvedUnsatisfiableWithoutLearning() throws IOException {
    // the search without learning kept explores the whole tree: unsatisfiable
    String out = runFixed(pigeonsInputOrder(), "lcg-fixed-at=0.0001,lcg-fixed-ratio=-1");
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    assertFalse(out.contains("----------"), out);
    assertTrue(out.contains("lcgFixedTaste=cp"), out);
  }

  @Test
  void statisticsCountTheSearchWithoutLearning() throws IOException {
    // the taste kept: nodes count LCG's decisions and the nodes of the search without learning,
    // and so must failures and peakDepth. They used to read LCG's alone (costas-array 19 at 600 s:
    // 35M nodes next to 55k failures and a depth of 13). The search without learning explores
    // the whole tree of 10 pigeons in 9 holes, about one failure for every two nodes
    String out = runFixed(pigeonsInputOrder(), "lcg-fixed-at=0.0001,lcg-fixed-ratio=-1");
    assertTrue(out.contains("lcgFixedTaste=cp"), out);
    long nodes = stat(out, "nodes");
    long failures = stat(out, "failures");
    long depth = stat(out, "peakDepth");
    assertTrue(nodes > 1000, out);
    assertTrue(failures * 3 > nodes, out);
    assertTrue(depth >= 8, out);
  }

  private static long stat(String out, String name) {
    Matcher m = Pattern.compile("%%%mzn-stat: " + name + "=(\\d+)").matcher(out);
    assertTrue(m.find(), out);
    return Long.parseLong(m.group(1));
  }

  @Test
  void fixedOptimisationTastesTheSearchWithoutLearning() throws IOException {
    // fixed search of an optimisation model before its first solution tastes the search without
    // learning as satisfaction does; kept, it proves the model has no solution, or finds and
    // proves the optimum
    String pigeons = pigeonsInputOrder().replace(" satisfy;", " minimize p1;");
    String out = runFixed(pigeons, "lcg-fixed-at=0.0001,lcg-fixed-ratio=-1");
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    assertTrue(out.contains("lcgFixedTaste=cp"), out);
    // with -a, as the MiniZinc Challenge runs optimisation: the improving solutions
    out = runFixed(pigeonOutside(), "lcg-fixed-at=0.0001,lcg-fixed-ratio=-1", "-a");
    assertTrue(out.contains("=========="), out);
    assertTrue(out.contains("lcgFixedTaste=cp"), out);
    assertTrue(out.contains("p1 = 10;"), out);
  }

  // the pigeons of pigeonsInputOrder, the first also allowed in a 10th hole, minimising the first
  // pigeon's hole: in input order every hole of the first pigeon below 10 leaves 9 pigeons in 8
  // holes, so the only solutions, at the optimum 10, come after them
  private static String pigeonOutside() {
    int n = 10;
    StringBuilder decl = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    StringBuilder nonZero = new StringBuilder();
    StringBuilder ps = new StringBuilder();
    for (int v = 1 - n; v <= n - 1; v++) {
      if (v != 0) {
        nonZero.append(nonZero.isEmpty() ? "" : ",").append(v);
      }
    }
    for (int i = 1; i <= n; i++) {
      decl.append("var 1..").append(i == 1 ? n : n - 1).append(": p").append(i);
      decl.append(":: output_var;\n");
      ps.append(i == 1 ? "" : ",").append('p').append(i);
    }
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        String d = "d" + i + "_" + j;
        decl.append("var {").append(nonZero).append("}: ").append(d).append(";\n");
        cons.append("constraint int_lin_eq([1,-1,-1],[p").append(i).append(",p").append(j);
        cons.append(",").append(d).append("],0);\n");
      }
    }
    return decl.toString()
        + cons
        + "solve :: int_search(["
        + ps
        + "], input_order, indomain_min, complete) minimize p1;\n";
  }

  @Test
  void fixedSatisfactionGoesOnWithLcgAfterTheTaste() throws IOException {
    // never kept: the search without learning stops after the taste and LCG, given back its
    // solver, proves the model unsatisfiable
    String out = runFixed(pigeonsInputOrder(), "lcg-fixed-at=0.0001,lcg-fixed-ratio=1e300");
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
    assertFalse(out.contains("----------"), out);
    assertTrue(out.contains("lcgFixedTaste=lcg"), out);
  }

  private String runFixed(String model, String config, String... extra) throws IOException {
    Path fzn = tmp.resolve("fixed.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String[] options = {
      "--lcg", "-s", "--search-statistics", "--lp", "off", "-t", "30000", "--free-config", config
    };
    List<String> args = new ArrayList<>(List.of(options));
    args.addAll(List.of(extra));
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

  private String runSatisfaction(String model, String config) throws IOException {
    Path fzn = tmp.resolve("sat.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String[] args = {
      "--lcg",
      "-f",
      "-s",
      "-v",
      "--lp",
      "off",
      "-t",
      "30000",
      "--free-config",
      config,
      fzn.toString()
    };
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
    }
    return out.toString(StandardCharsets.UTF_8);
  }

  private static void checkOptimum(String out) {
    List<Integer> costs = new ArrayList<>();
    Matcher m = COST.matcher(out);
    while (m.find()) {
      costs.add(Integer.parseInt(m.group(1)));
    }
    assertTrue(!costs.isEmpty(), out);
    for (int k = 1; k < costs.size(); k++) {
      assertTrue(costs.get(k) < costs.get(k - 1), out);
    }
    assertEquals(N / 3, costs.get(costs.size() - 1), out);
    assertTrue(out.contains("=========="), out);
  }

  private String run(String config) throws IOException {
    return run(cover(), config);
  }

  // Without the annotation's search before LCG (fixed-first), unless the config sets it: its
  // slice is a share of the time limit (50 ms of 10 s), and on a warm JVM it proved the optimum of
  // noTwoZeros in 49 ms (13,154 nodes), so LCG never ran and regularKeptAfterGivingWayAtOnce found
  // no lcgSlowConflicts (CI); cover() is decided by it on every run, which left the tests that
  // check LCG kept on it checking nothing.
  private String run(String model, String config) throws IOException {
    String freeConfig = config.contains("fixed-first") ? config : config + ",fixed-first=0";
    Path fzn = tmp.resolve("run.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String[] args = {
      // without the linear relaxation, whose rows of the clauses would enforce them
      "--lcg",
      "-f",
      "-a",
      "-s",
      "-v",
      "--lp",
      "off",
      "-t",
      "10000",
      "--free-config",
      freeConfig,
      fzn.toString()
    };
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    try (PrintStream capture = new PrintStream(out, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      new Fz2jacop().callMain(args);
    } finally {
      System.setOut(originalOut);
    }
    return out.toString(StandardCharsets.UTF_8);
  }

  // weighted tardiness of 11 jobs on one machine, smallest 49: LCG's first solution costs far more
  private static String tardiness() {
    int[] durations = {1, 3, 2, 6, 6, 3, 3, 5, 2, 5, 1};
    int[] lates = {19, 20, 5, 9, 16, 11, 22, 13, 11, 14, 15};
    int[] weights = {5, 3, 1, 1, 3, 4, 3, 4, 4, 5, 2};
    StringBuilder m = new StringBuilder();
    StringBuilder starts = new StringBuilder();
    StringBuilder ends = new StringBuilder();
    StringBuilder ones = new StringBuilder();
    StringBuilder coefficients = new StringBuilder();
    for (int i = 0; i < durations.length; i++) {
      m.append("var 0..80: s%d :: output_var;\nvar 0..86: t%d;\n".formatted(i, i));
      String sep = i == 0 ? "" : ",";
      starts.append(sep).append('s').append(i);
      ends.append(sep).append('t').append(i);
      ones.append(sep).append(durations[i]);
      coefficients.append(weights[i]).append(',');
    }
    m.append("var 0..10000: cost :: output_var;\n");
    m.append(
        "constraint jacop_cumulative([%s],[%s],[%s],1);\n"
            .formatted(starts, ones, "1,".repeat(durations.length - 1) + "1"));
    for (int i = 0; i < durations.length; i++) {
      m.append("constraint int_lin_le([1,-1],[s%d,t%d],%d);\n".formatted(i, i, lates[i]));
    }
    m.append("constraint int_lin_eq([%s-1],[%s,cost],0);\n".formatted(coefficients, ends));
    m.append("solve minimize cost;\n");
    return m.toString();
  }

  /**
   * The speed check of LCG free search stops a slow search without a solution from its own thread,
   * and the stop takes effect at LCG's next decision: LCG can print its first solution in between.
   * The slices of search without learning that follow such a stop then took that solution for one
   * of their own, and the first slice ended the whole search with it: a time-out with 271 after 0.5
   * s of 10 s instead of the optimum 49. The test hook makes the check stop LCG right as it prints
   * its first solution.
   */
  @Test
  void lcgSolutionAtTheUnsolvedStopKeepsTheSearchGoing() throws IOException {
    Solve.slowUnsolvedRaceForTest = true;
    String out;
    try {
      // a slice of search without learning too short to find a better solution
      out = run(tardiness(), "lcg-core=0,lcg-hopeless-rate=0,lcg-unsolved-cp-share=1e-6");
    } finally {
      Solve.slowUnsolvedRaceForTest = false;
    }
    List<Integer> costs = new ArrayList<>();
    Matcher m = COST.matcher(out);
    while (m.find()) {
      costs.add(Integer.parseInt(m.group(1)));
    }
    assertFalse(costs.isEmpty(), out);
    for (int k = 1; k < costs.size(); k++) {
      assertTrue(costs.get(k) < costs.get(k - 1), out);
    }
    assertEquals(49, costs.get(costs.size() - 1), out);
    assertTrue(out.contains("=========="), out);
  }

  /**
   * Under the virtual clock (-Djacop.virtualClock=true) a run repeats whatever the load: the slices
   * of free search without learning that alternate with a slow LCG search (lcg-cop-slices) ended on
   * a wall-clock deadline of their own length as well, which fired before their budget of
   * propagations when propagation ran slower than the virtual rate. Runs with the same flags then
   * took 3 or 4 slices and 204k to 295k propagations. With a rate no slice reaches, the first slice
   * must run until it proves the optimum, and two runs must make the same search.
   */
  @Test
  void virtualClockSlicesRepeat() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("tardiness.fzn");
    Files.writeString(fzn, tardiness(), StandardCharsets.UTF_8);
    String first = runVirtualClock(fzn);
    String second = runVirtualClock(fzn);
    assertTrue(first.contains("=========="), first);
    assertEquals(49, lastCost(first), first);
    assertTrue(first.contains("%%%mzn-stat: lcgCopSlices=1\n"), first);
    assertEquals(searchCounts(first), searchCounts(second), first + second);
  }

  private String runVirtualClock(Path fzn) throws IOException, InterruptedException {
    return runInJvm(
        List.of("-Djacop.virtualClock=true", "-Djacop.virtualClock.propagationsPerMs=1000000000"),
        List.of(
            "org.jacop.fz.Fz2jacop",
            "--lcg",
            "on",
            "-f",
            "-s",
            "--search-statistics",
            "-t",
            "1000",
            "--free-config",
            "lcg-slow-at=0.01,lcg-hopeless-rate=0,lcg-slow-rate=1e9,lcg-slow-unsolved=0,"
                + "lcg-slow-gain=1e9,lcg-slow-bound-gain=1e9,lcg-slow-stall=0.00001,"
                + "lcg-slow-depth=1e12,lcg-core=0,lcg-cop-slices=1",
            fzn.toString()));
  }

  // runs a main class in a JVM of its own, which reads the virtual clock's properties at its start
  private static String runInJvm(List<String> properties, List<String> command)
      throws IOException, InterruptedException {
    Path java = Path.of(System.getProperty("java.home"), "bin", "java");
    List<String> line = new ArrayList<>();
    line.add(java.toString());
    line.addAll(properties);
    line.add("-cp");
    line.add(System.getProperty("java.class.path"));
    line.addAll(command);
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

  // the counts of the search, which do not depend on the time it took
  private static List<String> searchCounts(String out) {
    List<String> counts = new ArrayList<>();
    Matcher m =
        Pattern.compile("%%%mzn-stat: (nodes|propagations|failures|lcgCopSlices)=\\d+")
            .matcher(out);
    while (m.find()) {
      counts.add(m.group());
    }
    return counts;
  }

  /**
   * Under the virtual clock root probing of LCG free search took its share of the time left on the
   * wall clock, which depends on how long reading the model took: runs with the same flags probed
   * for different budgets (2021 mapping mesh_star_mpeg: 54 to 66 probes) and then searched
   * differently. A run that started a second later must probe as far.
   */
  @Test
  void virtualClockProbingIgnoresTheTimeTheModelTookToRead()
      throws IOException, InterruptedException {
    Path fzn = tmp.resolve("sat.fzn");
    Files.writeString(fzn, randomMaxSat(60, 150, 5), StandardCharsets.UTF_8);
    List<String> properties =
        List.of(
            "-Djacop.virtualClock=true",
            "-Djacop.lcg.workPerMs=100",
            "-Djacop.lcg.probe.only=true");
    Pattern probes = Pattern.compile("%%%mzn-stat: lcgProbeProbes=(\\d+)");
    List<String> counts = new ArrayList<>();
    for (String earlier : List.of("0", "1000")) {
      String out =
          runInJvm(
              properties,
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "--lcg",
                  "on",
                  "-f",
                  "-s",
                  "-t",
                  "2000",
                  "--free-config",
                  "maxsat=0",
                  fzn.toString()));
      Matcher m = probes.matcher(out);
      assertTrue(m.find(), out);
      counts.add(m.group());
    }
    assertEquals(counts.get(0), counts.get(1));
  }

  /**
   * Under the virtual clock the bound of the objective's blocks (ObjectiveBlockBound) gave its
   * blocks a share of the time limit on the wall clock: under load the first block's solver took
   * the whole budget and the second was left out, so that one run in five of a 60-variable MaxSAT
   * model at -t 2000 started from the bound 0 instead of 6 and searched differently. A wall-clock
   * budget of a millisecond, which the first block always overruns, must not change the bound.
   */
  @Test
  void virtualClockBlockBoundIgnoresTheWallClock() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("blocks.fzn");
    Files.writeString(fzn, randomMaxSat(60, 150, 5), StandardCharsets.UTF_8);
    List<String> bounds = new ArrayList<>();
    for (String ms : List.of("5000", "1")) {
      String out =
          runInJvm(
              List.of(
                  "-Djacop.virtualClock=true",
                  "-Djacop.lcg.workPerMs=1000000000",
                  "-Dorg.jacop.fz.blockBound.ms=" + ms),
              List.of(
                  "org.jacop.fz.Fz2jacop",
                  "--lcg",
                  "on",
                  "-f",
                  "-s",
                  "--search-statistics",
                  "-t",
                  "2000",
                  fzn.toString()));
      Matcher m = Pattern.compile("%%%mzn-stat: objectiveBound=(\\d+)").matcher(out);
      assertTrue(m.find(), out);
      bounds.add(m.group(1));
    }
    assertTrue(Integer.parseInt(bounds.get(0)) > 0, bounds.toString());
    assertEquals(bounds.get(0), bounds.get(1));
  }

  /**
   * Under the virtual clock MaxSAT local search before LCG free search ran for a share of the wall
   * time left and stopped on the wall clock: this model at -t 2000 made 758,368 flips in one run
   * and 186,016 in a run that started a second later (on another 60-variable model the search after
   * it differed too, 139 against 3,014 nodes). It must make the same flips whenever it starts.
   */
  @Test
  void virtualClockMaxSatLocalSearchCountsFlips() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("maxsat.fzn");
    Files.writeString(fzn, randomMaxSat(60, 150, 5), StandardCharsets.UTF_8);
    List<List<String>> counts = new ArrayList<>();
    for (String earlier : List.of("0", "1000")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true", "-Dorg.jacop.fz.blockBound=false"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "--lcg",
                  "on",
                  "-f",
                  "-s",
                  "--search-statistics",
                  "-t",
                  "2000",
                  fzn.toString()));
      List<String> c = searchCounts(out);
      Matcher m = Pattern.compile("%%%mzn-stat: maxsatFlips=\\d+").matcher(out);
      assertTrue(m.find(), out);
      c.add(m.group());
      counts.add(c);
    }
    assertEquals(counts.get(0), counts.get(1));
  }

  /**
   * Under the virtual clock the search counts its work only and gets the whole time-out whenever it
   * starts, but building the model and the steps at the root stopped at the time-out on the wall
   * clock: on a loaded machine celar graph11 and work-task-variation at -t 10000 built for 10 to 14
   * s and ended as time-outs without a search. The set-up has the time the watchdog waits, so a run
   * that started after its time-out had passed must search as one that did not.
   */
  @Test
  void virtualClockSetUpOutlastsTheTimeOut() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("late.fzn");
    Files.writeString(fzn, randomMaxSat(60, 150, 5), StandardCharsets.UTF_8);
    List<List<String>> counts = new ArrayList<>();
    for (String earlier : List.of("0", "3000")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "--lcg",
                  "on",
                  "-f",
                  "-s",
                  "--search-statistics",
                  "-t",
                  "2000",
                  fzn.toString()));
      assertTrue(out.contains("=========="), out);
      counts.add(searchCounts(out));
    }
    assertEquals(counts.get(0), counts.get(1));
  }

  /**
   * Under the virtual clock the tabu search of a functional model ran for a share of the wall time
   * left and stopped on the wall clock: on a low autocorrelation sequence of length 30 at -t 2000
   * it made 3,888 steps in one run, 13,872 in the next, and none in a run that started 1.5 s later,
   * whose search then found other solutions. It must make the same steps whenever it starts.
   */
  @Test
  void virtualClockTabuSearchCountsMoves() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("labs.fzn");
    Files.writeString(fzn, FunctionalTabuFlatzincTest.sequenceModel(30), StandardCharsets.UTF_8);
    List<List<String>> counts = new ArrayList<>();
    for (String earlier : List.of("0", "1500")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "--lcg",
                  "on",
                  "-f",
                  "-s",
                  "--search-statistics",
                  "-t",
                  "2000",
                  fzn.toString()));
      List<String> c = searchCounts(out);
      Matcher m = Pattern.compile("%%%mzn-stat: tabuSteps=(\\d+)").matcher(out);
      assertTrue(m.find(), out);
      assertTrue(Long.parseLong(m.group(1)) > 0, out);
      c.add(m.group());
      counts.add(c);
    }
    assertEquals(counts.get(0), counts.get(1));
  }

  /**
   * Under the virtual clock local search before free search took its share of the wall time left
   * and stopped and lost patience on the wall clock: a random RCPSP of 60 tasks at -t 2000 made 42
   * evaluations in one run and none in a run that started 1.5 s later, whose search then differed.
   * Here local search of a 60-variable MaxSAT model (ls=0.2) must make the same steps whenever it
   * starts.
   */
  @Test
  void virtualClockLocalSearchCountsWork() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("ls.fzn");
    Files.writeString(fzn, randomMaxSat(60, 150, 5), StandardCharsets.UTF_8);
    List<List<String>> counts = new ArrayList<>();
    for (String earlier : List.of("0", "1500")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true", "-Dorg.jacop.fz.blockBound=false"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "--lcg",
                  "on",
                  "-f",
                  "-s",
                  "--search-statistics",
                  "-t",
                  "2000",
                  "--free-config",
                  "ls=0.2,maxsat=0",
                  fzn.toString()));
      List<String> c = searchCounts(out);
      Matcher m = Pattern.compile("%%%mzn-stat: lsSteps=(\\d+)").matcher(out);
      assertTrue(m.find(), out);
      c.add(m.group());
      counts.add(c);
    }
    assertEquals(counts.get(0), counts.get(1));
  }

  /**
   * Under the virtual clock the project scheduling heuristic of -f took its share of the wall time
   * left and stopped on the wall clock: rcpsp 13 (MiniZinc Challenge 2013) at -t 4000 made 11,165
   * schedules in one run and 2 in a run that started 3.5 s later, which printed 85 instead of 78
   * first. It must make the same schedules whenever it starts.
   */
  @Test
  void virtualClockProjectScheduleCountsTasks() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("rcpsp.fzn");
    Files.writeString(fzn, randomProject(20, 2), StandardCharsets.UTF_8);
    List<String> schedules = new ArrayList<>();
    for (String earlier : List.of("0", "1500")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "-f",
                  "-s",
                  "--search-statistics",
                  "-t",
                  "2000",
                  fzn.toString()));
      Matcher m = Pattern.compile("%%%mzn-stat: sgsSchedules=(\\d+)").matcher(out);
      assertTrue(m.find(), out);
      assertTrue(Long.parseLong(m.group(1)) > 100, out);
      schedules.add(m.group());
    }
    assertEquals(schedules.get(0), schedules.get(1));
  }

  // n tasks on two cumulative resources of capacity 6 with random precedences, minimising the
  // makespan
  private static String randomProject(int n, long seed) {
    java.util.Random r = new java.util.Random(seed);
    StringBuilder fzn = new StringBuilder();
    StringBuilder starts = new StringBuilder();
    int[] d = new int[n];
    for (int i = 0; i < n; i++) {
      d[i] = 1 + r.nextInt(10);
      fzn.append("var 0..").append(6 * n).append(": s").append(i).append(" :: output_var;\n");
      starts.append(i == 0 ? "" : ",").append('s').append(i);
    }
    fzn.append("var 0..").append(6 * n + 10).append(": m :: output_var;\n");
    for (int k = 0; k < 2; k++) {
      StringBuilder ds = new StringBuilder();
      StringBuilder rs = new StringBuilder();
      for (int i = 0; i < n; i++) {
        ds.append(i == 0 ? "" : ",").append(d[i]);
        rs.append(i == 0 ? "" : ",").append(1 + r.nextInt(4));
      }
      fzn.append("constraint jacop_cumulative([%s],[%s],[%s],6);\n".formatted(starts, ds, rs));
    }
    for (int i = 0; i < n; i++) {
      for (int p = 0; p < 2; p++) {
        if (i > 0 && r.nextDouble() < 0.6) {
          int j = r.nextInt(i);
          fzn.append("constraint int_lin_le([1,-1],[s%d,s%d],%d);\n".formatted(j, i, -d[j]));
        }
      }
      fzn.append("constraint int_lin_le([1,-1],[s%d,m],%d);\n".formatted(i, -d[i]));
    }
    return fzn.append("solve minimize m;\n").toString();
  }

  /**
   * Under the virtual clock the searches of the side components (--components) took their budget,
   * jacop.components.budget (2000 ms), on the wall clock: 29 queens beside a two-variable objective
   * at -t 5000 were solved in 1.1 s in one run and timed out in a run on a loaded processor, which
   * then printed other queens. Here the budget is 1 ms, which the search of 8 queens takes on the
   * wall clock but not in propagations: both runs must solve them, and print the same.
   */
  @Test
  void virtualClockComponentsCountPropagations() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("components.fzn");
    Files.writeString(fzn, queensBesideObjective(8), StandardCharsets.UTF_8);
    List<String> outs = new ArrayList<>();
    for (String earlier : List.of("0", "1500")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true", "-Djacop.components.budget=1"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "-s",
                  "--search-statistics",
                  "-t",
                  "2000",
                  fzn.toString()));
      assertTrue(out.contains("%%%mzn-stat: componentsSolved=1"), out);
      Matcher m = Pattern.compile("(?m)^q\\d+ = \\d+;$").matcher(out);
      StringBuilder queens = new StringBuilder();
      while (m.find()) {
        queens.append(m.group()).append('\n');
      }
      outs.add(queens.toString());
    }
    assertEquals(outs.get(0), outs.get(1));
  }

  // n queens, a component of their own, beside an objective over two other variables
  private static String queensBesideObjective(int n) {
    StringBuilder fzn = new StringBuilder();
    for (int i = 1; i <= n; i++) {
      fzn.append("var 1..").append(n).append(": q").append(i).append(" :: output_var;\n");
    }
    fzn.append("var 0..10: x :: output_var;\nvar 0..3: y :: output_var;\n");
    for (int i = 1; i <= n; i++) {
      for (int j = i + 1; j <= n; j++) {
        fzn.append("constraint int_ne(q%d,q%d);\n".formatted(i, j));
        fzn.append("constraint int_lin_ne([1,-1],[q%d,q%d],%d);\n".formatted(i, j, j - i));
        fzn.append("constraint int_lin_ne([1,-1],[q%d,q%d],%d);\n".formatted(i, j, i - j));
      }
    }
    return fzn.append("constraint int_lin_le([-1,-1],[x,y],-5);\nsolve minimize x;\n").toString();
  }

  /**
   * Under the virtual clock bin completion before free search took its share of the wall time left
   * and stopped on the wall clock: 20 triplets at -t 5000 were packed at the bound in a run alone
   * and not in a run that started 4.5 s later, which printed other bins. Here 25 triplets must be
   * packed, in the same nodes, also when reading the model took the whole time-out.
   */
  @Test
  void virtualClockBinCompletionCountsNodes() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("triplets.fzn");
    Files.writeString(fzn, triplets(25, 1), StandardCharsets.UTF_8);
    List<String> nodes = new ArrayList<>();
    for (String earlier : List.of("0", "5000")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "-f",
                  "-s",
                  "--search-statistics",
                  "-t",
                  "5000",
                  fzn.toString()));
      assertTrue(out.contains("%%%mzn-stat: binCompletionFound=true"), out);
      Matcher m = Pattern.compile("%%%mzn-stat: binCompletionNodes=\\d+").matcher(out);
      assertTrue(m.find(), out);
      nodes.add(m.group());
    }
    assertEquals(nodes.get(0), nodes.get(1));
  }

  // t random triplets of items that fill a bin of 1000 each, shuffled, in a bin packing that
  // minimises the bins used, flattened as MiniZinc flattens bin[i] <= bins
  private static String triplets(int t, long seed) {
    java.util.Random r = new java.util.Random(seed);
    List<Integer> sizes = new ArrayList<>();
    for (int k = 0; k < t; k++) {
      int a;
      int b;
      int c;
      do {
        a = 250 + r.nextInt(250);
        b = 250 + r.nextInt(250);
        c = 1000 - a - b;
      } while (c < 250 || c > 499);
      sizes.addAll(List.of(a, b, c));
    }
    java.util.Collections.shuffle(sizes, r);
    int m = t + 2;
    StringBuilder fzn = new StringBuilder("var %d..%d: bins :: output_var;\n".formatted(t, m));
    StringBuilder xs = new StringBuilder();
    StringBuilder ls = new StringBuilder();
    StringBuilder ws = new StringBuilder();
    for (int b = 1; b <= m; b++) {
      fzn.append("var 0..1000: l").append(b).append(";\n");
      ls.append(b == 1 ? "" : ",").append('l').append(b);
    }
    for (int i = 0; i < sizes.size(); i++) {
      fzn.append("var 1..").append(m).append(": x").append(i).append(" :: output_var;\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
      ws.append(i == 0 ? "" : ",").append(sizes.get(i));
    }
    for (int b = 2; b <= m; b++) {
      fzn.append("var bool: e").append(b).append(";\nvar bool: a").append(b).append(";\n");
    }
    fzn.append("constraint jacop_bin_packing([%s],[%s],[%s],1);\n".formatted(xs, ls, ws));
    for (int i = 0; i < sizes.size(); i++) {
      fzn.append("constraint int_lin_le([1,-1],[x").append(i).append(",bins],0);\n");
    }
    for (int b = 2; b <= m; b++) {
      fzn.append("constraint bool_clause([e%d,a%d],[]);\n".formatted(b, b));
      fzn.append("constraint int_eq_imp(l%d,0,e%d);\n".formatted(b, b));
      fzn.append("constraint int_le_imp(%d,bins,a%d);\n".formatted(b, b));
    }
    return fzn.append("solve minimize bins;\n").toString();
  }

  /**
   * Under the virtual clock the dominance nogoods of fixed search stopped at the time-out left on
   * the wall clock: harmony canon (MiniZinc Challenge 2024) at -t 5000 checked 441 pairs in a run
   * alone and none in a run that started 1.5 s later on a loaded processor. Here a cover model must
   * get the same nogoods also when reading it took the whole time-out.
   */
  @Test
  void virtualClockDominanceCountsWork() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("cover.fzn");
    Files.writeString(
        fzn,
        """
        var 0..5: x0 :: output_var;
        var 0..4: x1 :: output_var;
        var 0..6: x2 :: output_var;
        var 0..3: x3 :: output_var;
        var 0..5: x4 :: output_var;
        var 0..4: x5 :: output_var;
        var 0..1000: cost :: output_var;
        constraint int_lin_le([-1,-1,-1,-1,-1,-1],[x0,x1,x2,x3,x4,x5],-12);
        constraint int_lin_le([1,1],[x0,x3],5);
        constraint int_lin_le([1,1],[x2,x4],7);
        constraint int_lin_eq([3,1,4,2,5,1,-1],[x0,x1,x2,x3,x4,x5,cost],0);
        solve :: int_search([x0,x1,x2,x3,x4,x5],input_order,indomain_max,complete) minimize cost;
        """,
        StandardCharsets.UTF_8);
    List<String> nogoods = new ArrayList<>();
    for (String earlier : List.of("0", "5000")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "-s",
                  "--search-statistics",
                  "-t",
                  "5000",
                  fzn.toString()));
      assertTrue(out.contains("%%%mzn-stat: dominanceComplete=true"), out);
      Matcher m = Pattern.compile("%%%mzn-stat: dominanceNogoods=(\\d+)").matcher(out);
      assertTrue(m.find(), out);
      assertTrue(Long.parseLong(m.group(1)) > 0, out);
      nogoods.add(m.group());
    }
    assertEquals(nogoods.get(0), nogoods.get(1));
  }

  // clauses of three literals over n Boolean variables, minimising how many are true
  private static String randomMaxSat(int n, int clauses, long seed) {
    java.util.Random r = new java.util.Random(seed);
    StringBuilder vars = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    StringBuilder ones = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      vars.append("var bool: x").append(i).append(" :: output_var;\n");
      ones.append(i == 0 ? "" : ",").append('1');
      xs.append(i == 0 ? "" : ",").append('x').append(i);
    }
    for (int k = 0; k < clauses; k++) {
      List<String> pos = new ArrayList<>();
      List<String> neg = new ArrayList<>();
      Set<Integer> picked = new java.util.TreeSet<>();
      while (picked.size() < 3) {
        picked.add(r.nextInt(n));
      }
      for (int v : picked) {
        (r.nextBoolean() ? pos : neg).add("x" + v);
      }
      cons.append(
          "constraint bool_clause([%s],[%s]);\n"
              .formatted(String.join(",", pos), String.join(",", neg)));
    }
    vars.append("var 0..").append(n).append(": cost :: output_var;\n");
    cons.append(
        "constraint bool_lin_eq([%s],[%s],cost);\nsolve minimize cost;\n".formatted(ones, xs));
    return vars.toString() + cons;
  }

  /**
   * Under the virtual clock the sweeps of the cost function network bound stopped at
   * org.jacop.cfn.rootMs on the wall clock: a random network of 600 tables over 30 values made 3
   * sweeps at rootMs 50 in a run alone and none in a run on a loaded processor, which then started
   * from another root bound. Here the time of the sweeps counts their work, at a rate so high that
   * one millisecond lets them run until they stop raising the bound, in two runs alike.
   */
  @Test
  void virtualClockCostNetworkSweepsCountWork() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("wcsp.fzn");
    Files.writeString(fzn, randomCostNetwork(30, 20, 200, 3), StandardCharsets.UTF_8);
    List<String> sweeps = new ArrayList<>();
    for (String earlier : List.of("0", "5000")) {
      String out =
          runInJvm(
              List.of(
                  "-Djacop.virtualClock=true",
                  "-Djacop.virtualClock.cfnWorkPerMs=1000000000000",
                  "-Dorg.jacop.cfn.rootMs=1"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "-s",
                  "--search-statistics",
                  "-t",
                  "1000",
                  fzn.toString()));
      Matcher m = Pattern.compile("%%%mzn-stat: cfnSweeps=(\\d+)").matcher(out);
      assertTrue(m.find(), out);
      assertTrue(Integer.parseInt(m.group(1)) > 10, out);
      sweeps.add(m.group());
    }
    assertEquals(sweeps.get(0), sweeps.get(1));
  }

  // a random binary cost function network: n variables over d values, m tables (x, y, cost) and
  // the sum of the costs minimised
  private static String randomCostNetwork(int n, int d, int m, long seed) {
    java.util.Random r = new java.util.Random(seed);
    StringBuilder vars = new StringBuilder();
    StringBuilder cons = new StringBuilder();
    StringBuilder ones = new StringBuilder();
    StringBuilder ts = new StringBuilder();
    for (int i = 0; i < n; i++) {
      vars.append("var 0..").append(d - 1).append(": x").append(i).append(" :: output_var;\n");
    }
    Set<Long> pairs = new java.util.TreeSet<>();
    while (pairs.size() < m) {
      int i = r.nextInt(n);
      int j = r.nextInt(n);
      if (i < j) {
        pairs.add((long) i * n + j);
      }
    }
    int k = 0;
    for (long pair : pairs) {
      vars.append("var 0..99: t").append(k).append(" :: var_is_introduced;\n");
      StringBuilder tuples = new StringBuilder();
      for (int a = 0; a < d; a++) {
        for (int b = 0; b < d; b++) {
          tuples.append(tuples.isEmpty() ? "" : ",").append(a).append(',').append(b);
          tuples.append(',').append(r.nextInt(100));
        }
      }
      cons.append(
          "constraint jacop_table_int([x%d,x%d,t%d],[%s]);\n"
              .formatted(pair / n, pair % n, k, tuples));
      ones.append(k == 0 ? "" : ",").append('1');
      ts.append(k == 0 ? "" : ",").append('t').append(k);
      k++;
    }
    vars.append("var 0..").append(100 * m).append(": obj :: output_var;\n");
    cons.append(
        "constraint int_lin_eq([%s,-1],[%s,obj],0);\nsolve minimize obj;\n".formatted(ones, ts));
    return vars.toString() + cons;
  }

  /**
   * Under the virtual clock the time budgets of the linear relaxation (the extra rounds of root
   * cuts, the root solves of the sparse simplex, the shares of the restart solves and of the trial
   * of extra rows) ran on the wall clock: a multi-dimensional knapsack of 300 items made 6 rounds
   * of cuts at cutExtraSeconds 0.000001 and 10 at the default 1 s. Here they count the work of the
   * simplex, at a rate so high that a microsecond lets the solves and the rounds go on as far as a
   * second does.
   */
  @Test
  void virtualClockLinearRelaxationCountsWork() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("knapsack.fzn");
    Files.writeString(fzn, randomKnapsack(300, 60, 3, 2), StandardCharsets.UTF_8);
    List<String> cuts = new ArrayList<>();
    for (String extra : List.of("0.000001", "1")) {
      String out =
          runInJvm(
              List.of(
                  "-Djacop.virtualClock=true",
                  "-Djacop.virtualClock.lpWorkPerMs=1000000000000",
                  "-Dorg.jacop.lp.sparseRows=1",
                  "-Dorg.jacop.lp.sparseRootSeconds=" + extra,
                  "-Dorg.jacop.lp.cutExtraSeconds=" + extra),
              List.of(
                  LateStart.class.getName(),
                  "0",
                  "-s",
                  "-f",
                  "--search-statistics",
                  "-t",
                  "3000",
                  fzn.toString()));
      Matcher m = Pattern.compile("%%%mzn-stat: lpCutBound=.*").matcher(out);
      assertTrue(m.find(), out);
      Matcher r = Pattern.compile("%%%mzn-stat: lpRootBound=.*").matcher(out);
      assertTrue(r.find(), out);
      cuts.add(m.group() + " " + r.group() + " " + searchCounts(out));
    }
    assertEquals(cuts.get(0), cuts.get(1));
  }

  // a multi-dimensional knapsack: n items of 0..u, m rows each filled to a third, the profit
  // maximised
  private static String randomKnapsack(int n, int m, int u, long seed) {
    java.util.Random r = new java.util.Random(seed);
    StringBuilder fzn = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int i = 0; i < n; i++) {
      fzn.append("var 0..").append(u).append(": x").append(i).append(" :: output_var;\n");
      xs.append(i == 0 ? "" : ",").append('x').append(i);
    }
    StringBuilder cons = new StringBuilder();
    for (int k = 0; k < m; k++) {
      StringBuilder w = new StringBuilder();
      int sum = 0;
      for (int i = 0; i < n; i++) {
        int wi = 1 + r.nextInt(100);
        sum += wi;
        w.append(i == 0 ? "" : ",").append(wi);
      }
      cons.append("constraint int_lin_le([%s],[%s],%d);\n".formatted(w, xs, sum * u / 3));
    }
    StringBuilder p = new StringBuilder();
    int total = 0;
    for (int i = 0; i < n; i++) {
      int pi = 10 + r.nextInt(191);
      total += pi;
      p.append(i == 0 ? "" : ",").append(pi);
    }
    fzn.append("var 0..").append(total * u).append(": obj :: output_var;\n");
    fzn.append(cons);
    fzn.append("constraint int_lin_eq([%s,-1],[%s,obj],0);\n".formatted(p, xs));
    return fzn.append("solve maximize obj;\n").toString();
  }

  /**
   * Runs a model as Fz2jacop does, in a JVM of its own, as if reading it had taken longer: the
   * first argument is the milliseconds by which the run started earlier, the others are the options
   * and the model.
   */
  static final class LateStart {
    private LateStart() {}

    public static void main(String[] args) throws IOException, ParseException {
      org.jacop.core.Store.setSeed(0);
      String[] rest = java.util.Arrays.copyOfRange(args, 1, args.length);
      Options opt = new Options(rest);
      opt.startedEarlier(Long.parseLong(args[0]));
      try (java.io.InputStream in = Files.newInputStream(Path.of(rest[rest.length - 1]))) {
        Parser parser = new Parser(in);
        parser.setOptions(opt);
        parser.model();
      }
      System.out.flush();
      Runtime.getRuntime().halt(0);
    }
  }

  /**
   * Under the virtual clock the sampling dives of a float cost started once the wall time left
   * reached 90 % of the time-out, and a batch of dives stopped after the wall time of the run of
   * branch and bound before it: ex2_1_1 made 66,937 and 66,022 dives in two runs with the same
   * flags. Both now count the work of the search, so a run that starts 5 s later makes the same
   * dives and the same search.
   */
  @Test
  void virtualClockFloatDivesCountWork() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("ex2_1_1.fzn");
    try (java.io.InputStream in = getClass().getResourceAsStream("floats/ex2_1_1.fzn")) {
      Files.copy(in, fzn);
    }
    List<String> runs = new ArrayList<>();
    for (String earlier : List.of("0", "5000")) {
      String out =
          runInJvm(
              List.of(
                  "-Djacop.virtualClock=true", "-Dorg.jacop.fz.floatDiveStart=0.05", "-Xss100m"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "-s",
                  "--search-statistics",
                  "-t",
                  "30000",
                  fzn.toString()));
      assertTrue(out.contains("=========="), out);
      Matcher m = Pattern.compile("%%%mzn-stat: floatDives=[1-9]\\d*").matcher(out);
      assertTrue(m.find(), out);
      runs.add(m.group() + " " + searchCounts(out));
    }
    assertEquals(runs.get(0), runs.get(1));
  }

  // the counts of the search of a model of the upTo5sec set under the virtual clock, in a JVM
  // that compiles as usual and in one that compiles with C1 only, which runs at another speed
  private static List<String> virtualClockRuns(String model, String... flags)
      throws IOException, InterruptedException {
    return virtualClockRuns(
        Path.of("../jacop-benchmarks/src/test/fz/upTo5sec", model), List.of(), flags);
  }

  private static List<String> virtualClockRuns(Path model, List<String> properties, String... flags)
      throws IOException, InterruptedException {
    List<String> runs = new ArrayList<>();
    for (String jit : List.of("-XX:TieredStopAtLevel=4", "-XX:TieredStopAtLevel=1")) {
      List<String> command = new ArrayList<>(List.of(Fz2jacop.class.getName()));
      command.addAll(List.of(flags));
      command.add(model.toString());
      List<String> jvm = new ArrayList<>(List.of("-Djacop.virtualClock=true", "-Xss100m", jit));
      jvm.addAll(properties);
      String out = runInJvm(jvm, command);
      assertTrue(out.contains("----------"), out);
      Matcher probes = Pattern.compile("%%%mzn-stat: probeProbes=\\d+").matcher(out);
      runs.add(searchCounts(out) + (probes.find() ? " " + probes.group() : ""));
    }
    return runs;
  }

  /**
   * Under the virtual clock a layered graph (regular, MDD) chose between its counters and support
   * search on the time each took during a probe. Both prune the same, but with different calls of
   * consistency, which the virtual clock counts: nonogram non_fast_9 made 547,155, 547,138 and
   * 547,254 propagations in three runs. The probe now compares the edges and slots both visit.
   */
  @Test
  void virtualClockLayeredGraphProbeCountsWork() throws IOException, InterruptedException {
    List<String> runs =
        virtualClockRuns("nonogram/non_fast_9.fzn", "-s", "--lcg", "off", "-t", "10000");
    assertEquals(runs.get(0), runs.get(1));
  }

  /**
   * Under the virtual clock the taste of the annotation's search without learning, which LCG gives
   * a share of its time, ran until System.currentTimeMillis() passed that share, and a time-out of
   * 0 stopped it only once the wall clock had moved on by a millisecond: on nonogram non_fast_9 the
   * search without learning made 7,820 and 7,912 nodes in two runs. Both now count the calls of
   * consistency.
   */
  @Test
  void virtualClockFixedTasteCountsWork() throws IOException, InterruptedException {
    List<String> runs = virtualClockRuns("nonogram/non_fast_9.fzn", "-s", "-v", "-t", "10000");
    assertTrue(runs.get(0).contains("propagations"), runs.get(0));
    assertEquals(runs.get(0), runs.get(1));
  }

  /**
   * Under the virtual clock probing in presolve stopped at its budget of a second on the wall
   * clock: rotation2 with --presolve on made 14,198 probes in a JVM that compiles as usual and
   * 11,878 in one that compiles with C1 only. The budget now counts the calls of consistency.
   */
  @Test
  void virtualClockPresolveProbingCountsWork() throws IOException, InterruptedException {
    List<String> runs =
        virtualClockRuns("rotation2/rotation2.fzn", "-s", "-v", "--presolve", "on", "-t", "30000");
    assertTrue(runs.get(0).contains("probeProbes"), runs.get(0));
    assertEquals(runs.get(0), runs.get(1));
  }

  /**
   * Under the virtual clock the rounds of presolve stopped at a twentieth of the wall time left:
   * life with --presolve on made 5 rounds in a run alone and 4 rounds, without probing, in a slow
   * JVM. Only the rounds end presolve now, so a run that starts 25 s later presolves as far.
   */
  @Test
  void virtualClockPresolveRoundsIgnoreTheWallTimeLeft() throws IOException, InterruptedException {
    Path fzn = Path.of("../jacop-benchmarks/src/test/fz/upTo5sec/life/life.fzn");
    List<String> runs = new ArrayList<>();
    for (String earlier : List.of("0", "25000")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true", "-Xss100m"),
              List.of(
                  LateStart.class.getName(),
                  earlier,
                  "-s",
                  "-v",
                  "--presolve",
                  "on",
                  "--presolve-probe-budget",
                  "100",
                  "-t",
                  "30000",
                  fzn.toString()));
      Matcher m = Pattern.compile("%%%mzn-stat: (presolveRounds|probeProbes)=\\d+").matcher(out);
      StringBuilder counts = new StringBuilder(searchCounts(out).toString());
      while (m.find()) {
        counts.append(' ').append(m.group());
      }
      assertTrue(counts.toString().contains("probeProbes"), out);
      runs.add(counts.toString());
    }
    assertEquals(runs.get(0), runs.get(1));
  }

  /**
   * Under the virtual clock the probes of the successor forest detector stopped at its time on the
   * wall clock: prize-collecting 15-3-5-1 with a time of 30 ms found its forest (nodes=409) in a
   * JVM that compiles with C1 only and none (nodes=434) in one that compiles as usual. The time now
   * counts the calls of consistency of the probes.
   */
  @Test
  void virtualClockSuccessorForestCountsWork() throws IOException, InterruptedException {
    List<String> runs =
        virtualClockRuns(
            Path.of("../jacop-benchmarks/src/test/fz/upTo5sec/prize-collecting/15-3-5-1.fzn"),
            List.of("-Dorg.jacop.fz.successorForest=true", "-Dorg.jacop.fz.successorForestMs=30"),
            "-s",
            "-t",
            "30000");
    assertEquals(runs.get(0), runs.get(1));
  }

  /**
   * Under the virtual clock a cardinality network (GCC, count of values) gave the generic reason
   * once its flow explanations had taken their share of the wall time: gcc_magic_sequence made 276
   * and 273 nodes in a run alone and in a slow JVM. Both times are now counted in work; without the
   * grace of half a second the share applies at once, in a JVM of either speed.
   */
  @Test
  void virtualClockCardinalityExplanationsCountWork() throws IOException, InterruptedException {
    List<String> runs =
        virtualClockRuns(
            Path.of(
                "../jacop-benchmarks/src/test/fz/upTo5sec/gcc_magic_sequence/gcc_magic_sequence.fzn"),
            List.of("-Djacop.lcg.flowGraceMs=0", "-Djacop.lcg.flowShare=0.05"),
            "-s",
            "-t",
            "30000");
    assertEquals(runs.get(0), runs.get(1));
  }

  /**
   * Under the virtual clock the flow explanations of same (and used_by, symmetric_gcc and
   * cardinality_matrix) gave the generic reason once they had taken their share of the wall time,
   * so a random model with same made, for example, 1,758 and 1,484 nodes in a JVM of either speed.
   * They now count the work of their flow networks as the explanations of GCC do.
   */
  @Test
  void virtualClockSameExplanationsCountWork() throws IOException, InterruptedException {
    java.util.Random random = new java.util.Random(1);
    int n = 14;
    StringBuilder model = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    StringBuilder ys = new StringBuilder();
    StringBuilder weights = new StringBuilder();
    for (int i = 0; i < n; i++) {
      StringBuilder values = new StringBuilder();
      for (int v = 1; v <= n; v++) {
        if (v == i + 1 || random.nextInt(3) > 0) {
          values.append(values.isEmpty() ? "" : ",").append(v);
        }
      }
      model.append("var {").append(values).append("}: x").append(i).append(";\n");
      model.append("var 1..").append(n).append(": y").append(i).append(";\n");
      xs.append(i == 0 ? "" : ",").append("x").append(i);
      ys.append(i == 0 ? "" : ",").append("y").append(i);
      weights.append(1 + random.nextInt(9)).append(",");
    }
    model.append("array [1..").append(n).append("] of var int: X = [").append(xs).append("];\n");
    model.append("array [1..").append(n).append("] of var int: Y = [").append(ys).append("];\n");
    model.append("var 0..100000: obj :: output_var;\n");
    model.append("constraint jacop_same(X,Y);\n");
    for (int i = 0; i + 1 < n; i++) {
      String relation = random.nextInt(10) < 3 ? "int_lt" : "int_le";
      model.append("constraint ").append(relation).append("(y").append(i).append(",y");
      model.append(i + 1).append(");\n");
    }
    for (int k = 0; k < 2 * n; k++) {
      int a = random.nextInt(n);
      int b = (a + 1 + random.nextInt(n - 1)) % n;
      model.append("constraint int_ne(x").append(a).append(",x").append(b).append(");\n");
    }
    model.append("constraint int_lin_eq([").append(weights).append("-1],[").append(xs);
    model.append(",obj],0);\n");
    model.append("solve :: int_search(X,first_fail,indomain_split,complete) minimize obj;\n");
    Path fzn = tmp.resolve("same.fzn");
    Files.writeString(fzn, model.toString(), StandardCharsets.UTF_8);
    List<String> runs =
        virtualClockRuns(
            fzn,
            List.of("-Djacop.lcg.flowGraceMs=0", "-Djacop.lcg.flowShare=0.05"),
            "-s",
            "-t",
            "30000");
    assertEquals(runs.get(0), runs.get(1));
  }

  /**
   * Under the virtual clock the first run of a fixed search without the large linear relaxation
   * (org.jacop.fz.lpProbe, 200 ms) was cut on System.nanoTime(): a knapsack model with the probe
   * forced on made 56,822, 14,982 and 73,612 nodes in three runs. The probe now counts the calls of
   * consistency.
   */
  @Test
  void virtualClockLpProbeCountsWork() throws IOException, InterruptedException {
    String xs =
        IntStream.rangeClosed(1, 18).mapToObj(i -> "x[" + i + "]").collect(Collectors.joining(","));
    Path fzn = tmp.resolve("probe.fzn");
    Files.writeString(
        fzn,
        (""
                + "array [1..18] of var 0..9: x :: output_array([1..18]);\n"
                + "var -100000..100000: obj :: output_var;\n"
                + "constraint int_lin_le([8,10,4,13,16,5,3,3,1,13,18,10,2,8,17,18,12,9],[%1$s],340);\n"
                + "constraint int_lin_le([6,4,9,7,1,9,9,7,6,10,10,12,3,20,11,13,17,8],[%1$s],324);\n"
                + "constraint int_lin_le([6,8,16,9,3,18,10,1,10,19,10,17,7,14,14,20,10,14],[%1$s],412);\n"
                + "constraint int_lin_le([15,6,8,10,9,2,3,2,15,9,17,18,16,11,5,7,3,14],[%1$s],340);\n"
                + "constraint int_lin_eq([-17,-33,-22,-16,-27,-32,-25,-40,-17,-25,-11,-8,-19,-22,"
                + "-20,-12,-26,-16,-1],[%1$s,obj],0);\n"
                + "solve :: int_search(x, input_order, indomain_max, complete) minimize obj;\n")
            .formatted(xs));
    List<String> runs =
        virtualClockRuns(
            fzn,
            List.of("-Dorg.jacop.fz.lpProbeSize=1"),
            "-s",
            "--lcg",
            "off",
            "--lp",
            "on",
            "-t",
            "60000");
    assertTrue(runs.get(0).contains("propagations"), runs.get(0));
    assertEquals(runs.get(0), runs.get(1));
  }

  /**
   * Under the virtual clock the TSP edge elimination of the giant tour detector stopped at its
   * budget (org.jacop.fz.tspEliminationMs, 2 s) on System.nanoTime(): a random Euclidean TSP of 450
   * cities lost 27,735 edges in a JVM that compiles as usual and 15,286 in one that compiles with
   * C1 only, so the posted model depended on the load. The budget now counts work.
   */
  @Test
  void virtualClockTspEdgeEliminationCountsWork() throws IOException, InterruptedException {
    int n = 200;
    java.util.Random random = new java.util.Random(1);
    int[][] p = new int[n][2];
    for (int[] point : p) {
      point[0] = random.nextInt(1001);
      point[1] = random.nextInt(1001);
    }
    StringBuilder f = new StringBuilder();
    for (int i = 0; i < n; i++) {
      final int from = i;
      f.append("var {")
          .append(
              IntStream.rangeClosed(1, n)
                  .filter(j -> j != from + 1)
                  .mapToObj(Integer::toString)
                  .collect(Collectors.joining(",")))
          .append("}: s")
          .append(i + 1)
          .append(";\n");
      f.append("array [1..").append(n).append("] of int: c").append(i + 1).append(" = [");
      f.append(
          IntStream.range(0, n)
              .mapToObj(
                  j ->
                      Long.toString(
                          Math.round(Math.hypot(p[from][0] - p[j][0], p[from][1] - p[j][1]))))
              .collect(Collectors.joining(",")));
      f.append("];\nvar 0..2000: d").append(i + 1).append(";\n");
    }
    String succ =
        IntStream.rangeClosed(1, n).mapToObj(i -> "s" + i).collect(Collectors.joining(","));
    String ds = IntStream.rangeClosed(1, n).mapToObj(i -> "d" + i).collect(Collectors.joining(","));
    f.append(
        "array [1..%d] of var int: succ :: output_array([1..%d]) = [%s];\n".formatted(n, n, succ));
    f.append("var 0..%d: len :: output_var;\n".formatted(2000 * n));
    f.append("constraint jacop_circuit(succ);\n");
    for (int i = 1; i <= n; i++) {
      f.append(
          "constraint jacop_array_var_int_element_nonshifted(s%d,c%d,d%d,1);\n".formatted(i, i, i));
    }
    f.append("constraint int_lin_eq([").append("1,".repeat(n)).append("-1],[").append(ds);
    f.append(
        ",len],0);\nsolve :: int_search(succ,first_fail,indomain_min,complete) minimize len;\n");
    Path fzn = tmp.resolve("tsp.fzn");
    Files.writeString(fzn, f.toString());
    List<String> removed = new ArrayList<>();
    for (String jit : List.of("-XX:TieredStopAtLevel=4", "-XX:TieredStopAtLevel=1")) {
      String out =
          runInJvm(
              List.of("-Djacop.virtualClock=true", "-Dorg.jacop.fz.tspEliminationMs=50", jit),
              List.of(Fz2jacop.class.getName(), "-debug", "-t", "300", fzn.toString()));
      Matcher m = Pattern.compile("% TSP edge elimination: \\d+ of \\d+").matcher(out);
      assertTrue(m.find(), out);
      removed.add(m.group());
    }
    assertEquals(removed.get(0), removed.get(1));
  }

  /**
   * The free search of the slices that alternate with LCG after it gave way with a solution
   * (lcg-cop-slices=1) had no bound on the best cost printed: under -a it printed LCG's best
   * solution again.
   */
  @Test
  void copSlicesImproveOnTheSolutionsOfLcg() throws IOException, InterruptedException {
    Path fzn = tmp.resolve("slices.fzn");
    String model =
        ""
            + "var bool: b0 :: output_var;\n"
            + "var bool: b1 :: output_var;\n"
            + "var bool: b2 :: output_var;\n"
            + "var bool: b3 :: output_var;\n"
            + "var bool: b4 :: output_var;\n"
            + "var bool: b5 :: output_var;\n"
            + "var bool: b6 :: output_var;\n"
            + "var -1..7: obj :: output_var;\n"
            + "var 0..1: i_b6;\n"
            + "var 0..1: i_b5;\n"
            + "var 0..1: i_b2;\n"
            + "var 0..1: i_b3;\n"
            + "constraint bool_clause([b5,b4],[b2]);\n"
            + "constraint bool_clause([],[b6,b2]);\n"
            + "constraint bool_clause([b2,b0],[]);\n"
            + "constraint bool_clause([b4,b6],[b3]);\n"
            + "constraint bool_clause([b0],[b2,b1]);\n"
            + "constraint bool_clause([b4],[b0,b1]);\n"
            + "constraint bool_clause([],[b6,b1,b0]);\n"
            + "constraint bool_clause([b4,b1],[b2]);\n"
            + "constraint bool_clause([b5],[b3,b6]);\n"
            + "constraint array_bool_xor([b0,b4]);\n"
            + "constraint array_bool_xor([b2,b3,b5]);\n"
            + "constraint array_bool_xor([b3,b2,b0,b4]);\n"
            + "constraint bool_lin_le([3,3,1,1],[b2,b5,b4,b0],7);\n"
            + "constraint bool_lin_le([3,1,1,2],[b4,b6,b1,b0],5);\n"
            + "constraint bool_lin_le([2,3,2,1],[b3,b5,b1,b4],6);\n"
            + "constraint bool2int(b6,i_b6);\n"
            + "constraint bool2int(b5,i_b5);\n"
            + "constraint bool2int(b2,i_b2);\n"
            + "constraint bool2int(b3,i_b3);\n"
            + "constraint int_lin_eq([1,2,-1,4,-1],[i_b6,i_b5,i_b2,i_b3,obj],0);\n"
            + "solve minimize obj;\n";
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    String out =
        runInJvm(
            List.of(
                "-Djacop.virtualClock=true",
                "-Djacop.lcg.workPerMs=1",
                "-Djacop.virtualClock.propagationsPerMs=1"),
            List.of(
                "org.jacop.fz.Fz2jacop",
                "--lcg",
                "on",
                "-f",
                "-a",
                "-s",
                "--search-statistics",
                "-t",
                "1000",
                "--free-config",
                "lcg-slow-rate=1e9,lcg-slow-at=0.001,lcg-slow-stall=0,lcg-core=0,lcg-cop-slices=1,"
                    + "lcg-slow-gain=1e9,lcg-slow-bound-gain=1e9",
                fzn.toString()));
    assertTrue(out.contains("%%mzn-stat: lcgCopSlices=1\n"), out);
    assertTrue(out.contains("=========="), out);
    Matcher m = Pattern.compile("(?m)^obj = (-?\\d+);").matcher(out);
    List<Integer> costs = new ArrayList<>();
    while (m.find()) {
      costs.add(Integer.parseInt(m.group(1)));
    }
    for (int k = 1; k < costs.size(); k++) {
      assertTrue(costs.get(k) < costs.get(k - 1), costs + "\n" + out);
    }
  }
}
