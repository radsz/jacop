/*
 * DecompositionBoundFlatzincTest.java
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
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import org.jacop.constraints.CountValuesBounds;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.Min;
import org.jacop.constraints.Reified;
import org.jacop.constraints.XgteqY;
import org.jacop.constraints.XltY;
import org.jacop.constraints.XneqY;
import org.jacop.core.BooleanVar;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/**
 * Checks the decomposition bound ({@code -Dorg.jacop.fz.decomposition=true}): on random models of a
 * few blocks linked by counting and linear constraints, the certified bound is on the right side of
 * the optimum and the optimum stays, with and without lazy clause generation.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
class DecompositionBoundFlatzincTest {

  private static final Pattern BOUND = Pattern.compile("dbBound=(-?\\d+)");

  @TempDir Path tmp;

  private static String randomModel(Random random, boolean maximize) {
    int blocks = 2 + random.nextInt(3);
    int size = 3;
    StringBuilder fzn = new StringBuilder();
    List<String> all = new ArrayList<>();
    List<List<String>> members = new ArrayList<>();
    for (int b = 0; b < blocks; b++) {
      List<String> block = new ArrayList<>();
      for (int i = 0; i < size; i++) {
        String x = "x" + b + "_" + i;
        fzn.append("var 0..2: ").append(x).append(";\n");
        block.add(x);
        all.add(x);
      }
      members.add(block);
    }
    fzn.append("var -100..100: obj:: output_var;\n");
    for (List<String> block : members) {
      fzn.append("constraint int_ne(").append(block.get(0)).append(',').append(block.get(1));
      fzn.append(");\nconstraint int_ne(").append(block.get(1)).append(',').append(block.get(2));
      fzn.append(");\n");
      if (random.nextBoolean()) {
        int[] w = block.stream().mapToInt(v -> random.nextInt(5) - 2).toArray();
        fzn.append("constraint int_lin_le(")
            .append(Arrays.toString(w).replace(" ", ""))
            .append(",[")
            .append(String.join(",", block))
            .append("],")
            .append(random.nextInt(4))
            .append(");\n");
      }
    }
    // the linking rows: counts of a value over one variable of each block, a linear row over a
    // variable of each block
    int counts = 1 + random.nextInt(2);
    for (int k = 0; k < counts; k++) {
      List<String> list = new ArrayList<>();
      for (List<String> block : members) {
        list.add(block.get(random.nextInt(size)));
      }
      int lb = random.nextInt(2);
      fzn.append("constraint jacop_count_values_bounds([")
          .append(String.join(",", list))
          .append("],[")
          .append(random.nextInt(3))
          .append("],[")
          .append(lb)
          .append("],[")
          .append(lb + random.nextInt(blocks))
          .append("]);\n");
    }
    if (random.nextBoolean()) {
      List<String> list = new ArrayList<>();
      for (List<String> block : members) {
        list.add(block.get(random.nextInt(size)));
      }
      int[] w = list.stream().mapToInt(v -> 1 + random.nextInt(3)).toArray();
      fzn.append("constraint int_lin_le(")
          .append(Arrays.toString(w).replace(" ", ""))
          .append(",[")
          .append(String.join(",", list))
          .append("],")
          .append(2 * blocks + random.nextInt(3))
          .append(");\n");
    }
    int[] w = new int[all.size() + 1];
    for (int i = 0; i < all.size(); i++) {
      w[i] = random.nextInt(9) - 4;
    }
    w[all.size()] = -1;
    fzn.append("constraint int_lin_eq(")
        .append(Arrays.toString(w).replace(" ", ""))
        .append(",[")
        .append(String.join(",", all))
        .append(",obj],0);\n");
    fzn.append(maximize ? "solve maximize obj;\n" : "solve minimize obj;\n");
    return fzn.toString();
  }

  @Test
  void theBoundHoldsAndTheOptimumStays() throws IOException {
    Random random = new Random(21);
    int certified = 0;
    int tight = 0;
    for (int trial = 0; trial < 150; trial++) {
      boolean maximize = random.nextBoolean();
      String model = randomModel(random, maximize);
      String lcg = trial % 2 == 0 ? "on" : "off";
      String reference = optimum(run(model, false, false, "--lcg", lcg));
      // every other pair of trials prices the blocks in copies with lazy clause generation
      boolean copy = trial % 4 >= 2;
      String out = run(model, true, copy, "-s", "--search-statistics", "--lcg", lcg);
      String context = "trial " + trial + "\n" + model + "\n" + out;
      assertEquals(reference, optimum(out), context);
      Matcher m = BOUND.matcher(out);
      if (m.find() && !reference.equals("UNSATISFIABLE")) {
        long bound = Long.parseLong(m.group(1));
        long opt = Long.parseLong(reference);
        assertTrue(maximize ? bound >= opt : bound <= opt, context);
        certified++;
        tight += bound == opt ? 1 : 0;
      }
    }
    assertTrue(certified > 50, "certified " + certified);
    assertTrue(tight > 10, "tight " + tight);
  }

  private static final Pattern PRIMAL = Pattern.compile("dbPrimal=(-?\\d+)");

  /**
   * Under free search the columns of the decomposition give the first values of search: the optimum
   * stays, and the cost of the restricted master's integer solution, which satisfies every
   * constraint of these models, is no better than the optimum.
   */
  @Test
  void theColumnsGuideFreeSearch() throws IOException {
    Random random = new Random(5);
    int primal = 0;
    for (int trial = 0; trial < 60; trial++) {
      boolean maximize = random.nextBoolean();
      String model = randomModel(random, maximize);
      String reference = optimum(run(model, false, false, "-f"));
      String out = run(model, true, trial % 2 == 1, "-f", "-s", "--search-statistics");
      String context = "trial " + trial + "\n" + model + "\n" + out;
      assertEquals(reference, optimum(out), context);
      Matcher m = PRIMAL.matcher(out);
      if (m.find() && !reference.equals("UNSATISFIABLE")) {
        long cost = Long.parseLong(m.group(1));
        long opt = Long.parseLong(reference);
        assertTrue(maximize ? cost <= opt : cost >= opt, context);
        primal++;
      }
    }
    assertTrue(primal > 20, "primal " + primal);
  }

  /** Two blocks of which the cheap assignments need the same value of a count of at most one. */
  @Test
  void theBoundIsAboveTheRootBound() throws IOException {
    StringBuilder fzn = new StringBuilder();
    for (int b = 0; b < 2; b++) {
      for (int i = 0; i < 3; i++) {
        fzn.append("var 0..2: x").append(b).append(i).append(";\n");
      }
    }
    fzn.append("var 0..100: obj:: output_var;\n");
    for (int b = 0; b < 2; b++) {
      fzn.append("constraint int_ne(x").append(b).append("0,x").append(b).append("1);\n");
      fzn.append("constraint int_ne(x").append(b).append("1,x").append(b).append("2);\n");
      fzn.append("constraint int_ne(x").append(b).append("0,x").append(b).append("2);\n");
    }
    // each block is a permutation of 0..2 that costs 2 x?0, and at most one block has x?0 = 0: the
    // root bound is 0 and the decomposition bound the optimum, 2
    fzn.append("constraint jacop_count_values_bounds([x00,x10],[0],[0],[1]);\n");
    fzn.append("constraint int_lin_eq([2,2,-1],[x00,x10,obj],0);\n");
    fzn.append("solve minimize obj;\n");
    String model = fzn.toString();
    String out = run(model, true, false, "-s", "--search-statistics");
    assertEquals("2", optimum(out), out);
    Matcher m = BOUND.matcher(out);
    assertTrue(m.find(), out);
    assertEquals(2, Long.parseLong(m.group(1)), out);
  }

  private String run(String model, boolean decomposition, boolean copy, String... options)
      throws IOException {
    Path fzn = tmp.resolve("model.fzn");
    Files.writeString(fzn, model, StandardCharsets.UTF_8);
    ByteArrayOutputStream buffer = new ByteArrayOutputStream();
    PrintStream originalOut = System.out;
    String[] args = Arrays.copyOf(options, options.length + 1);
    args[options.length] = fzn.toString();
    try (PrintStream capture = new PrintStream(buffer, true, StandardCharsets.UTF_8)) {
      System.setOut(capture);
      if (decomposition) {
        System.setProperty("org.jacop.fz.decomposition", "true");
        System.setProperty("org.jacop.fz.decomposition.large", "2");
        if (copy) {
          System.setProperty("org.jacop.fz.decomposition.storeMs", "0");
        }
      }
      new Fz2jacop().callMain(args);
    } finally {
      System.clearProperty("org.jacop.fz.decomposition");
      System.clearProperty("org.jacop.fz.decomposition.large");
      System.clearProperty("org.jacop.fz.decomposition.storeMs");
      System.setOut(originalOut);
    }
    return buffer.toString(StandardCharsets.UTF_8);
  }

  // the value of obj in the last solution, or the status when there is none
  private static String optimum(String out) {
    String last = "UNSATISFIABLE";
    for (String line : out.split("\\R")) {
      if (line.startsWith("obj = ")) {
        last = line.substring(6, line.length() - 1);
      }
    }
    return last;
  }

  /**
   * The reduced cost of a pricing problem whose multipliers times the coefficients of a linking row
   * reach 2^57 (an objective defined by 2147483647 obj = sum ..., found by a random model): the
   * costs of single values overflow a long, and the propagator failed although the domains hold an
   * assignment of reduced cost far below the best one, so that the block's minimum was wrong.
   */
  @Test
  void theReducedCostDoesNotFailOnCostsBeyondALong() {
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", domain(-100000000, -98460051, 0, 1, 100000000)),
      new IntVar(store, "x1", domain(-100000000, -98460051, 1, 100000000)),
      new IntVar(store, "x2", domain(-98460051, 100000000))
    };
    long[] w = {-400000788L, -214748787754278459L, 214748787754278459L};
    @SuppressWarnings("unchecked")
    Map<Integer, Long>[] vc = new Map[3];
    vc[1] = new HashMap<>(Map.of(-100000000, -100000200L));
    DecompositionBound.ReducedCost rc = new DecompositionBound.ReducedCost(x, w, vc);
    store.impose(rc);
    rc.best = 40000078699999800L;
    // the least reduced cost over the domains, exactly
    BigInteger least = BigInteger.ZERO;
    for (int i = 0; i < x.length; i++) {
      BigInteger m = null;
      for (ValueEnumeration e = x[i].dom().valueEnumeration(); e.hasMoreElements(); ) {
        int v = e.nextElement();
        BigInteger c = BigInteger.valueOf(w[i]).multiply(BigInteger.valueOf(v));
        if (vc[i] != null && vc[i].containsKey(v)) {
          c = c.add(BigInteger.valueOf(vc[i].get(v)));
        }
        m = m == null || c.compareTo(m) < 0 ? c : m;
      }
      least = least.add(m);
    }
    assertTrue(least.compareTo(BigInteger.valueOf(rc.best)) < 0, least.toString());
    assertTrue(store.consistency());
    assertEquals(Long.MIN_VALUE, rc.least());
  }

  private static IntDomain domain(int... values) {
    IntervalDomain d = new IntervalDomain();
    for (int v : values) {
      d.unionAdapt(v, v);
    }
    return d;
  }

  /**
   * A pricing problem whose clause, posted in the store at the root, starts a propagation of three
   * million steps (x &lt; y, z = min(y, c), x &gt;= z climb one unit per pass up to c): the search
   * of the pricing problem cut it at its budget, and since that search started at the root, the
   * failure of the cut stayed there and failed every later propagation of the store, so that the
   * run ended =====UNSATISFIABLE=====.
   */
  @Test
  void aPricingSearchCutAtItsBudgetLeavesTheRootConsistent() {
    Store store = new Store();
    IntVar[][] x = new IntVar[2][3];
    for (int b = 0; b < 2; b++) {
      for (int i = 0; i < 3; i++) {
        x[b][i] = new IntVar(store, "x" + b + i, 0, 2);
      }
      store.impose(new XneqY(x[b][0], x[b][1]));
      store.impose(new XneqY(x[b][1], x[b][2]));
      store.impose(new XneqY(x[b][0], x[b][2]));
    }
    IntVar obj = new IntVar(store, "obj", 0, 100);
    store.impose(
        new CountValuesBounds(
            new IntVar[] {x[0][0], x[1][0]}, new int[] {0}, new int[] {1}, new int[] {0}));
    store.impose(
        new LinearInt(new IntVar[] {x[0][0], x[1][0], obj}, new int[] {2, 2, -1}, "==", 0));
    // the chain of block 0, which its clause b starts
    BooleanVar b = new BooleanVar(store, "b");
    IntVar u = new IntVar(store, "u", 0, 2_000_000);
    IntVar v = new IntVar(store, "v", 0, 2_000_000);
    IntVar z = new IntVar(store, "z", 0, 2_000_000);
    IntVar c = new IntVar(store, "c", 1_000_000, 1_000_000);
    store.impose(new Reified(new XltY(u, v), b));
    store.impose(new Min(new IntVar[] {v, c}, z));
    store.impose(new XgteqY(u, z));
    store.impose(new XneqY(x[0][1], b));
    assertTrue(store.consistency());
    List<IntVar[][]> clauses = new ArrayList<>();
    clauses.add(new IntVar[][] {{b}, {}});
    System.setProperty("org.jacop.fz.decomposition.large", "2");
    try {
      DecompositionBound.run(store, clauses, obj, false, List.of(), 1000);
    } finally {
      System.clearProperty("org.jacop.fz.decomposition.large");
    }
    // the pricing search stopped at its budget during the propagation at the root: no failure is
    // left there
    assertTrue(store.consistency(), "a propagation cut by the budget is no failure of the root");
  }

  /**
   * Under the virtual clock a pricing search in the store was limited by its nodes alone: on three
   * blocks of 150 dense rows each node propagates for long, and the bound, whose budget was 400 ms
   * of virtual time at -t 2000, ran for 30 s on the wall clock, so that the watchdog (ten times the
   * time-out) ended the run before the model was posed. The search now counts its calls of
   * consistency too. With a billion nodes a millisecond the nodes do not limit the search at all:
   * it must still stop at its budget of propagation, which the statistics show whatever the speed
   * of the machine (the search in the store times out, and the bound keeps to its 400 ms).
   */
  @Test
  void aPricingSearchUnderTheVirtualClockCountsItsPropagation() throws Exception {
    String out =
        FlatzincJvm.run(
            tmp,
            denseBlocksModel(new Random(1), 3, 20, 5),
            List.of(
                "-Djacop.virtualClock=true",
                "-Djacop.virtualClock.dbNodesPerMs=1000000000",
                "-Dorg.jacop.fz.decomposition=true"),
            List.of("-t", "2000", "--search-statistics"));
    assertTrue(out.contains("obj = "), out);
    Matcher timeOuts = Pattern.compile("dbPricingTimeOuts=(\\d+)").matcher(out);
    assertTrue(timeOuts.find() && Long.parseLong(timeOuts.group(1)) >= 1, out);
    Matcher time = Pattern.compile("dbTime=(\\d+\\.\\d+)").matcher(out);
    assertTrue(time.find() && Double.parseDouble(time.group(1)) <= 0.45, out);
  }

  /**
   * Blocks of n variables in 0..dom with 150 random dense rows each and a chain of disequalities,
   * linked by a row for each position that sums it over the blocks, and a random linear objective.
   */
  private static String denseBlocksModel(Random random, int blocks, int n, int dom) {
    StringBuilder s = new StringBuilder();
    StringBuilder con = new StringBuilder();
    for (int b = 0; b < blocks; b++) {
      for (int i = 0; i < n; i++) {
        s.append("var 0..").append(dom).append(": ").append(name(b, i)).append(";\n");
      }
      for (int c = 0; c < 150; c++) {
        denseRow(random, con, b, n, dom);
      }
      for (int i = 0; i + 1 < n; i++) {
        con.append("constraint int_ne(").append(name(b, i)).append(',');
        con.append(name(b, i + 1)).append(");\n");
      }
    }
    // the linking rows: each position takes at least a third of its maximum over the blocks
    for (int i = 0; i < n; i++) {
      linkingRow(con, blocks, i, dom);
    }
    StringBuilder ws = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    int sum = 0;
    for (int b = 0; b < blocks; b++) {
      for (int i = 0; i < n; i++) {
        int w = 1 + random.nextInt(20);
        sum += w;
        ws.append(w).append(',');
        xs.append(name(b, i)).append(',');
      }
    }
    s.append("var 0..").append(sum * dom).append(": obj:: output_var;\n");
    con.append("constraint int_lin_eq([").append(ws).append("-1],[").append(xs);
    con.append("obj],0);\n");
    return s.append(con).append("solve minimize obj;\n").toString();
  }

  private static void linkingRow(StringBuilder con, int blocks, int i, int dom) {
    StringBuilder ws = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    for (int b = 0; b < blocks; b++) {
      String comma = b + 1 < blocks ? "," : "";
      ws.append("-1").append(comma);
      xs.append(name(b, i)).append(comma);
    }
    con.append("constraint int_lin_le([").append(ws).append("],[").append(xs).append("],");
    con.append(-blocks * dom / 3).append(");\n");
  }

  private static String name(int b, int i) {
    return "x" + b + "_" + i;
  }

  /** A row sum w x &lt;= half the largest sum over the variables of block b. */
  private static void denseRow(Random random, StringBuilder con, int b, int n, int dom) {
    StringBuilder ws = new StringBuilder();
    StringBuilder xs = new StringBuilder();
    int sum = 0;
    for (int i = 0; i < n; i++) {
      int w = 1 + random.nextInt(9);
      sum += w;
      String comma = i + 1 < n ? "," : "";
      ws.append(w).append(comma);
      xs.append(name(b, i)).append(comma);
    }
    con.append("constraint int_lin_le([").append(ws).append("],[").append(xs).append("],");
    con.append(sum * dom / 2).append(");\n");
  }

  /**
   * A block whose search in the store ran out of time (no time for it) went to a copy with lazy
   * clause generation, which proved that the block has no solution: the pricing then added the
   * store's columns to a pricing of the copy that was null, a NullPointerException where the answer
   * is =====UNSATISFIABLE===== (found by a random model with tables, whose blocks the store
   * prices).
   */
  @Test
  void aBlockThatACopyProvesInfeasibleMakesTheModelUnsatisfiable() throws IOException {
    String model =
        """
        var 0..1: x0_0;
        var 0..1: x0_1;
        var 0..1: x0_2;
        var 0..1: x0_3;
        var 0..1: x0_4;
        var 0..1: x0_5;
        var 0..1: x0_6;
        var 0..1: x1_0;
        var 0..1: x1_1;
        var 0..1: x1_2;
        var 0..1: x1_3;
        var 0..1: x1_4;
        var 0..1: x1_5;
        var 0..1: x1_6;
        var 0..1: x2_0;
        var 0..1: x2_1;
        var 0..1: x2_2;
        var 0..1: x2_3;
        var 0..1: x2_4;
        var 0..1: x2_5;
        var 0..1: x2_6;
        var 0..1: x3_0;
        var 0..1: x3_1;
        var 0..1: x3_2;
        var 0..1: x3_3;
        var 0..1: x3_4;
        var 0..1: x3_5;
        var 0..1: x3_6;
        var -1000..1000: obj:: output_var;
        constraint int_ne(x0_0,x0_1);
        constraint int_ne(x0_1,x0_2);
        constraint int_ne(x0_2,x0_3);
        constraint int_ne(x0_4,x0_5);
        constraint int_ne(x0_5,x0_6);
        constraint jacop_table_int([x0_2,x0_3],[0,1,1,1,1,1,1,1,0,0,0,0,1,0,0,0,0,1]);
        constraint int_lin_ne([-2,1,3,3,-2,3,-2],[x0_0,x0_1,x0_2,x0_3,x0_4,x0_5,x0_6],3);
        constraint int_lin_le([1,3,2,1,0,-1,1],[x0_0,x0_1,x0_2,x0_3,x0_4,x0_5,x0_6],5);
        constraint int_lin_eq([-1,1,-1,0,-1,1,3],[x0_0,x0_1,x0_2,x0_3,x0_4,x0_5,x0_6],0);
        constraint int_lin_le([3,0,-1,0,-1,1,1],[x0_0,x0_1,x0_2,x0_3,x0_4,x0_5,x0_6],1);
        constraint int_ne(x1_0,x1_1);
        constraint int_ne(x1_1,x1_2);
        constraint int_ne(x1_2,x1_3);
        constraint int_ne(x1_3,x1_4);
        constraint int_ne(x1_4,x1_5);
        constraint int_ne(x1_5,x1_6);
        constraint int_lin_ne([1,-1,2,0,1,0,1],[x1_0,x1_1,x1_2,x1_3,x1_4,x1_5,x1_6],0);
        constraint int_lin_le([0,-1,-1,0,-1,1,1],[x1_0,x1_1,x1_2,x1_3,x1_4,x1_5,x1_6],-1);
        constraint int_lin_le([0,1,2,-2,3,0,1],[x1_0,x1_1,x1_2,x1_3,x1_4,x1_5,x1_6],1);
        constraint int_lin_ne([-2,1,2,0,-1,3,3],[x1_0,x1_1,x1_2,x1_3,x1_4,x1_5,x1_6],3);
        constraint int_ne(x2_0,x2_1);
        constraint int_ne(x2_1,x2_2);
        constraint int_ne(x2_2,x2_3);
        constraint int_ne(x2_3,x2_4);
        constraint int_ne(x2_4,x2_5);
        constraint int_ne(x2_5,x2_6);
        constraint jacop_table_int([x2_0,x2_1],[0,0,0,1,0,0]);
        constraint int_ne(x3_0,x3_1);
        constraint int_ne(x3_4,x3_5);
        constraint jacop_table_int([x3_0,x3_1],[0,1,0,1,1,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,1,1,0]);
        constraint int_lin_ne([1,0,0,-1,2,-1,-1],[x3_0,x3_1,x3_2,x3_3,x3_4,x3_5,x3_6],0);
        constraint int_lin_ne([2,0,-2,0,-2,3,-2],[x3_0,x3_1,x3_2,x3_3,x3_4,x3_5,x3_6],3);
        constraint int_lin_le([0,3,3,2,3,-2,-2],[x3_0,x3_1,x3_2,x3_3,x3_4,x3_5,x3_6],3);
        constraint int_lin_ne([-1,0,3,3,1,2,2],[x3_0,x3_1,x3_2,x3_3,x3_4,x3_5,x3_6],3);
        constraint int_lin_le([1,1,2,2],[x0_2,x1_2,x2_5,x3_3],3);
        constraint jacop_count_values_bounds([x0_4,x1_5,x2_3,x3_6],[1],[1],[4]);
        constraint int_lin_le([-2,-2,-3,-1],[x0_5,x1_1,x2_3,x3_2],-4);
        constraint int_lin_eq([-5,-5,-4,-5,5,5,-3,-4,1,-4,-5,1,4,-2,2,6,2,0,5,2,-6,-5,-2,5,5,4,5,6,-1],[x0_0,x0_1,x0_2,x0_3,x0_4,x0_5,x0_6,x1_0,x1_1,x1_2,x1_3,x1_4,x1_5,x1_6,x2_0,x2_1,x2_2,x2_3,x2_4,x2_5,x2_6,x3_0,x3_1,x3_2,x3_3,x3_4,x3_5,x3_6,obj],0);
        solve minimize obj;
        """;
    assertEquals("UNSATISFIABLE", optimum(run(model, false, false, "--lcg", "off")));
    String out = run(model, true, true, "-s", "--search-statistics", "--lcg", "off");
    assertTrue(out.contains("=====UNSATISFIABLE====="), out);
  }
}
