/*
 * VeriPbProofTest.java
 * <p>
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
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.jasat.lcg;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatThrownBy;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Duration;
import java.util.Arrays;
import java.util.Random;
import java.util.function.BiFunction;
import org.jacop.constraints.AbsXeqY;
import org.jacop.constraints.AllEqual;
import org.jacop.constraints.Alldiff;
import org.jacop.constraints.Alldifferent;
import org.jacop.constraints.AlldifferentExcept;
import org.jacop.constraints.AlldifferentExceptZero;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.AndBoolSimple;
import org.jacop.constraints.AtLeast;
import org.jacop.constraints.AtMost;
import org.jacop.constraints.BoolClause;
import org.jacop.constraints.ChannelImply;
import org.jacop.constraints.ChannelOrder;
import org.jacop.constraints.ChannelReif;
import org.jacop.constraints.Circuit;
import org.jacop.constraints.ConditionalSelect;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.Count;
import org.jacop.constraints.CountBounds;
import org.jacop.constraints.CountValues;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.ElementIntegerFast;
import org.jacop.constraints.ElementVariableFast;
import org.jacop.constraints.GCC;
import org.jacop.constraints.Implies;
import org.jacop.constraints.ImpliesNot;
import org.jacop.constraints.In;
import org.jacop.constraints.Increasing;
import org.jacop.constraints.IncreasingSum;
import org.jacop.constraints.LexOrder;
import org.jacop.constraints.LinearBool;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.LinearIntDom;
import org.jacop.constraints.Max;
import org.jacop.constraints.MaxSimple;
import org.jacop.constraints.Member;
import org.jacop.constraints.Min;
import org.jacop.constraints.MinSimple;
import org.jacop.constraints.Not;
import org.jacop.constraints.OrBoolSimple;
import org.jacop.constraints.Reified;
import org.jacop.constraints.SeqPrecedeChain;
import org.jacop.constraints.Subcircuit;
import org.jacop.constraints.Sum;
import org.jacop.constraints.SumBool;
import org.jacop.constraints.SumInt;
import org.jacop.constraints.ValuePrecede;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.XgtC;
import org.jacop.constraints.XgtY;
import org.jacop.constraints.XgteqC;
import org.jacop.constraints.XltY;
import org.jacop.constraints.XlteqC;
import org.jacop.constraints.XlteqY;
import org.jacop.constraints.XmulCeqZ;
import org.jacop.constraints.XmulYeqZ;
import org.jacop.constraints.XneqC;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.XorBool;
import org.jacop.constraints.XplusClteqZ;
import org.jacop.constraints.XplusClteqZImplied;
import org.jacop.constraints.XplusYeqC;
import org.jacop.constraints.XplusYeqZ;
import org.jacop.constraints.XplusYlteqZ;
import org.jacop.constraints.binpacking.Binpacking;
import org.jacop.constraints.cumulative.Cumulative;
import org.jacop.constraints.cumulative.CumulativeBasic;
import org.jacop.constraints.diffn.Nooverlap;
import org.jacop.constraints.knapsack.Knapsack;
import org.jacop.constraints.lp.LinearRelaxation;
import org.jacop.constraints.regular.Regular;
import org.jacop.constraints.table.BinaryBitTable;
import org.jacop.constraints.table.HybridTable;
import org.jacop.core.BooleanVar;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.LazyBitSetDomain;
import org.jacop.core.Store;
import org.jacop.jasat.cdcl.CdclSolver;
import org.jacop.lcg.AtomicTrail;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMax;
import org.jacop.search.IndomainMin;
import org.jacop.search.SimpleSelect;
import org.jacop.set.constraints.AdiffBeqC;
import org.jacop.set.constraints.AdisjointB;
import org.jacop.set.constraints.AeqB;
import org.jacop.set.constraints.AinB;
import org.jacop.set.constraints.AintersectBeqC;
import org.jacop.set.constraints.AunionBeqC;
import org.jacop.set.constraints.CardAeqX;
import org.jacop.set.constraints.ChannelBoolSet;
import org.jacop.set.constraints.EinA;
import org.jacop.set.constraints.ElementSet;
import org.jacop.set.constraints.PartitionSet;
import org.jacop.set.constraints.SetMirror;
import org.jacop.set.constraints.XinA;
import org.jacop.set.core.BoundSetDomain;
import org.jacop.set.core.SetVar;
import org.jacop.util.fsm.Fsm;
import org.jacop.util.fsm.FsmState;
import org.jacop.util.fsm.FsmTransition;
import org.junit.jupiter.api.Test;

/** VeriPB proofs of LCG searches, checked by {@link RupChecker}. */
class VeriPbProofTest {

  private static final int SELF_COUNTING_SEEDS = Integer.getInteger("proof.selfCounting", 300);

  private final ByteArrayOutputStream model = new ByteArrayOutputStream();
  private final ByteArrayOutputStream proof = new ByteArrayOutputStream();

  private LcgSolver withProof(Store store) {
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    return lcg;
  }

  // with the trail of the root propagation, attached before the constraints were imposed
  private LcgSolver withProof(Store store, AtomicTrail rootTrail) {
    LcgSolver lcg = new LcgSolver(store);
    lcg.setRootTrail(rootTrail);
    lcg.setProof(model, proof);
    return lcg;
  }

  /**
   * The OPB model; with the system property {@code veripb.dump} set to a directory, the model and
   * the proof are also written there, named after the test, for a check by VeriPB itself.
   */
  private String opb() {
    return opb(caller());
  }

  private static String caller() {
    return StackWalker.getInstance().walk(f -> f.skip(2).findFirst().orElseThrow().getMethodName());
  }

  private String opb(String name) {
    String dir = System.getProperty("veripb.dump");
    if (dir != null) {
      try {
        Files.writeString(Path.of(dir, name + ".opb"), model.toString(StandardCharsets.US_ASCII));
        Files.writeString(Path.of(dir, name + ".pbp"), proof.toString(StandardCharsets.US_ASCII));
      } catch (IOException e) {
        throw new UncheckedIOException(e);
      }
    }
    return model.toString(StandardCharsets.US_ASCII);
  }

  @Test
  void pigeonholeIsRefuted() {
    Store store = new Store();
    int pigeons = 5;
    int holes = 4;
    BooleanVar[][] p = new BooleanVar[pigeons][holes];
    for (int i = 0; i < pigeons; i++) {
      for (int h = 0; h < holes; h++) {
        p[i][h] = new BooleanVar(store, "p" + i + "_" + h);
      }
      store.impose(new SumBool(p[i], ">=", new IntVar(store, 1, 1)));
    }
    for (int h = 0; h < holes; h++) {
      IntVar[] column = new IntVar[pigeons];
      for (int i = 0; i < pigeons; i++) {
        column[i] = p[i][h];
      }
      store.impose(new SumBool(column, "<=", new IntVar(store, 0, 1)));
    }
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
    assertThat(checker.steps).isPositive();
  }

  // a bounded knapsack over integers, whose optimum (46) needs search and explanations of bounds
  private static IntVar knapsack(Store store) {
    int[] w = {12, 7, 11, 8, 9, 6};
    int[] p = {24, 13, 23, 15, 16, 11};
    IntVar[] q = new IntVar[w.length];
    for (int i = 0; i < q.length; i++) {
      q[i] = new IntVar(store, "q" + i, 0, 2);
    }
    store.impose(new LinearInt(q, w, "<=", 22));
    IntVar obj = new IntVar(store, "obj", -60, 0);
    IntVar[] all = new IntVar[q.length + 1];
    int[] a = new int[q.length + 1];
    for (int i = 0; i < q.length; i++) {
      all[i] = q[i];
      a[i] = p[i];
    }
    all[q.length] = obj;
    a[q.length] = 1;
    store.impose(new LinearInt(all, a, "==", 0));
    return obj;
  }

  @Test
  void knapsackOptimumIsProved() {
    Store store = new Store();
    IntVar obj = knapsack(store);
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(-46);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS -46 -46");
  }

  @Test
  void checkerRejectsAProofOfAWeakerModel() {
    Store store = new Store();
    IntVar obj = knapsack(store);
    withProof(store).minimize(obj);
    // without the capacity constraint, the explanations that cite it do not follow
    String weaker = opb().replaceFirst("\n-12 [^\n]*>= -22 ;\n", "\n");
    assertThat(weaker).isNotEqualTo(opb());
    String steps = proof.toString(StandardCharsets.US_ASCII).replaceFirst("\nf \\d+ ;", "");
    String problem = new RupChecker().check(weaker, steps);
    assertThat(problem).startsWith("rup step");
  }

  @Test
  void reifiedAndDisequalityModelIsSolved() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 3);
    }
    BooleanVar b = new BooleanVar(store, "b");
    store.impose(new XneqY(x[0], x[1]));
    store.impose(new XneqY(x[1], x[2]));
    store.impose(new XneqY(x[0], x[2]));
    store.impose(new Reified(new XlteqY(x[3], x[0]), b));
    store.impose(new LinearInt(new IntVar[] {x[0], x[3], b}, new int[] {1, 1, 2}, "==", 7));
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.SAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("SAT");
  }

  // four variables over three values with holes, each value used once through the channels' 0/1
  // variables
  @Test
  void channelPigeonholeIsRefuted() {
    Store store = new Store();
    int[] values = {1, 3, 5};
    BooleanVar[][] b = new BooleanVar[4][values.length];
    for (int i = 0; i < b.length; i++) {
      IntVar x = new IntVar(store, "x" + i, 1, 1);
      x.addDom(3, 3);
      x.addDom(5, 5);
      for (int v = 0; v < values.length; v++) {
        b[i][v] = new BooleanVar(store, "b" + i + "_" + v);
      }
      store.impose(
          i % 2 == 0 ? new ChannelReif(x, b[i], values) : new ChannelImply(x, b[i], values));
      store.impose(new SumBool(b[i], ">=", new IntVar(store, 1, 1)));
    }
    for (int v = 0; v < values.length; v++) {
      IntVar[] column = new IntVar[b.length];
      for (int i = 0; i < b.length; i++) {
        column[i] = b[i][v];
      }
      store.impose(new SumBool(column, "<=", new IntVar(store, 0, 1)));
    }
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  // weighted 0/1 sums: 3 a + 2 b + 2 c + d >= 5 and a + b + c + d <= 2 leave a with b or c
  @Test
  void weightedBooleanSumsAreSolved() {
    Store store = new Store();
    BooleanVar[] x = new BooleanVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new BooleanVar(store, "x" + i);
    }
    store.impose(new LinearBool(x, new int[] {3, 2, 2, 1}, ">=", 5));
    store.impose(new LinearBool(x, new int[] {1, 1, 1, 1}, "<=", 2));
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.SAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("SAT");
    assertThat(opb()).contains("3 x");
  }

  // a search stopped at a solution whose objective is the least the root leaves (as the front end
  // stops a slow LCG search and hands over to free search, steelmillslab): the solution's
  // improving constraint contradicts the root bound, so the proof concludes the optimum
  @Test
  void stoppedSearchAtTheRootBoundConcludesTheOptimum() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 3);
    }
    IntVar obj = new IntVar(store, "obj", -5, 9);
    store.impose(new LinearInt(x, new int[] {1, 1, 1}, "==", obj));
    store.impose(new XgteqC(obj, 2));
    LcgSolver lcg = withProof(store);
    // the first solution comes from the call that looks for one before the cores; the stop makes
    // the next call, branch and bound's, return at once
    lcg.setCoreSearch(0.5, 1000, 1000);
    lcg.setCoresWithoutSolutionOnly(true);
    lcg.onSolution(lcg::stop);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.UNKNOWN);
    assertThat(lcg.value(obj)).isEqualTo(2);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 2 2");
  }

  // two different items by element tables of weight and cost: least cost of weight at least 9
  @Test
  void elementOptimumIsProved() {
    Store store = new Store();
    int[] weight = {2, 7, 4, 5, 3, 6};
    int[] cost = {1, 9, 3, 6, 2, 7};
    IntVar[] item = new IntVar[2];
    IntVar[] w = new IntVar[2];
    IntVar[] c = new IntVar[2];
    for (int k = 0; k < 2; k++) {
      item[k] = new IntVar(store, "i" + k, 1, weight.length);
      w[k] = new IntVar(store, "w" + k, 0, 10);
      c[k] = new IntVar(store, "c" + k, 0, 10);
      store.impose(new ElementInteger(item[k], weight, w[k], 0));
      store.impose(new ElementIntegerFast(item[k], cost, c[k], 0));
    }
    store.impose(new XneqY(item[0], item[1]));
    store.impose(new LinearInt(w, new int[] {1, 1}, ">=", 9));
    IntVar obj = new IntVar(store, "obj", 0, 20);
    store.impose(new LinearInt(new IntVar[] {c[0], c[1], obj}, new int[] {1, 1, -1}, "==", 0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    // weights 4 + 5 (cost 3 + 6) and 3 + 6 (cost 2 + 7) are the cheapest that reach 9
    assertThat(lcg.value(obj)).isEqualTo(9);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 9 9");
  }

  // five variables over 1..4: two of them are 2, at most one is 4, and the spread max - min is
  // smallest; the counting and min/max encodings carry the proof
  @Test
  void countAndMaxOptimumIsProved() {
    Store store = new Store();
    IntVar[] x = new IntVar[5];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 4);
    }
    store.impose(new Count(x, new IntVar(store, "two", 2, 2), 2));
    store.impose(new AtMost(x, 1, 4));
    store.impose(new AtLeast(x, 1, 1));
    IntVar hi = new IntVar(store, "hi", 1, 4);
    IntVar lo = new IntVar(store, "lo", 1, 4);
    store.impose(new Max(x, hi));
    store.impose(new Min(x, lo));
    IntVar obj = new IntVar(store, "obj", 0, 3);
    store.impose(new LinearInt(new IntVar[] {hi, lo, obj}, new int[] {1, -1, -1}, "==", 0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    // a 1 and two 2s give a spread of at least 1, reached by 1, 2, 2, 1, 1
    assertThat(lcg.value(obj)).isEqualTo(1);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 1 1");
  }

  // a chain x0, x1, x2, x3 of allowed pairs whose sum is largest
  @Test
  void tableOptimumIsProved() {
    Store store = new Store();
    int[][] pairs = {{1, 3}, {3, 2}, {2, 4}, {4, 1}, {3, 3}, {2, 2}};
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 4);
    }
    for (int i = 0; i + 1 < x.length; i++) {
      store.impose(new HybridTable(new IntVar[] {x[i], x[i + 1]}, pairs));
    }
    store.impose(new XneqY(x[0], x[3]));
    IntVar obj = new IntVar(store, "obj", -16, 0);
    store.impose(
        new LinearInt(
            new IntVar[] {x[0], x[1], x[2], x[3], obj}, new int[] {1, 1, 1, 1, 1}, "==", 0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    // 3 3 2 4 sums to 12; 3 3 3 3 (12 too) has x0 = x3
    assertThat(lcg.value(obj)).isEqualTo(-12);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS -12 -12");
  }

  // a table of many tuples on a wide domain: writing it scanned the whole domain for every cell
  // and took minutes, so a run with --proof spent its time limit before the search
  @Test
  void wideTableIsWrittenWithoutScanningTheDomainPerCell() {
    Store store = new Store();
    int n = 30000;
    int[][] tuples = new int[n][];
    for (int t = 0; t < n; t++) {
      tuples[t] = new int[] {t + 1, n - t, (t + 1) % 7};
    }
    IntVar x = new IntVar(store, "x", 1, n);
    IntVar z = new IntVar(store, "z", 1, n);
    IntVar y = new IntVar(store, "y", 0, 6);
    store.impose(new HybridTable(new IntVar[] {x, z, y}, tuples));
    LcgSolver lcg = withProof(store);
    assertTimeoutPreemptively(
        Duration.ofSeconds(10), () -> assertThat(lcg.minimize(x)).isEqualTo(CdclSolver.SAT));
    assertThat(lcg.value(x)).isEqualTo(1);
    // the encoding itself is checked by tableOptimumIsProved; the model of this one is too big for
    // a quick check by RupChecker
    assertThat(proof.toString(StandardCharsets.US_ASCII)).contains("conclusion BOUNDS 1 1");
  }

  @Test
  void regularOptimumIsProved() {
    Store store = new Store();
    // no two 3s in a row
    Fsm fsm = new Fsm();
    FsmState other = new FsmState();
    FsmState three = new FsmState();
    fsm.initState = other;
    fsm.allStates.add(other);
    fsm.allStates.add(three);
    fsm.finalStates.add(other);
    fsm.finalStates.add(three);
    other.transitions.add(new FsmTransition(new IntervalDomain(1, 2), other));
    other.transitions.add(new FsmTransition(new IntervalDomain(3, 3), three));
    three.transitions.add(new FsmTransition(new IntervalDomain(1, 2), other));
    IntVar[] x = new IntVar[5];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 3);
    }
    store.impose(new Regular(fsm, x));
    IntVar obj = new IntVar(store, "obj", -15, 0);
    store.impose(
        new LinearInt(
            new IntVar[] {x[0], x[1], x[2], x[3], x[4], obj},
            new int[] {1, 1, 1, 1, 1, 1},
            "==",
            0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    // 3 2 3 2 3
    assertThat(lcg.value(obj)).isEqualTo(-13);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS -13 -13");
  }

  @Test
  void allDifferentOptimumIsProved() {
    for (int kind = 0; kind < 3; kind++) {
      Store store = new Store();
      IntVar[] x = new IntVar[5];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 1, 5);
      }
      store.impose(
          switch (kind) {
            case 0 -> new Alldistinct(x);
            case 1 -> new Alldiff(x);
            default -> new Alldifferent(x);
          });
      store.impose(new LinearInt(new IntVar[] {x[0], x[1], x[2]}, new int[] {1, 1, 1}, "<=", 7));
      IntVar obj = new IntVar(store, "obj", -100, 0);
      store.impose(
          new LinearInt(
              new IntVar[] {x[0], x[1], x[2], x[3], x[4], obj},
              new int[] {5, 4, 3, 2, 1, 1},
              "==",
              0));
      proof.reset();
      model.reset();
      LcgSolver lcg = withProof(store);
      assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
      // 4 2 1 5 3
      assertThat(lcg.value(obj)).isEqualTo(-44);
      RupChecker checker = new RupChecker();
      assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
      assertThat(checker.conclusion).isEqualTo("BOUNDS -44 -44");
    }
  }

  @Test
  void globalCardinalityOptimumIsProved() {
    Store store = new Store();
    IntVar[] x = new IntVar[6];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 4);
    }
    IntVar[] counters = new IntVar[4];
    for (int v = 0; v < counters.length; v++) {
      counters[v] = new IntVar(store, "c" + (v + 1), v == 3 ? 1 : 0, 2);
    }
    store.impose(new GCC(x, counters));
    IntVar obj = new IntVar(store, "obj", 0, 100);
    store.impose(
        new LinearInt(
            new IntVar[] {x[0], x[1], x[2], x[3], x[4], x[5], obj},
            new int[] {5, 4, 3, 2, 1, 1, -1},
            "==",
            0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    // 1 1 2 2 3 4
    assertThat(lcg.value(obj)).isEqualTo(26);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), pbp)).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 26 26");
    assertThat(pbp).contains("\npol ");
  }

  // the shortest makespan of five tasks on a resource of capacity 3, by the time-indexed encoding
  // of the time table
  @Test
  void cumulativeMakespanIsProved() {
    int[] d = {3, 2, 2, 1, 2};
    int[] r = {2, 1, 2, 1, 2};
    int horizon = 8;
    Store store = new Store();
    IntVar[] s = new IntVar[d.length];
    IntVar[] dur = new IntVar[d.length];
    IntVar[] res = new IntVar[d.length];
    IntVar obj = new IntVar(store, "obj", 0, horizon + 3);
    for (int i = 0; i < d.length; i++) {
      s[i] = new IntVar(store, "s" + i, 0, horizon);
      dur[i] = new IntVar(store, "d" + i, d[i], d[i]);
      res[i] = new IntVar(store, "r" + i, r[i], r[i]);
      store.impose(new LinearInt(new IntVar[] {s[i], obj}, new int[] {1, -1}, "<=", -d[i]));
    }
    store.impose(new CumulativeBasic(s, dur, res, new IntVar(store, "cap", 3, 3)));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(shortestMakespan(d, r, 3, horizon));
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS " + lcg.value(obj) + " " + lcg.value(obj));
  }

  /**
   * Five tasks of length 2 and use 1 start in 0..2 under a capacity of 2: no time point is
   * overloaded by compulsory parts, but the window [0, 4) needs 10 units of energy and gives 8. The
   * energy rules of Cumulative find the failure; the proof sums the load lines of the window with
   * the definitions of the tasks' covering literals and order lines.
   */
  @Test
  void energyOverloadIsRefuted() {
    Store store = new Store();
    int n = 5;
    IntVar[] s = new IntVar[n];
    IntVar[] dur = new IntVar[n];
    IntVar[] res = new IntVar[n];
    for (int i = 0; i < n; i++) {
      s[i] = new IntVar(store, "s" + i, 0, 2);
      dur[i] = new IntVar(store, "d" + i, 2, 2);
      res[i] = new IntVar(store, "r" + i, 1, 1);
    }
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.impose(new Cumulative(s, dur, res, new IntVar(store, "cap", 2, 2)));
    assertThat(store.consistency()).isFalse();
    LcgSolver.proveRootFailure(store, rootTrail, model, proof);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  @Test
  void energyOfTasksSharingAStartIsRefuted() {
    // two tasks start at x0, so under x0 in 1..2 they and the task at x3 in 1..2 need energy 6 in
    // 1..3, but the energy step gave up on a start in two places (fuzz seed 40273238). The two
    // tasks at x0 overlap whatever x0 is, so the root propagation fails, and the proof derives it
    // from the root trail, as under FlatZinc's --proof
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 3);
    IntVar x3 = values(store, "x3", 0, 1, 2, 4);
    IntVar x4 = values(store, "x4", 0, 1, 4);
    IntVar x5 = new IntVar(store, "x5", 1, 2);
    IntVar one = new IntVar(store, "one", 1, 1);
    IntVar two = new IntVar(store, "two", 2, 2);
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.impose(new AbsXeqY(x5, x3));
    store.impose(
        new Cumulative(
            new IntVar[] {x0, x0, x3},
            new IntVar[] {one, one, one},
            new IntVar[] {two, two, two},
            two));
    LcgSolver lcg = withProof(store, rootTrail);
    assertThat(lcg.minimize(x4)).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS INF INF");
  }

  @Test
  void tasksSharingAStartBeyondTheLimitAreRefuted() {
    // two tasks of use 2 start at x4 under a limit of 2: they overlap at x4 whatever it is, but no
    // window of the time table is overloaded by energy, so the failure needs a step per value of
    // x4 (proof fuzz seed 75817982); the root propagation now finds that overlap, and the proof
    // derives it from the root trail, with a step per value of x4
    Store store = new Store();
    IntVar x0 = values(store, "x0", 1, 3);
    IntVar x1 = values(store, "x1", 1, 3);
    IntVar x2 = new IntVar(store, "x2", 0, 3);
    IntVar x3 = values(store, "x3", -1, 3);
    IntVar x4 = new IntVar(store, "x4", -1, 4);
    IntVar x6 = values(store, "x6", 0, 1, 3);
    IntVar one = new IntVar(store, "one", 1, 1);
    IntVar two = new IntVar(store, "two", 2, 2);
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.impose(new AlldifferentExceptZero(new IntVar[] {x2, x0, x6}));
    store.impose(
        new Cumulative(
            new IntVar[] {x4, x4, x2},
            new IntVar[] {one, two, two},
            new IntVar[] {two, two, two},
            two));
    store.impose(new Max(new IntVar[] {x4, x3, x3}, x0));
    store.impose(new CountBounds(new IntVar[] {x1, x0}, 2, 0, 1));
    LcgSolver lcg = withProof(store, rootTrail);
    assertThat(lcg.minimize(x1)).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS INF INF");
  }

  // random tasks under Cumulative with its default rules and a capacity to minimise: some reasons
  // of time-table edge finding and disjunctive reasoning were no rup steps for the proof's load
  // lines (RupChecker rejected 10 of 400 such seeds, this one in 0.2 s; VeriPB rectangle-packing
  // rpp21 and rpp30 and pillars-and-planks p-d12), so a proof turns those two rules off
  @Test
  void timeTableEnergyRulesAreOffUnderProof() {
    Random random = new Random(5276);
    int n = 8 + random.nextInt(7);
    int horizon = 10 + random.nextInt(8);
    Store store = new Store();
    IntVar[] s = new IntVar[n];
    IntVar[] dur = new IntVar[n];
    IntVar[] res = new IntVar[n];
    IntVar cap = new IntVar(store, "cap", 1, 8);
    for (int i = 0; i < n; i++) {
      int d = 1 + random.nextInt(6);
      int r = 1 + random.nextInt(4);
      s[i] = new IntVar(store, "s" + i, 0, horizon);
      dur[i] = new IntVar(store, "d" + i, d, d);
      res[i] = new IntVar(store, "r" + i, r, r);
      store.impose(new LinearInt(new IntVar[] {s[i]}, new int[] {1}, "<=", horizon + 1 - d));
    }
    store.impose(new Cumulative(s, dur, res, cap));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(cap)).isEqualTo(CdclSolver.SAT);
    assertThat(new RupChecker().check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
  }

  // an equality fails once the gcd of its free weights (3) does not divide the rest (here once v0
  // = 8 and z = 1), which no rup step derives from its row: a LinearInt under a proof does not use
  // the rule (RupChecker rejected the step of that failure)
  @Test
  void linearGcdFailureIsOffUnderProof() {
    Store store = new Store();
    IntVar v0 = new IntVar(store, "v0", 7, 110);
    IntVar v1 = new IntVar(store, "v1", 4, 107);
    IntVar v2 = new IntVar(store, "v2", -8, 95);
    IntVar z = new IntVar(store, "z", 0, 2);
    store.impose(new XneqY(v0, v1));
    store.impose(new LinearInt(new IntVar[] {v0, v2, v1, z}, new int[] {9, 6, -6, -1}, "==", -2));
    store.impose(new XneqC(z, 0));
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.SAT);
    assertThat(new RupChecker().check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
  }

  // in the order of FlatZinc's --proof: the store logs a proof before the constraints are imposed,
  // and the proof derives their root propagation; 6a - 6b = 1 does not fail by the gcd of the free
  // weights, which no rup step derives, but once the bounds have crept to meet
  @Test
  void linearGcdFailureAtRootIsDerived() {
    Store store = new Store();
    store.setProofLogging(true);
    IntVar a = new IntVar(store, "a", 0, 100);
    IntVar b = new IntVar(store, "b", 0, 100);
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.impose(new LinearInt(new IntVar[] {a, b}, new int[] {6, -6}, "==", 1));
    assertThat(store.consistency()).isFalse();
    LcgSolver.proveRootFailure(store, rootTrail, model, proof);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  // the capacity 241..243 is no multiple of the gcd 4 of the weights: Knapsack rounds the capacity
  // to the gcd after eight passes, which no rup step derives from its rows, so a Knapsack under a
  // proof does not round and fails by its bounds
  // 2x - 2y = 1 has no integer solution, which the gcd of the free weights tells and no rup step
  // over the row derives: under a proof b <=> 2x - 2y = 1 is not set to 0 (nor b <=> 2x - 2y != 1
  // to 1) by the gcd, as the equality does not fail by it; the root set b and the proof had no
  // derivation of it (RupChecker rejected the step, as for the reified rows of --proof --lcg on)
  @Test
  void linearGcdDisentailmentIsOffUnderProof() {
    for (String rel : new String[] {"==", "!="}) {
      model.reset();
      proof.reset();
      Store store = new Store();
      store.setProofLogging(true);
      IntVar x = new IntVar(store, "x", -100, 100);
      IntVar y = new IntVar(store, "y", -100, 100);
      IntVar b = new IntVar(store, "b", 0, 1);
      IntVar cost = new IntVar(store, "cost", -1, 1);
      AtomicTrail rootTrail = new AtomicTrail(store);
      store.impose(new Reified(new LinearInt(new IntVar[] {x, y}, new int[] {2, -2}, rel, 1), b));
      store.impose(rel.equals("==") ? new XplusYeqC(b, cost, 0) : new XeqY(b, cost));
      assertThat(store.consistency()).isTrue();
      LcgSolver lcg = withProof(store, rootTrail);
      assertThat(lcg.minimize(cost)).isEqualTo(CdclSolver.SAT);
      assertThat(lcg.value(b)).isEqualTo(rel.equals("==") ? 0 : 1);
      RupChecker checker = new RupChecker();
      assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).as(rel).isNull();
      assertThat(checker.conclusion)
          .as(rel)
          .isEqualTo(rel.equals("==") ? "BOUNDS 0 0" : "BOUNDS 1 1");
    }
  }

  @Test
  void knapsackGcdRoundingIsOffUnderProof() {
    Store store = new Store();
    IntVar[] q = new IntVar[3];
    for (int i = 0; i < q.length; i++) {
      q[i] = new IntVar(store, "q" + i, 0, 30);
    }
    IntVar capacity = new IntVar(store, "W", 241, 243);
    IntVar profit = new IntVar(store, "P", 0, 100);
    store.impose(
        new Knapsack(new int[] {4, 1, 4}, new int[] {8, 4, 4}, q, capacity, profit)
            .dynamicProgramming(false));
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  // as linearGcdFailureAtRootIsDerived for a Knapsack whose profit 41 the gcd 2 of the profits does
  // not divide: it does not round the profit at the root, which no rup step derives from its rows
  @Test
  void knapsackGcdFailureAtRootIsDerived() {
    Store store = new Store();
    store.setProofLogging(true);
    IntVar[] q = {new IntVar(store, "q0", 0, 20), new IntVar(store, "q1", 0, 20)};
    IntVar capacity = new IntVar(store, "w", 0, 60);
    IntVar profit = new IntVar(store, "p", 41, 41);
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.impose(
        new Knapsack(new int[] {2, 2}, new int[] {1, 2}, q, capacity, profit)
            .dynamicProgramming(false));
    assertThat(store.consistency()).isFalse();
    LcgSolver.proveRootFailure(store, rootTrail, model, proof);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  // random fixed tasks under Cumulative (edge finding and energy rules): every reason is a rup
  // step once its overloaded window is summed, and the optimum is the brute-force one
  @Test
  void edgeFindingMakespanIsProved() {
    Random random = new Random(11);
    for (int run = 0; run < 6; run++) {
      model.reset();
      proof.reset();
      int n = 5;
      int[] d = new int[n];
      int[] r = new int[n];
      for (int i = 0; i < n; i++) {
        d[i] = 1 + random.nextInt(3);
        r[i] = 1 + random.nextInt(3);
      }
      int horizon = 9;
      Store store = new Store();
      IntVar[] s = new IntVar[n];
      IntVar[] dur = new IntVar[n];
      IntVar[] res = new IntVar[n];
      IntVar obj = new IntVar(store, "obj", 0, horizon + 3);
      for (int i = 0; i < n; i++) {
        s[i] = new IntVar(store, "s" + i, 0, horizon);
        dur[i] = new IntVar(store, "d" + i, d[i], d[i]);
        res[i] = new IntVar(store, "r" + i, r[i], r[i]);
        store.impose(new LinearInt(new IntVar[] {s[i], obj}, new int[] {1, -1}, "<=", -d[i]));
      }
      Cumulative cumulative = new Cumulative(s, dur, res, new IntVar(store, "cap", 3, 3));
      cumulative.doEdgeFind(true);
      store.impose(cumulative);
      LcgSolver lcg = withProof(store);
      assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
      assertThat(lcg.value(obj)).isEqualTo(shortestMakespan(d, r, 3, horizon));
      RupChecker checker = new RupChecker();
      assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII)))
          .as("run " + run)
          .isNull();
    }
  }

  // variable durations and resource uses, from 0: three tasks under a capacity of 3 that should
  // start early, use much and run long but for the last one, which starts late, uses more than
  // the capacity and so has length 0; the solutions logged fix every literal of the encoding
  @Test
  void cumulativeOfVariableTasksIsProved() {
    int n = 3;
    int[] weight = {1, 2, -1};
    Store store = new Store();
    IntVar[] s = new IntVar[n];
    IntVar[] dur = new IntVar[n];
    IntVar[] res = new IntVar[n];
    IntVar[] terms = new IntVar[3 * n + 1];
    int[] w = new int[3 * n + 1];
    for (int i = 0; i < n; i++) {
      s[i] = new IntVar(store, "s" + i, 0, 4);
      dur[i] = new IntVar(store, "d" + i, 0, 2);
      res[i] = new IntVar(store, "r" + i, i == 0 ? 2 : i == n - 1 ? 3 : 0, i == n - 1 ? 5 : 3);
      terms[3 * i] = s[i];
      w[3 * i] = weight[i];
      terms[3 * i + 1] = dur[i];
      w[3 * i + 1] = i == n - 1 ? 3 : -3;
      terms[3 * i + 2] = res[i];
      w[3 * i + 2] = -2;
    }
    IntVar obj = new IntVar(store, "obj", -100, 100);
    terms[3 * n] = obj;
    w[3 * n] = -1;
    store.impose(new LinearInt(terms, w, "==", 0));
    store.impose(new CumulativeBasic(s, dur, res, new IntVar(store, "cap", 3, 3)));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    // every start, duration and use, by enumeration
    int best = Integer.MAX_VALUE;
    int[] x = new int[3 * n];
    for (int k = 0; k < Math.pow(90, n); k++) {
      int rest = k;
      int value = 0;
      for (int i = 0; i < n; i++) {
        x[3 * i] = rest % 5;
        x[3 * i + 1] = rest / 5 % 3;
        x[3 * i + 2] = rest / 15 % 6;
        rest /= 90;
        value += weight[i] * x[3 * i] + (i == n - 1 ? 3 : -3) * x[3 * i + 1] - 2 * x[3 * i + 2];
      }
      boolean fits = x[2] >= 2 && x[2] <= 3 && x[5] <= 3 && x[3 * n - 1] >= 3;
      for (int t = 0; t < 7 && fits; t++) {
        int load = 0;
        for (int i = 0; i < n; i++) {
          load += x[3 * i] <= t && t < x[3 * i] + x[3 * i + 1] ? x[3 * i + 2] : 0;
        }
        fits = load <= 3;
      }
      if (fits) {
        best = Math.min(best, value);
      }
    }
    assertThat(lcg.value(obj)).isEqualTo(best);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS " + best + " " + best);
  }

  // two tasks of length 0, one at its latest start and one at its earliest: the solution logged
  // fixes the literals of both at their starts (fuzz seed 1739)
  @Test
  void cumulativeTasksOfLengthZeroAreFixedInTheSolution() {
    Store store = new Store();
    IntVar[] s = {new IntVar(store, "sa", -1, 1), new IntVar(store, "sb", 1, 5)};
    IntVar[] dur = {new IntVar(store, "da", 0, 1), new IntVar(store, "db", 0, 2)};
    IntVar[] res = {new IntVar(store, "ra", 2, 4), new IntVar(store, "rb", 1, 1)};
    store.impose(new CumulativeBasic(s, dur, res, new IntVar(store, "cap", 2, 2)));
    IntVar obj = new IntVar(store, "obj", -20, 20);
    store.impose(
        new LinearInt(
            new IntVar[] {s[0], dur[0], res[0], s[1], dur[1], obj},
            new int[] {-1, 1, 1, 1, 1, -1},
            "==",
            0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(2);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 2 2");
  }

  // the shortest makespan over every start from 0 to horizon of each task
  // reified, implied and negated In, AllEqual, AtMost, AtLeast, XorBool and AndBoolSimple, and
  // AbsXeqY, MaxSimple, MinSimple and OrBoolSimple, against the optimum of a depth-first search
  @Test
  void reifiedNonLinearConstraintsAreProved() {
    optimaAreProved(12, VeriPbProofTest::mixedModel);
  }

  // if b then y = z else y = 0, with 0 a hole of y: the root propagation sets b, and the proof
  // derives it only if the else branch states the value literal of y (its bounds allow 0)
  @Test
  void reifiedEqualityOfDisjointDomainsIsDerived() {
    // b <=> x = y with x in 2..3 and y in {1, 4..6}: the root propagation sets b to 0, and the
    // proof derives it only if the equality bounds y to the range of x (the sum alone is two bounds
    // and the holes of y hide that no value of y is in 2..3)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 2, 3);
    IntVar y = new IntVar(store, "y", 1, 6);
    for (int v = 2; v <= 3; v++) {
      y.domain.inComplement(0, y, v);
    }
    IntVar b = new IntVar(store, "b", 0, 1);
    // attached after the variables: the model states their domains before the root propagation
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.imposeWithConsistency(new Reified(new XeqY(x, y), b));
    assertThat(b.max()).isZero();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setRootTrail(rootTrail);
    lcg.setProof(model, proof);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(pbp).contains("root changes derived, 0 taken into");
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void lateVariableFirstChangedInADiveKeepsItsRootDomain() {
    // FlatZinc's --proof attaches the root trail before the constraints are imposed, and a probe
    // such as Solve.checkSchedule (from maxSatHint) dives at the root level + 1 while it records:
    // a variable created after the trail, whose LazyBitSetDomain the dive changed first, was
    // stated with the dive's domain y >= 88, which the logged optimum y = 0 violates
    // (pattern_set_mining_k1 hepatitis under --proof --lcg on -f)
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 200);
    AtomicTrail rootTrail = new AtomicTrail(store);
    IntVar y = new IntVar(store, "y", 0, 200);
    assertThat(y.dom()).isInstanceOf(LazyBitSetDomain.class);
    store.imposeWithConsistency(new LinearInt(new IntVar[] {y, a}, new int[] {1, 1}, ">=", 91));
    int root = store.level;
    store.setLevel(root + 1);
    a.domain.inMax(store.level, a, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isEqualTo(88);
    store.removeLevel(root + 1);
    store.setLevel(root);
    LcgSolver lcg = withProof(store, rootTrail);
    assertThat(lcg.minimize(y)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(y)).isZero();
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 0 0");
  }

  @Test
  void sumIntoAHoleIsDerived() {
    // d = z - x with x in 1..2 and z in {-1, 0, 2, 3}, a = |d|: fuzz seed 2010858
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 2);
    IntVar z = new IntVar(store, "z", -1, 0);
    z.addDom(2, 3);
    IntVar d = new IntVar(store, "d", -3, 2);
    IntVar a = new IntVar(store, "a", 0, 3);
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.imposeWithConsistency(new XplusYeqZ(x, d, z));
    store.imposeWithConsistency(new AbsXeqY(d, a));
    LcgSolver lcg = new LcgSolver(store);
    lcg.setRootTrail(rootTrail);
    lcg.setProof(model, proof);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void sumWithARepeatedVariableIsDerived() {
    // sum([z, x, w, y]) = z is x + w + y = 0, where x = -1 and w = 0 need y = 1, a hole of y:
    // the bound lemmas of the row were skipped for the repeated z (fuzz seed 4000226)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1, -1);
    x.addDom(1, 2);
    IntVar y = new IntVar(store, "y", -1, 0);
    y.addDom(2, 2);
    IntVar z = new IntVar(store, "z", 1, 1);
    z.addDom(3, 3);
    IntVar v = new IntVar(store, "v", 0, 3);
    IntVar w = new IntVar(store, "w", 0, 0);
    w.addDom(2, 2);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Sum(new IntVar[] {z, x, w, y}, z));
    store.impose(new LinearInt(new IntVar[] {y, v, z}, new int[] {2, 3, -1}, ">=", 3));
    store.impose(new Alldifferent(new IntVar[] {y, v}));
    store.impose(new Reified(new XlteqY(z, w), b));
    assertThat(store.consistency()).isTrue();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void countIntoAHoleOfItsCounterIsDerived() {
    // the count of 2 in [x3, x6, x4, x1] goes to 2 when x1 = 2 > x4 = 1, a hole of the counter
    // c in {0, 1, 3}: the flow of the cardinality lines sees 0..3 only (fuzz seed 3001554)
    Store store = new Store();
    IntVar x0 = values(store, "x0", 1, 2, 4);
    IntVar x1 = values(store, "x1", 0, 2, 3, 4);
    IntVar x3 = values(store, "x3", 1, 2);
    IntVar x4 = values(store, "x4", 1, 2);
    IntVar x5 = values(store, "x5", 1, 2);
    IntVar x6 = values(store, "x6", -1, 0, 1, 2, 3);
    IntVar c = values(store, "c", 0, 1, 3);
    IntVar d = values(store, "d", 0, 1, 2, 3);
    store.impose(new CountValues(new IntVar[] {x6, x3}, new IntVar[] {x0, x5}, new int[] {2, 0}));
    store.impose(new XgtY(x1, x4));
    store.impose(
        new CountValues(new IntVar[] {x3, x6, x4, x1}, new IntVar[] {c, d}, new int[] {2, 0}));
    assertThat(store.consistency()).isTrue();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void rowRefutedByValuesIsDerived() {
    // x0 = 0 and x1 = 1 leave 3 x3 + 3 x4 - 2 x2 = 1, where 1 + 2 x2 is 1 or 7 for x2 in {0, 3}:
    // no multiple of 3, while every bound has a support (LinearIntDom, fuzz seed 4008078)
    Store store = new Store();
    IntVar x0 = values(store, "x0", 0, 1, 3);
    IntVar x1 = values(store, "x1", 1, 2);
    IntVar x2 = values(store, "x2", -1, 0, 3);
    IntVar x3 = values(store, "x3", 1, 3, 4);
    IntVar x4 = values(store, "x4", -1, 0, 1, 2, 3);
    IntVar x5 = values(store, "x5", 1, 3);
    store.impose(
        new LinearIntDom(new IntVar[] {x3, x0, x4, x1, x2}, new int[] {3, 1, 3, -2, -2}, "==", -1));
    store.impose(new Increasing(new IntVar[] {x5, x1}));
    assertThat(store.consistency()).isTrue();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(x1)).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void reifiedDisequalityUnderNotBIsDerived() {
    // not b holds 2 x1 + 2 x2 - x3 = 4, which x3 = 1 refutes by parity: the bounds of the negated
    // row under not b were not written (fuzz seed 4038106)
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", 0, 4);
    IntVar x2 = values(store, "x2", -1, 0, 1, 3);
    IntVar x3 = values(store, "x3", 1, 4);
    IntVar x5 = new IntVar(store, "x5", -1, 4);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new XplusYeqZ(x1, x3, x5));
    store.impose(
        new Reified(new LinearInt(new IntVar[] {x1, x2, x3}, new int[] {2, 2, -1}, "!=", 4), b));
    assertThat(store.consistency()).isTrue();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(x1)).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void clauseOverAVariableNarrowedToZeroOneAtTheRootIsWritten() {
    // x in 0..6 is 0/1 after the root propagation when the clause x = 1 or y = 0 is added, but the
    // model states x over 0..6 before that propagation: writing the clause threw "x::{0..1} is
    // not a 0/1 variable" (MiniZinc fuzz seed 2029932, --proof)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 6);
    IntVar y = new IntVar(store, "y", 0, 1);
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.imposeWithConsistency(new XlteqC(x, 1));
    LcgSolver lcg = new LcgSolver(store);
    lcg.setRootTrail(rootTrail);
    lcg.setProof(model, proof);
    lcg.addClause(new IntVar[] {x}, new IntVar[] {y});
    lcg.addClause(new IntVar[] {y}, new IntVar[0]);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
    assertThat(x.value()).isOne();
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void countOfARepeatedVariableIntoAHoleIsDerived() {
    // x4 = 1 fixes x0 = 0, so the count of 1 in [x0, x4, x0] is 1, a hole of c in {0, 2, 3}: the
    // bounds of c were not written for a list holding x0 twice, one term of weight 2 in the row
    // (fuzz seed 57069766, repeated variables)
    Store store = new Store();
    IntVar x0 = values(store, "x0", 0, 1, 3);
    IntVar x4 = new IntVar(store, "x4", 1, 2);
    IntVar c = values(store, "c", 0, 2, 3);
    store.impose(new ElementIntegerFast(x4, new int[] {0, 3}, x0, 0));
    store.impose(new Count(new IntVar[] {x0, x4, x0}, c, 1));
    assertThat(store.consistency()).isTrue();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void countIntoAHoleOfACountIsDerived() {
    // x1 = -1 and x2 = 2 count one 2, a hole of the counter c in {0, 2}: the row of Count counts
    // value literals, which unit propagation does not round into c's order literals (fuzz seed
    // 2047046)
    Store store = new Store();
    IntVar c = values(store, "c", 0, 2);
    IntVar x1 = values(store, "x1", -1, 2, 3, 4);
    IntVar x2 = new IntVar(store, "x2", -1, 3);
    IntVar x4 = new IntVar(store, "x4", 1, 3);
    IntVar x5 = new IntVar(store, "x5", 0, 3);
    IntVar obj = new IntVar(store, "obj", -30, -13);
    obj.addDom(-11, 4);
    obj.addDom(6, 30);
    store.impose(new Count(new IntVar[] {x1, x2}, c, 2));
    store.impose(new XplusClteqZ(x2, 1, x4));
    store.impose(new LinearInt(new IntVar[] {x5, x2, x1, obj}, new int[] {1, -1, 1, -1}, "==", 0));
    assertThat(store.consistency()).isTrue();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  // self-counting cardinalities as the FlatZinc front end posts them under --proof (the magic
  // sequences of nmseq): x[i] counts the value i in x through a copy of x[i] linked by an equality,
  // and some counters are other variables
  @Test
  void selfCountingCardinalitiesAreProved() {
    optimaAreProved(
        SELF_COUNTING_SEEDS,
        (store, random) -> {
          int n = 4 + random.nextInt(3);
          IntVar[] x = new IntVar[n];
          for (int i = 0; i < n; i++) {
            x[i] = new IntVar(store, "x" + i, 0, n - 1);
            if (random.nextBoolean()) {
              x[i].domain.in(store.level, x[i], x[i].domain.subtract(random.nextInt(n)));
            }
          }
          IntVar[] counters = new IntVar[n];
          for (int i = 0; i < n; i++) {
            counters[i] = new IntVar(store, "c" + i, 0, n);
            if (random.nextInt(3) != 0) {
              store.impose(new XeqY(x[i], counters[i]));
            }
          }
          store.impose(new GCC(x, counters, 0));
          IntVar obj = new IntVar(store, "obj", -100, 100);
          IntVar[] terms = Arrays.copyOf(x, n + 1);
          terms[n] = obj;
          int[] w = new int[n + 1];
          for (int i = 0; i < n; i++) {
            w[i] = random.nextInt(7) - 3;
          }
          w[n] = -1;
          store.impose(new LinearInt(terms, w, "==", 0));
          return obj;
        });
  }

  @Test
  void gccCountsWithHolesAreSplit() {
    // x0 = -1 leaves x1, x2 and x4 to values 0..2 with counts g1, g2 in {0, 2, 3} and g3 in
    // {0, 3}: only 2 three times fits, which the flow over the counts' intervals 0..3 misses
    // (fuzz seed 5043342)
    Store store = new Store();
    IntVar x0 = values(store, "x0", -1, 2);
    IntVar x1 = values(store, "x1", 0, 1, 2, 4);
    IntVar x2 = values(store, "x2", 0, 2);
    IntVar x3 = values(store, "x3", -1, 0, 1, 2, 4);
    IntVar x4 = values(store, "x4", 1, 2, 4);
    IntVar x5 = values(store, "x5", 0, 2, 3, 4);
    IntVar g0 = values(store, "g0", 0, 1, 2, 3);
    IntVar g1 = values(store, "g1", 0, 2, 3);
    IntVar g2 = values(store, "g2", 0, 2, 3);
    IntVar g3 = values(store, "g3", 0, 3);
    IntVar g4 = values(store, "g4", 0, 1, 3);
    store.impose(new GCC(new IntVar[] {x1, x2, x0, x4}, new IntVar[] {g0, g1, g2, g3, g4}, -1));
    store.impose(new ElementInteger(x3, new int[] {3, -1, 1, -1}, x5, 0));
    assertThat(store.consistency()).isTrue();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(x2)).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void gccCounterBoundsBoundTheSplit() {
    // x2 = x0 = -1 make count(-1) 3 of {0, 1, 3}, which the counter's bound lemmas give; the split
    // on the counters' values ignored them and ran out of cases on 0 and 1 (fuzz seed 41677534)
    Store store = new Store();
    IntVar x0 = values(store, "x0", -1, 0, 1, 2);
    IntVar x1 = values(store, "x1", -1, 1, 2, 3, 4);
    IntVar x2 = values(store, "x2", -1, 2, 3, 4);
    IntVar x3 = values(store, "x3", 1, 2);
    IntVar g0 = values(store, "g0", 0, 1, 3);
    IntVar g1 = values(store, "g1", 0, 3);
    IntVar g2 = values(store, "g2", 0, 2, 3);
    IntVar g3 = values(store, "g3", 0, 2, 3);
    IntVar g4 = values(store, "g4", 0, 2, 3);
    store.impose(new GCC(new IntVar[] {x2, x1, x0, x3}, new IntVar[] {g0, g1, g2, g3, g4}, -1));
    store.impose(new SumInt(new IntVar[] {x0, x0, x2}, "<=", x3));
    assertThat(store.consistency()).isTrue();
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void reifiedRowUnderARootFixedBIsDerived() {
    // b = 0 at the root (b -> x5 = 1 with 1 not in x5) holds 2 x1 + 2 x5 - x0 = 5, which has no
    // solution by parity, but b is in no reason (fuzz seed 6060968)
    Store store = new Store();
    IntVar x0 = values(store, "x0", 0, 4);
    IntVar x1 = values(store, "x1", 1, 3);
    IntVar x5 = values(store, "x5", -1, 0, 2);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Implies(b, new XeqC(x5, 1)));
    store.impose(
        new Reified(new LinearInt(new IntVar[] {x1, x5, x0}, new int[] {2, 2, -1}, "!=", 5), b));
    assertThat(store.consistency()).isTrue();
    assertThat(b.max()).isZero();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(x0)).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS INF INF");
  }

  @Test
  void increasingSumIntoAHoleIsDerived() {
    // x2 = -1 < x0 = 0 < x1 = 3 sum to 2, a hole of s: the clause needs the bounds of the sum's
    // row, which IncreasingSum's reasons did not write (fuzz seed 7000052)
    Store store = new Store();
    IntVar x0 = values(store, "x0", 0, 1, 4);
    IntVar x1 = values(store, "x1", -1, 0, 1, 3);
    IntVar x2 = values(store, "x2", -1, 2);
    IntVar x3 = values(store, "x3", -1, 0, 2, 3, 4);
    IntVar x4 = values(store, "x4", 1, 4);
    IntVar x5 = values(store, "x5", 1, 2, 4);
    IntVar s = values(store, "s", -2, -1, 0, 1, 3, 4, 6, 7, 8);
    IntVar obj = new IntVar(store, "obj", -30, -16);
    obj.addDom(-14, 30);
    store.impose(new Alldiff(new IntVar[] {x3, x4, x0, x5}));
    store.impose(new IncreasingSum(new IntVar[] {x2, x0, x1}, s, true));
    store.impose(new LinearInt(new IntVar[] {x5, x3, x1}, new int[] {1, 2, -1}, "!=", 1));
    store.impose(new LinearInt(new IntVar[] {x2, x5, x3, obj}, new int[] {2, -2, 1, -1}, "==", 0));
    assertThat(store.consistency()).isTrue();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void increasingSumRowUsesTheBoundsOfTheChain() {
    // x1 >= 2 and x3 <= 2 fix x2 = 2 along the chain, so the sum 6 falls in a hole of s; the row's
    // bounds over the reason's domains alone, without the chain, left literals of x2 in the lemmas
    // and the failure clause was not derived (fuzz seed 49430381)
    Store store = new Store();
    IntVar x0 = values(store, "x0", 0, 2);
    IntVar x1 = values(store, "x1", -1, 1, 2);
    IntVar x2 = values(store, "x2", -1, 0, 1, 2, 3);
    IntVar x3 = values(store, "x3", -1, 0, 1, 2, 4);
    IntVar s = values(store, "s", -2, -1, 0, 1, 2, 3, 4, 5, 7, 8);
    IntVar c0 = values(store, "c0", 0, 3);
    IntVar c1 = values(store, "c1", 0, 1, 3);
    store.impose(new IncreasingSum(new IntVar[] {x1, x2, x3}, s, false));
    store.impose(
        new CountValues(new IntVar[] {x3, x1, x0, x2}, new IntVar[] {c0, c1}, new int[] {2, 0}));
    assertThat(store.consistency()).isTrue();
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  private static IntVar values(Store store, String name, int... values) {
    IntVar x = new IntVar(store, name);
    for (int v : values) {
      x.addDom(v, v);
    }
    return x;
  }

  @Test
  void reifiedRowWithNoIntegerSolutionIsDerived() {
    // b <=> -3 x = -4 has no integer x, so the root sets b to 0: the proof needs the bounds of x
    // under b, since unit propagation over 3 times the order literals does not round (fuzz seed
    // 2011548); with and without holes in x
    for (boolean holes : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", -3, 5);
      if (holes) {
        x.domain.inComplement(0, x, -2);
        x.domain.inComplement(0, x, 4);
      }
      IntVar b = new IntVar(store, "b", 0, 1);
      AtomicTrail rootTrail = new AtomicTrail(store);
      store.imposeWithConsistency(
          new Reified(new XmulCeqZ(x, -3, new IntVar(store, "c", -4, -4)), b));
      assertThat(b.max()).isZero();
      ByteArrayOutputStream opb = new ByteArrayOutputStream();
      ByteArrayOutputStream pbp = new ByteArrayOutputStream();
      LcgSolver lcg = new LcgSolver(store);
      lcg.setRootTrail(rootTrail);
      lcg.setProof(opb, pbp);
      assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
      assertThat(
              new RupChecker()
                  .check(
                      opb.toString(StandardCharsets.US_ASCII),
                      pbp.toString(StandardCharsets.US_ASCII)))
          .as("holes %b", holes)
          .isNull();
    }
  }

  @Test
  void channelOrderBoundPastAHoleIsDerived() {
    // b <=> x > -1 and b <=> x <= 0 with 0 a hole of x: the channel fails under b, but unit
    // propagation over the order literals of x does not see x >= 1 under b (fuzz seed 16683190)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1, 4);
    x.domain.inComplement(0, x, 0);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(
        new ChannelOrder(
            x, new IntVar[] {b, b, b}, new int[] {-1, 0, 2}, new boolean[] {false, true, false}));
    ByteArrayOutputStream opb = new ByteArrayOutputStream();
    ByteArrayOutputStream pbp = new ByteArrayOutputStream();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(opb, pbp);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(
            checker.check(
                opb.toString(StandardCharsets.US_ASCII), pbp.toString(StandardCharsets.US_ASCII)))
        .isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  @Test
  void channelOrderItemsOfTheSameBooleanAreJoined() {
    // b <=> x > 1 and b <=> x <= 1 fail under b without a hole: the model states each item as a
    // sum of the order literals of x under b, and unit propagation does not join two of them
    // (fuzz seed 17211274)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1, 4);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(
        new ChannelOrder(
            x, new IntVar[] {b, b, b}, new int[] {1, 1, 2}, new boolean[] {false, true, false}));
    ByteArrayOutputStream opb = new ByteArrayOutputStream();
    ByteArrayOutputStream pbp = new ByteArrayOutputStream();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(opb, pbp);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(
            checker.check(
                opb.toString(StandardCharsets.US_ASCII), pbp.toString(StandardCharsets.US_ASCII)))
        .isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  @Test
  void countWithAHoleOfTheCounterInTheReasonIsDerived() {
    // a = 1 removes 1 from b and k (all different except 0), which pins the count of 1 in [a, b]
    // to 1 while 1 is a hole of k: the failure of the count needs the bounds of k, which unit
    // propagation over the value literals does not round (fuzz seed 20790780)
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 1, 2);
    IntVar b = new IntVar(store, "b", 0, 2);
    IntVar k = new IntVar(store, "k", 0, 2);
    store.impose(new AlldifferentExceptZero(new IntVar[] {b, a, k}));
    store.impose(new Count(new IntVar[] {a, b}, k, 1));
    ByteArrayOutputStream opb = new ByteArrayOutputStream();
    ByteArrayOutputStream pbp = new ByteArrayOutputStream();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(opb, pbp);
    assertThat(lcg.minimize(a)).isEqualTo(CdclSolver.SAT);
    RupChecker checker = new RupChecker();
    assertThat(
            checker.check(
                opb.toString(StandardCharsets.US_ASCII), pbp.toString(StandardCharsets.US_ASCII)))
        .isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 2 2");
  }

  @Test
  void reifiedNegationOfARowWithoutIntegerSolutionIsDerived() {
    // b <=> not (2 x0 + 2 x1 - x5 != 2) with x5 in {1, 3}: the row has no solution by parity, and
    // the proof needs its bounds under b through the negation (fuzz seed 28841615)
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 2);
    IntVar x1 = new IntVar(store, "x1", 0, 4);
    x1.domain.inComplement(0, x1, 1);
    IntVar x2 = new IntVar(store, "x2", 0, 4);
    x2.domain.inComplement(0, x2, 2);
    x2.domain.inComplement(0, x2, 3);
    IntVar x3 = new IntVar(store, "x3", 1, 3);
    x3.domain.inComplement(0, x3, 2);
    IntVar x4 = new IntVar(store, "x4", -1, 4);
    x4.domain.inComplement(0, x4, 1);
    IntVar x5 = new IntVar(store, "x5", 1, 3);
    x5.domain.inComplement(0, x5, 2);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar obj = new IntVar(store, "obj", -30, 30);
    store.impose(
        new Reified(
            new Not(new LinearInt(new IntVar[] {x0, x1, x5}, new int[] {2, 2, -1}, "!=", 2)), b));
    store.impose(new XmulCeqZ(x1, 0, x4));
    store.impose(new Reified(new XplusYlteqZ(x0, x3, x2), b));
    store.impose(new LinearInt(new IntVar[] {x5, x2, x4, obj}, new int[] {2, -1, 1, -1}, "==", 0));
    ByteArrayOutputStream opb = new ByteArrayOutputStream();
    ByteArrayOutputStream pbp = new ByteArrayOutputStream();
    LcgSolver lcg = new LcgSolver(store);
    lcg.sat().setExternalReasonKeep(1 + (int) (28841615L % 3));
    lcg.setProof(opb, pbp);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    RupChecker checker = new RupChecker();
    assertThat(
            checker.check(
                opb.toString(StandardCharsets.US_ASCII), pbp.toString(StandardCharsets.US_ASCII)))
        .isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS -2 -2");
  }

  @Test
  void conditionalSelectOfAConstantHoleIsDerived() {
    Store store = new Store();
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar z = new IntVar(store, "z", -5, 5);
    IntVar y = new IntVar(store, "y", -5, 5);
    for (int v : new int[] {-2, 0, 1, 2}) {
      z.domain.inComplement(0, z, v);
      y.domain.inComplement(0, y, v);
    }
    IntVar[] branches = {z, new IntVar(store, 0, 0)};
    IntVar[] conditions = {b, new IntVar(store, 1, 1)};
    // attached after the variables: the model states their domains before the root propagation
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.imposeWithConsistency(new ConditionalSelect(conditions, branches, y));
    assertThat(b.min()).isEqualTo(1);
    LcgSolver lcg = new LcgSolver(store);
    lcg.setRootTrail(rootTrail);
    lcg.setProof(model, proof);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(pbp).contains("root changes derived, 0 taken into");
    assertThat(new RupChecker().check(opb(), pbp)).isNull();
  }

  @Test
  void conditionalSelectWithEveryBranchInAHoleIsDerived() {
    // obj = -y <= -1 needs y in 1..2, which the branches x1, x2 in {0, 3} cannot equal, so b0 = 1;
    // unit propagation does not try each of them selected, so "b0 or y <= 0" needs a lemma per
    // branch (fuzz seed 16953129); b0 = 1 then fails through x0 + 4 b0 <= 3
    Store store = new Store();
    IntVar[] b = new IntVar[3];
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
      x[i] = new IntVar(store, "x" + i, i == 0 ? -1 : 0, 3);
      if (i > 0) {
        x[i].domain.inComplement(0, x[i], 1);
        x[i].domain.inComplement(0, x[i], 2);
      }
    }
    IntVar y = new IntVar(store, "y", -1, 2);
    IntVar obj = new IntVar(store, "obj", -10, 10);
    store.impose(new ConditionalSelect(b, x, y));
    store.impose(new LinearInt(new IntVar[] {x[0], b[0]}, new int[] {1, 4}, "<=", 3));
    store.impose(new LinearInt(new IntVar[] {y, obj}, new int[] {1, 1}, "==", 0));
    ByteArrayOutputStream opb = new ByteArrayOutputStream();
    ByteArrayOutputStream pbp = new ByteArrayOutputStream();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setProof(opb, pbp);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    RupChecker checker = new RupChecker();
    assertThat(
            checker.check(
                opb.toString(StandardCharsets.US_ASCII), pbp.toString(StandardCharsets.US_ASCII)))
        .isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 0 0");
  }

  // y = x[k] for the first k with b[k] = 1 (if_then_else_int), over branches with holes
  @Test
  void conditionalSelectIsProved() {
    optimaAreProved(
        12,
        (store, random) -> {
          int n = 3 + random.nextInt(2);
          IntVar[] b = new IntVar[n];
          IntVar[] x = new IntVar[n];
          for (int i = 0; i < n; i++) {
            b[i] = new IntVar(store, "b" + i, 0, 1);
            x[i] = new IntVar(store, "x" + i, -3, 5);
            for (int h = 0; h < 3; h++) {
              x[i].domain.inComplement(0, x[i], random.nextInt(9) - 3);
            }
          }
          IntVar y = new IntVar(store, "y", -2, 4);
          y.domain.inComplement(0, y, random.nextInt(7) - 2);
          store.impose(new ConditionalSelect(b, x, y));
          store.impose(new XneqY(x[0], x[1]));
          IntVar[] terms = Arrays.copyOf(x, 2 * n + 2);
          System.arraycopy(b, 0, terms, n, n);
          terms[2 * n] = y;
          IntVar obj = new IntVar(store, "obj", -500, 500);
          terms[2 * n + 1] = obj;
          int[] w = new int[terms.length];
          for (int i = 0; i < 2 * n + 1; i++) {
            w[i] = random.nextInt(9) - 4;
          }
          w[2 * n + 1] = -1;
          store.impose(new LinearInt(terms, w, "==", 0));
          return obj;
        });
  }

  // x <=lex y or x <lex y over vectors with holes, twice, against an objective that pulls them
  // apart
  @Test
  void lexOrderIsProved() {
    optimaAreProved(
        12,
        (store, random) -> {
          int n = 3 + random.nextInt(2);
          IntVar[][] v = new IntVar[3][n];
          for (int k = 0; k < 3; k++) {
            for (int i = 0; i < n; i++) {
              v[k][i] = new IntVar(store, "v" + k + "_" + i, 0, 4);
              v[k][i].domain.inComplement(0, v[k][i], random.nextInt(5));
            }
          }
          store.impose(new LexOrder(v[0], v[1], random.nextBoolean()));
          store.impose(new LexOrder(v[1], v[2], random.nextBoolean()));
          IntVar[] terms = new IntVar[3 * n + 1];
          int[] w = new int[terms.length];
          for (int k = 0; k < 3; k++) {
            for (int i = 0; i < n; i++) {
              terms[k * n + i] = v[k][i];
              w[k * n + i] = (k == 1 ? -1 : 1) * (1 + random.nextInt(3)) * (n - i);
            }
          }
          IntVar obj = new IntVar(store, "obj", -500, 500);
          terms[3 * n] = obj;
          w[3 * n] = -1;
          store.impose(new LinearInt(terms, w, "==", 0));
          return obj;
        });
  }

  // all different except a set of values, over variables with holes, against a random objective
  @Test
  void allDifferentExceptIsProved() {
    optimaAreProved(
        30,
        (store, random) -> {
          int n = 4 + random.nextInt(3);
          IntVar[] x = holeyVariables(store, random, n, 0, n - 2);
          IntervalDomain except = new IntervalDomain(0, 0);
          if (random.nextBoolean()) {
            except.unionAdapt(n - 2, n - 2);
          }
          store.impose(
              random.nextBoolean() && except.getSize() == 1
                  ? new AlldifferentExceptZero(x)
                  : new AlldifferentExcept(x, except));
          return weightedSum(store, random, x);
        });
  }

  // x[0] <= x[1] <= ... (or <) over variables with holes, alone or with a bounded sum
  @Test
  void increasingIsProved() {
    optimaAreProved(
        60,
        (store, random) -> {
          IntVar[] x = holeyVariables(store, random, 4 + random.nextInt(3), 0, 7);
          if (random.nextBoolean()) {
            store.impose(new Increasing(x, random.nextBoolean()));
          } else {
            IntVar sum = new IntVar(store, "sum", 0, 10 + random.nextInt(20));
            store.impose(new IncreasingSum(x, sum, random.nextBoolean()));
          }
          return weightedSum(store, random, x);
        });
  }

  // seq_precede_chain, value_precede_chain and value_precede against an objective that wants high
  // values first
  @Test
  void precedenceChainsAreProved() {
    optimaAreProved(
        40,
        (store, random) -> {
          int n = 5 + random.nextInt(3);
          IntVar[] x = holeyVariables(store, random, n, 0, 4);
          switch (random.nextInt(3)) {
            case 0 -> store.impose(new SeqPrecedeChain(x));
            case 1 -> store.impose(new SeqPrecedeChain(x, new int[] {3, 1, 4}));
            default -> store.impose(new ValuePrecede(2, 0, x));
          }
          return weightedSum(store, random, x);
        });
  }

  // set constraints over sets mirrored as fzn-jacop mirrors them under --lcg, among them reified
  // and negated ones, against an objective over the memberships and the cardinalities
  @Test
  void setConstraintsAreProved() {
    optimaAreProved(
        20,
        (store, random) -> {
          int n = 3 + random.nextInt(2);
          SetVar[] s = new SetVar[n];
          for (int i = 0; i < n; i++) {
            IntervalDomain lub = new IntervalDomain();
            for (int e = 0; e <= 5; e++) {
              if (random.nextInt(6) > 0) {
                lub.unionAdapt(e, e);
              }
            }
            IntervalDomain glb = new IntervalDomain();
            if (random.nextInt(3) == 0 && !lub.isEmpty()) {
              glb.unionAdapt(lub.min(), lub.min());
            }
            s[i] = new SetVar(store, "s" + i, new BoundSetDomain(glb, lub));
          }
          IntVar x = new IntVar(store, "x", 0, 5);
          IntVar k = new IntVar(store, "k", 0, 6);
          IntVar[] b = new IntVar[3];
          for (int i = 0; i < b.length; i++) {
            b[i] = new IntVar(store, "b" + i, 0, 1);
          }
          for (int c = 0; c < 3; c++) {
            int i = random.nextInt(n);
            int j = (i + 1 + random.nextInt(n - 1)) % n;
            int l = (j + 1) % n == i ? (j + 2) % n : (j + 1) % n;
            SetVar p = s[i];
            SetVar q = s[j];
            SetVar r = s[l];
            IntVar bc = b[c % b.length];
            int e = random.nextInt(6);
            switch (random.nextInt(17)) {
              case 0 -> store.impose(new AunionBeqC(p, q, r));
              case 1 -> store.impose(new AintersectBeqC(p, q, r));
              case 2 -> store.impose(new AdiffBeqC(p, q, r));
              case 3 -> store.impose(new AinB(p, q));
              case 4 -> store.impose(new AeqB(p, q));
              case 5 -> store.impose(new Reified(new EinA(e, p), bc));
              case 6 -> store.impose(new Reified(new AinB(p, q), bc));
              case 7 -> store.impose(new Not(new AeqB(p, q)));
              case 8 -> store.impose(new XinA(x, p));
              case 9 -> store.impose(new Reified(new XinA(x, p), bc));
              case 10 -> store.impose(new CardAeqX(p, k));
              case 11 -> store.impose(new AdisjointB(p, q));
              case 12 -> {
                IntDomain[] list = new IntDomain[4];
                for (int t = 0; t < list.length; t++) {
                  list[t] = new IntervalDomain(random.nextInt(3), 2 + random.nextInt(4));
                }
                store.impose(new ElementSet(x, list, p));
              }
              case 13 -> store.impose(new ChannelBoolSet(b, p));
              case 14 ->
                  store.impose(new PartitionSet(new SetVar[] {p, q}, new IntervalDomain(0, 5)));
              case 15 -> store.impose(new Reified(new AeqB(p, q), bc));
              default -> store.impose(new Not(new EinA(e, p)));
            }
          }
          for (SetVar v : s) {
            if (!v.singleton()) {
              store.impose(new SetMirror(v));
            }
          }
          IntVar[] terms =
              Arrays.stream(store.vars, 0, store.size())
                  .filter(IntVar.class::isInstance)
                  .toArray(IntVar[]::new);
          return weightedSum(store, random, terms);
        });
  }

  // a set repeated in a relation (s != s, s not within s, r = p minus p): the encoding stated the
  // violation on each element as the clauses s and not s under its literal, and r = p minus p as
  // the clauses not r or p and not r or not p, which unit propagation does not refute or combine,
  // so the failure of b = 0 or of the negation, and the learnt clauses over r, were no RUP steps
  @Test
  void repeatedSetsInRelationsAreProved() {
    optimaAreProved(
        20,
        (store, random) -> {
          SetVar p = new SetVar(store, "p", new BoundSetDomain(0, 1 + random.nextInt(3)));
          SetVar q = new SetVar(store, "q", new BoundSetDomain(0, 1 + random.nextInt(3)));
          SetVar other = random.nextBoolean() ? p : q;
          IntVar[] b = new IntVar[3];
          for (int i = 0; i < b.length; i++) {
            b[i] = new IntVar(store, "b" + i, 0, 1);
          }
          store.impose(new Reified(new AinB(p, other), b[0]));
          store.impose(new Reified(new AeqB(other, p), b[1]));
          store.impose(new Reified(new AinB(other, p), b[2]));
          if (random.nextInt(4) == 0) {
            store.impose(new Not(new AeqB(p, p)));
          }
          SetVar r = new SetVar(store, "r", new BoundSetDomain(-1, 1));
          store.impose(new AdiffBeqC(p, p, r));
          store.impose(new CardAeqX(q, new IntVar(store, "k", 0, 4)));
          store.impose(new CardAeqX(r, new IntVar(store, "kr", 0, 3)));
          store.impose(new SetMirror(p));
          store.impose(new SetMirror(q));
          store.impose(new SetMirror(r));
          IntVar[] terms =
              Arrays.stream(store.vars, 0, store.size())
                  .filter(IntVar.class::isInstance)
                  .toArray(IntVar[]::new);
          return weightedSum(store, random, terms);
        });
  }

  // the decomposition of a subcircuit that --proof poses, against Subcircuit itself, with an
  // objective over the successors and the nodes left out
  @Test
  void subcircuitDecompositionIsProved() {
    for (int seed = 0; seed < 25; seed++) {
      model.reset();
      proof.reset();
      int[] best = new int[2];
      for (int k = 0; k < 2; k++) {
        Random random = new Random(seed);
        Store store = new Store();
        int n = 4 + random.nextInt(3);
        IntVar[] x = new IntVar[n];
        for (int i = 0; i < n; i++) {
          x[i] = new IntVar(store, "x" + i, 1, n);
          for (int h = 0; h < 2; h++) {
            int v = 1 + random.nextInt(n);
            if (v != i + 1) {
              x[i].domain.inComplement(0, x[i], v);
            }
          }
        }
        store.impose(new Alldistinct(x));
        IntVar obj = weightedSum(store, random, x);
        if (k == 0) {
          store.impose(new Subcircuit(x));
          DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
          search.setPrintInfo(false);
          boolean feasible =
              search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()), obj);
          best[0] = feasible ? search.getCostValue() : Integer.MIN_VALUE;
        } else {
          for (Constraint c : Subcircuit.decomposition(store, x)) {
            store.impose(c);
          }
          LcgSolver lcg = withProof(store);
          int status = lcg.minimize(obj);
          best[1] = status == CdclSolver.SAT ? lcg.value(obj) : Integer.MIN_VALUE;
        }
      }
      assertThat(best[1]).as("seed %d", seed).isEqualTo(best[0]);
      RupChecker checker = new RupChecker();
      assertThat(
              checker.check(
                  opb("subcircuitDecompositionIsProved" + seed),
                  proof.toString(StandardCharsets.US_ASCII)))
          .as("seed %d", seed)
          .isNull();
    }
  }

  // count_values whose variables may take values it does not count: two of them outside the
  // counted values leave the counters at most n - 2, which needs the rest over the value literals
  // (generalized-peacable-queens n9_q5)
  @Test
  void countValuesWithRestIsProved() {
    optimaAreProved(
        40,
        (store, random) -> {
          int n = 5 + random.nextInt(3);
          IntVar[] x = holeyVariables(store, random, n, 1, 4);
          int[] values = {2, 3, 4};
          IntVar[] counter = new IntVar[values.length];
          for (int k = 0; k < counter.length; k++) {
            counter[k] = new IntVar(store, "c" + k, 0, n);
          }
          store.impose(new CountValues(x, counter, values));
          IntVar[] terms = Arrays.copyOf(counter, counter.length + 2);
          terms[counter.length] = x[0];
          terms[counter.length + 1] = x[1];
          return weightedSum(store, random, terms);
        });
  }

  // count_values with tight counters: a reason whose flow cut needs the rest as a node of its own,
  // bounded by the rest, and its line over the other values (generalized-peacable-queens)
  @Test
  void countValuesRestInFlowCutsIsProved() {
    optimaAreProved(
        40,
        (store, random) -> {
          int n = 8 + random.nextInt(3);
          IntVar[] x = holeyVariables(store, random, n, 1, 6);
          int[] values = {2, 3};
          IntVar[] counter = new IntVar[values.length];
          for (int k = 0; k < counter.length; k++) {
            counter[k] = new IntVar(store, "c" + k, 0, n / 2);
          }
          store.impose(new CountValues(x, counter, values));
          IntVar[] terms = Arrays.copyOf(counter, counter.length + 2);
          terms[counter.length] = x[0];
          terms[counter.length + 1] = x[1];
          return weightedSum(store, random, terms);
        });
  }

  // a knapsack without its dynamic program, whose reasons are rows of the two equalities, with
  // the profit maximised under a capacity bound and a side constraint
  @Test
  void knapsackIsProved() {
    optimaAreProved(
        40,
        (store, random) -> {
          int n = 4 + random.nextInt(4);
          IntVar[] q = new IntVar[n];
          for (int i = 0; i < n; i++) {
            q[i] = new IntVar(store, "q" + i, 0, 1 + random.nextInt(3));
          }
          int[] w = new int[n];
          int[] p = new int[n];
          for (int i = 0; i < n; i++) {
            w[i] = 1 + random.nextInt(9);
            p[i] = 1 + random.nextInt(9);
          }
          IntVar capacity = new IntVar(store, "capacity", 0, 5 + random.nextInt(15));
          IntVar profit = new IntVar(store, "profit", 0, 200);
          store.impose(new Knapsack(p, w, q, capacity, profit).dynamicProgramming(false));
          store.impose(new XneqY(q[0], q[1]));
          IntVar obj = new IntVar(store, "obj", -200, 0);
          store.impose(new XplusYeqC(obj, profit, 0));
          return obj;
        });
  }

  // bin packing with the rules of the load sums only, the number of bins used minimised
  @Test
  void binpackingIsProved() {
    optimaAreProved(
        40,
        (store, random) -> {
          int n = 5 + random.nextInt(4);
          int m = 3 + random.nextInt(2);
          IntVar[] bin = new IntVar[n];
          int[] w = new int[n];
          for (int i = 0; i < n; i++) {
            bin[i] = new IntVar(store, "b" + i, 1, m);
            w[i] = 1 + random.nextInt(6);
          }
          IntVar[] load = new IntVar[m];
          IntVar[] used = new IntVar[m];
          int cap = Arrays.stream(w).sum() / m + 2 + random.nextInt(4);
          for (int j = 0; j < m; j++) {
            load[j] = new IntVar(store, "l" + j, 0, cap);
            load[j].domain.inComplement(0, load[j], 1 + random.nextInt(cap));
            used[j] = new IntVar(store, "u" + j, 0, 1);
            store.impose(new Reified(new XgtC(load[j], 0), used[j]));
          }
          store.impose(new Binpacking(bin, load, w, 1).linearRulesOnly());
          IntVar obj = new IntVar(store, "obj", 0, m);
          store.impose(new SumInt(used, "==", obj));
          return obj;
        });
  }

  // bin packing into bins whose loads take every third value only: the search fails on packed
  // weights that hit a removed value of a load, each needing the load's bound past it
  // (steelmillslab)
  @Test
  void binpackingIntoHoleyLoadsIsProved() {
    optimaAreProved(
        40,
        (store, random) -> {
          int n = 7 + random.nextInt(3);
          int m = 3;
          int[] w = new int[n];
          IntVar[] bin = new IntVar[n];
          for (int i = 0; i < n; i++) {
            w[i] = 1 + random.nextInt(5);
            bin[i] = new IntVar(store, "b" + i, 1, m);
          }
          int cap = Arrays.stream(w).sum();
          IntVar[] load = new IntVar[m];
          for (int j = 0; j < m; j++) {
            load[j] = new IntVar(store, "l" + j, 0, cap);
            for (int v = 1; v <= cap; v++) {
              if (v % 3 != j) {
                load[j].domain.inComplement(0, load[j], v);
              }
            }
          }
          store.impose(new Binpacking(bin, load, w, 1).linearRulesOnly());
          return weightedSum(store, random, load);
        });
  }

  /** Variables over min..max with two random holes each (the value may be missing already). */
  private static IntVar[] holeyVariables(Store store, Random random, int n, int min, int max) {
    IntVar[] x = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, min, max);
      for (int h = 0; h < 2; h++) {
        x[i].domain.inComplement(0, x[i], min + random.nextInt(max - min + 1));
      }
    }
    return x;
  }

  /** The objective sum w[i] * x[i] with random weights from -5 to 5. */
  private static IntVar weightedSum(Store store, Random random, IntVar[] x) {
    IntVar[] terms = Arrays.copyOf(x, x.length + 1);
    int[] w = new int[terms.length];
    for (int i = 0; i < x.length; i++) {
      w[i] = random.nextInt(11) - 5;
    }
    IntVar obj = new IntVar(store, "obj", -1000, 1000);
    terms[x.length] = obj;
    w[x.length] = -1;
    store.impose(new LinearInt(terms, w, "==", 0));
    return obj;
  }

  // tables of random tuples, among them equal ones, whose literals each solution must fix, and
  // tuples whose accepted values are removed one by one (lot-sizing pigment20a)
  @Test
  void tablesOfValuesAreProved() {
    optimaAreProved(
        300,
        (store, random) -> {
          IntVar[] x = new IntVar[4];
          for (int i = 0; i < x.length; i++) {
            x[i] = new IntVar(store, "x" + i, 0, 7);
          }
          for (int k = 0; k < 2; k++) {
            int[][] tuples = new int[6 + random.nextInt(6)][3];
            for (int[] t : tuples) {
              for (int i = 0; i < 3; i++) {
                t[i] = random.nextInt(8);
              }
            }
            store.impose(new HybridTable(new IntVar[] {x[k], x[k + 1], x[k + 2]}, tuples));
          }
          store.impose(new XneqY(x[0], x[3]));
          IntVar obj = new IntVar(store, "obj", -500, 500);
          IntVar[] terms = {x[0], x[1], x[2], x[3], obj};
          int[] w = new int[terms.length];
          for (int i = 0; i < 4; i++) {
            w[i] = random.nextInt(9) - 4;
          }
          w[4] = -1;
          store.impose(new LinearInt(terms, w, "==", 0));
          return obj;
        });
  }

  // binary tables over domains with holes, as the FlatZinc front end posts small binary tables
  @Test
  void binaryBitTablesAreProved() {
    optimaAreProved(
        200,
        (store, random) -> {
          IntVar[] x = new IntVar[4];
          for (int i = 0; i < x.length; i++) {
            x[i] = new IntVar(store, "x" + i, 0, 7);
            x[i].domain.in(store.level, x[i], x[i].domain.subtract(random.nextInt(8)));
          }
          for (int k = 0; k + 1 < x.length; k++) {
            int[][] pairs = new int[8 + random.nextInt(10)][2];
            for (int[] t : pairs) {
              t[0] = random.nextInt(8);
              t[1] = random.nextInt(8);
            }
            store.impose(new BinaryBitTable(x[k], x[k + 1], pairs));
          }
          store.impose(new XneqY(x[0], x[3]));
          IntVar obj = new IntVar(store, "obj", -500, 500);
          IntVar[] terms = {x[0], x[1], x[2], x[3], obj};
          int[] w = new int[terms.length];
          for (int i = 0; i < 4; i++) {
            w[i] = random.nextInt(9) - 4;
          }
          w[4] = -1;
          store.impose(new LinearInt(terms, w, "==", 0));
          return obj;
        });
  }

  // BoolClause, reified and negated
  @Test
  void boolClausesAreProved() {
    optimaAreProved(
        12,
        (store, random) -> {
          IntVar[] b = new IntVar[8];
          for (int i = 0; i < b.length; i++) {
            b[i] = new IntVar(store, "b" + i, 0, 1);
          }
          for (int k = 0; k < 6; k++) {
            IntVar[] x = {b[random.nextInt(8)], b[random.nextInt(8)]};
            IntVar[] y = {b[random.nextInt(8)]};
            BoolClause c = new BoolClause(x, y);
            switch (k % 3) {
              case 0 -> store.impose(c);
              case 1 -> store.impose(new Reified(c, b[random.nextInt(8)]));
              default -> store.impose(new Not(c));
            }
          }
          int[] w = new int[9];
          for (int i = 0; i < 8; i++) {
            w[i] = random.nextInt(9) - 4;
          }
          w[8] = -1;
          IntVar obj = new IntVar(store, "obj", -50, 50);
          IntVar[] terms = Arrays.copyOf(b, 9);
          terms[8] = obj;
          store.impose(new LinearInt(terms, w, "==", 0));
          return obj;
        });
  }

  /**
   * Minimizes the objective of a model per seed with a proof, checks the proof and compares the
   * optimum, or that there is no solution, with a depth-first search over the same model.
   */
  private void optimaAreProved(int seeds, BiFunction<Store, Random, IntVar> builder) {
    String test = caller();
    for (int seed = 0; seed < seeds; seed++) {
      model.reset();
      proof.reset();
      Store reference = new Store();
      IntVar cost = builder.apply(reference, new Random(seed));
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      // the set variables follow the integer variables that mirror them
      IntVar[] all =
          Arrays.stream(reference.vars, 0, reference.size())
              .filter(IntVar.class::isInstance)
              .toArray(IntVar[]::new);
      boolean feasible =
          search.labeling(reference, new SimpleSelect<>(all, null, new IndomainMin<>()), cost);
      Store store = new Store();
      IntVar obj = builder.apply(store, new Random(seed));
      LcgSolver lcg = withProof(store);
      int status = lcg.minimize(obj);
      assertThat(status)
          .as("seed %d", seed)
          .isEqualTo(feasible ? CdclSolver.SAT : CdclSolver.UNSAT);
      if (feasible) {
        assertThat(lcg.value(obj)).as("seed %d", seed).isEqualTo(search.getCostValue());
      }
      RupChecker checker = new RupChecker();
      assertThat(checker.check(opb(test + seed), proof.toString(StandardCharsets.US_ASCII)))
          .as("seed %d", seed)
          .isNull();
    }
  }

  private static IntVar mixedModel(Store store, Random random) {
    int n = 5;
    IntVar[] x = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, -3, 4);
      for (int h = 0; h < 2; h++) {
        x[i].domain.inComplement(0, x[i], random.nextInt(8) - 3);
      }
    }
    IntVar[] b = new IntVar[8];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    IntervalDomain set = new IntervalDomain();
    for (int v = -3; v <= 4; v++) {
      if (random.nextBoolean()) {
        set.unionAdapt(v, v);
      }
    }
    store.impose(new Reified(new In(x[0], set), b[0]));
    store.impose(new Implies(b[1], new In(x[1], set)));
    store.impose(new Not(new In(x[4], set)));
    store.impose(new Reified(new AllEqual(new IntVar[] {x[0], x[2], x[3]}), b[2]));
    store.impose(new Reified(new AtMost(x, 1 + random.nextInt(2), random.nextInt(4)), b[3]));
    store.impose(new Implies(b[4], new Not(new AtLeast(x, 2, random.nextInt(4)))));
    store.impose(new Reified(new XorBool(new IntVar[] {b[0], b[1], b[2]}, b[5]), b[6]));
    store.impose(new Reified(new AndBoolSimple(b[3], b[4], b[5]), b[7]));
    IntVar or = new IntVar(store, "or", 0, 1);
    store.impose(new OrBoolSimple(b[6], b[7], or));
    IntVar abs = new IntVar(store, "abs", -1, 4);
    store.impose(new AbsXeqY(x[2], abs));
    IntVar max = new IntVar(store, "max", -3, 4);
    store.impose(new MaxSimple(x[3], x[4], max));
    IntVar min = new IntVar(store, "min", -3, 4);
    store.impose(new MinSimple(x[0], x[1], min));
    IntVar[] terms = {x[0], x[1], x[2], x[3], x[4], b[0], b[2], b[5], or, abs, max, min};
    int[] w = new int[terms.length + 1];
    for (int i = 0; i < terms.length; i++) {
      w[i] = random.nextInt(9) - 4;
    }
    w[terms.length] = -1;
    IntVar obj = new IntVar(store, "obj", -500, 500);
    IntVar[] all = Arrays.copyOf(terms, terms.length + 1);
    all[terms.length] = obj;
    store.impose(new LinearInt(all, w, "==", 0));
    return obj;
  }

  private static int shortestMakespan(int[] d, int[] r, int capacity, int horizon) {
    int n = d.length;
    int[] start = new int[n];
    int best = Integer.MAX_VALUE;
    for (long k = 0; k < Math.pow(horizon + 1, n); k++) {
      long rest = k;
      int end = 0;
      for (int i = 0; i < n; i++) {
        start[i] = (int) (rest % (horizon + 1));
        rest /= horizon + 1;
        end = Math.max(end, start[i] + d[i]);
      }
      boolean fits = true;
      for (int t = 0; t < end && fits; t++) {
        int load = 0;
        for (int i = 0; i < n; i++) {
          load += start[i] <= t && t < start[i] + d[i] ? r[i] : 0;
        }
        fits = load <= capacity;
      }
      if (fits) {
        best = Math.min(best, end);
      }
    }
    return best;
  }

  @Test
  void sumOverARemovedValueIsProved() {
    // x + y = z fails when x and z are fixed together and y must take the value b removed. Its
    // explanation, x >= -3, x <= -3, z <= 1, y >= 3, y != 4, was no rup step: unit propagation
    // over the order literals of the sum gives no y >= 4 (any of y >= 4, 5, 6 would do) without
    // the lemma that the hypotheses imply y >= 4
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -4, -1);
    IntVar y = new IntVar(store, "y", 2, 6);
    IntVar z = new IntVar(store, "z", 1, 3);
    BooleanVar b = new BooleanVar(store, "b");
    BooleanVar c = new BooleanVar(store, "c");
    BooleanVar d = new BooleanVar(store, "d");
    store.impose(new XplusYeqZ(x, y, z));
    store.impose(new Reified(new XneqC(y, 4), b));
    store.impose(new Reified(new XgteqC(y, 3), d));
    store.impose(new Reified(new XeqC(x, -3), c));
    store.impose(new Reified(new XeqC(z, 1), c));
    LcgSolver lcg = withProof(store);
    lcg.setAnnotation(new SimpleSelect<>(new IntVar[] {b, d, c}, null, new IndomainMax<>()), false);
    assertThat(lcg.solve()).isEqualTo(CdclSolver.SAT);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), pbp)).isNull();
    assertThat(checker.conclusion).isEqualTo("SAT");
  }

  @Test
  void rootPropagationIsDerived() {
    // the OPB states the domains before the root propagation; the proof derives its changes, the
    // Hall set {x0, x1} of the all different constraint with a pol step
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 1, 2), new IntVar(store, "x1", 1, 2), new IntVar(store, "x2", 1, 4)
    };
    IntVar obj = new IntVar(store, "obj", 0, 100);
    // attached after the variables are created: it states their domains then
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.imposeWithConsistency(new Alldistinct(x));
    store.imposeWithConsistency(
        new LinearInt(new IntVar[] {x[0], x[1], x[2], obj}, new int[] {1, 2, 3, -1}, "==", 0));
    assertThat(x[2].min()).isEqualTo(3);
    LcgSolver lcg = new LcgSolver(store);
    lcg.setRootTrail(rootTrail);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(13);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(opb()).contains(" is x2 {1..4}\n");
    assertThat(pbp).contains("root changes derived, 0 taken into").contains("\npol ");
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), pbp)).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 13 13");
  }

  // independent sets of cycles of five 0/1 variables, adjacent ones at most 1: the relaxation
  // bounds each cycle by 5/2, the sum of its lines halved, which no single line gives, while the
  // largest set takes 2 of each
  private static IntVar[] cycles(Store store, int count) {
    IntVar[] x = new IntVar[5 * count + 1];
    for (int i = 0; i < 5 * count; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    x[5 * count] = new IntVar(store, "obj", -5 * count, 0);
    return x;
  }

  private static IntVar imposeCycles(Store store, IntVar[] x) {
    int n = x.length - 1;
    for (int i = 0; i < n; i++) {
      int next = i % 5 == 4 ? i - 4 : i + 1;
      store.impose(new LinearInt(new IntVar[] {x[i], x[next]}, new int[] {1, 1}, "<=", 1));
    }
    int[] ones = new int[n + 1];
    Arrays.fill(ones, 1);
    store.impose(new LinearInt(x, ones, "==", 0));
    return x[n];
  }

  @Test
  void relaxationBoundAtTheRootIsDerived() {
    Store store = new Store();
    IntVar[] x = cycles(store, 1);
    // attached after the variables: the model states their domains before the root propagation
    AtomicTrail rootTrail = new AtomicTrail(store);
    IntVar obj = imposeCycles(store, x);
    assertThat(store.consistency()).isTrue();
    assertThat(obj.min()).isEqualTo(-5);
    LinearRelaxation r =
        LinearRelaxation.ofModel(store, obj, false, LinearRelaxation.Simplex.DENSE);
    assertThat(r.certifies()).isTrue();
    store.imposeWithConsistency(r);
    assertThat(obj.min()).isEqualTo(-2);
    LcgSolver lcg = new LcgSolver(store);
    lcg.setRootTrail(rootTrail);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(-2);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(pbp).contains("\npol ").contains("root changes derived, 0 taken into");
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), pbp)).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS -2 -2");
  }

  @Test
  void relaxationDeductionsInSearchAreProved() {
    // three cycles: the root bound is -7, and the search refutes -7 with the relaxation's bounds
    // under its decisions, each of them a pol step
    Store store = new Store();
    IntVar obj = imposeCycles(store, cycles(store, 3));
    LinearRelaxation r =
        LinearRelaxation.ofModel(store, obj, false, LinearRelaxation.Simplex.DENSE);
    store.impose(r);
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(-6);
    assertThat(r.prunings).isPositive();
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(pbp).contains("\npol ").doesNotContain("without");
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), pbp)).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS -6 -6");
  }

  @Test
  void relaxationFailureIsRefuted() {
    // a set of 3 in a cycle of five has no solution; only the relaxation sees it at the root, where
    // the bounds of each line leave every variable free
    Store store = new Store();
    IntVar[] x = cycles(store, 1);
    AtomicTrail rootTrail = new AtomicTrail(store);
    IntVar obj = imposeCycles(store, x);
    store.impose(new XlteqC(obj, -3));
    assertThat(store.consistency()).isTrue();
    store.impose(LinearRelaxation.ofModel(store, obj, false, LinearRelaxation.Simplex.DENSE));
    assertThat(store.consistency()).isFalse();
    LcgSolver.proveRootFailure(store, rootTrail, model, proof);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(pbp).contains("\npol ");
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), pbp)).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  @Test
  void relaxationNotBuiltForAProofIsRefused() {
    // the relaxation of other constraints' rows and cuts has no certificates: no model for it
    Store store = new Store();
    IntVar obj = knapsack(store);
    store.impose(LinearRelaxation.of(store, obj, false));
    LcgSolver lcg = withProof(store);
    assertThatThrownBy(() -> lcg.minimize(obj))
        .isInstanceOf(UnsupportedOperationException.class)
        .hasMessageContaining("LinearRelaxation");
  }

  @Test
  void rootFailureIsRefuted() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 5);
    IntVar y = new IntVar(store, "y", 1, 5);
    IntVar z = new IntVar(store, "z", 9, 9);
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.imposeWithConsistency(new XneqC(x, 4));
    assertThat(store.consistency()).isTrue();
    // x + y = 9 gives x >= 4, so x = 5 past the hole, and y = x fails
    store.impose(new XeqY(x, y));
    store.impose(new XplusYeqZ(x, y, z));
    assertThat(store.consistency()).isFalse();
    LcgSolver.proveRootFailure(store, rootTrail, model, proof);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  @Test
  void cardinalityOfAFixedSetOnAHoleIsRefuted() {
    // the set {1, 4} has 2 elements, a hole of k: the line over the order literals of k that said
    // k = 2 needs a case split to fail, so the proof of the root failure did not check
    Store store = new Store();
    IntVar k = new IntVar(store, "k", -1, 1);
    k.addDom(3, 3);
    IntervalDomain elements = new IntervalDomain(1, 1);
    elements.unionAdapt(4, 4);
    SetVar s = new SetVar(store, "s", new BoundSetDomain(elements, elements.cloneLight()));
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.impose(new CardAeqX(s, k));
    assertThat(store.consistency()).isFalse();
    LcgSolver.proveRootFailure(store, rootTrail, model, proof);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  @Test
  void linearRowWithNoIntegerSolutionIsRefuted() {
    // 2 x = 5 bounds x to [3, 2]: the row's bound pass must stop at the empty range (it crashed
    // intersecting with min above max), fuzz seed 2010107
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1, -1);
    x.addDom(2, 4);
    AtomicTrail rootTrail = new AtomicTrail(store);
    store.impose(new XmulCeqZ(x, 2, new IntVar(store, "five", 5, 5)));
    assertThat(store.consistency()).isFalse();
    LcgSolver.proveRootFailure(store, rootTrail, model, proof);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("UNSAT");
  }

  @Test
  void clauseFalseAtTheRootIsRefuted() {
    // the clause's only literal is false at the root; the proof refutes it by unit propagation
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    BooleanVar b = new BooleanVar(store, "b", 0, 0);
    IntVar obj = new IntVar(store, "obj", 0, 10);
    store.impose(new LinearInt(new IntVar[] {x, obj}, new int[] {2, -1}, "==", 0));
    LcgSolver lcg = withProof(store);
    lcg.addClause(new IntVar[] {b}, new IntVar[0]);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.UNSAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS INF INF");
  }

  // the root propagation fixes b0, so the first clause is the unit b3 and the solver keeps b1 or b2
  // only of the second: that clause is not a rup step before the root is derived
  // (balance_partition)
  @Test
  void clauseSimplifiedByTheRootIsProved() {
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 1, 2), new IntVar(store, "x1", 1, 2), new IntVar(store, "x2", 1, 4)
    };
    IntVar[] b = new IntVar[4];
    for (int i = 0; i < b.length; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    IntVar obj = new IntVar(store, "obj", 0, 10);
    AtomicTrail rootTrail = new AtomicTrail(store);
    // x2 >= 3 is a pol step, not unit propagation, and gives b0 = 0
    store.imposeWithConsistency(new Alldistinct(x));
    store.imposeWithConsistency(
        new LinearInt(new IntVar[] {b[0], x[2]}, new int[] {1, 1}, "<=", 3));
    store.imposeWithConsistency(
        new LinearInt(new IntVar[] {b[1], b[2], obj}, new int[] {2, 1, -1}, "==", 0));
    assertThat(b[0].max()).isZero();
    LcgSolver lcg = new LcgSolver(store);
    lcg.setRootTrail(rootTrail);
    lcg.setProof(model, proof);
    lcg.addClause(new IntVar[] {b[0], b[3]}, new IntVar[0]);
    lcg.addClause(new IntVar[] {b[1], b[2]}, new IntVar[] {b[3]});
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(1);
    String pbp = proof.toString(StandardCharsets.US_ASCII);
    assertThat(pbp).contains("root changes derived");
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), pbp)).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 1 1");
  }

  // five rectangles in a 6 x 4 box, found by search; with each "before" literal as a linear line
  // over the order literals, a reason that moves a bound through it is not a rup step
  @Test
  void nooverlapPackingIsProved() {
    int[][] sides = {{2, 3}, {1, 3}, {2, 3}, {1, 3}, {2, 1}};
    Store store = new Store();
    IntVar[][] r = new IntVar[sides.length][];
    for (int i = 0; i < sides.length; i++) {
      int lx = sides[i][0];
      int ly = sides[i][1];
      r[i] =
          new IntVar[] {
            new IntVar(store, "x" + i, 0, 6 - lx),
            new IntVar(store, "y" + i, 0, 4 - ly),
            new IntVar(store, "lx" + i, lx, lx),
            new IntVar(store, "ly" + i, ly, ly)
          };
    }
    store.impose(new Nooverlap(r, true).pairwiseOnly());
    assertThat(withProof(store).solve()).isEqualTo(CdclSolver.SAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("SAT");
  }

  // rectangles of lengths 0..2 in a strip of height 2, the width they need minimised
  @Test
  void nooverlapOfVariableLengthsIsProved() {
    Store store = new Store();
    int n = 4;
    IntVar width = new IntVar(store, "w", 0, 8);
    IntVar[][] r = new IntVar[n][];
    IntVar[] area = new IntVar[n + 1];
    int[] a = new int[n + 1];
    for (int i = 0; i < n; i++) {
      IntVar x = new IntVar(store, "x" + i, 0, 6);
      IntVar lx = new IntVar(store, "lx" + i, 0, 2);
      r[i] =
          new IntVar[] {x, new IntVar(store, "y" + i, 0, 1), lx, new IntVar(store, "ly" + i, 1, 2)};
      store.impose(new LinearInt(new IntVar[] {x, lx, width}, new int[] {1, 1, -1}, "<=", 0));
      // the lengths in x add up to at least 5
      area[i] = lx;
      a[i] = 1;
    }
    area[n] = new IntVar(store, "five", 5, 5);
    a[n] = -1;
    store.impose(new LinearInt(area, a, ">=", 0));
    store.impose(new Nooverlap(r, false).pairwiseOnly());
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(width)).isEqualTo(CdclSolver.SAT);
    // two rows: lengths 2 + 1 and 2, so width 3; a rectangle of length 2 in y fills both rows
    assertThat(lcg.value(width)).isEqualTo(3);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 3 3");
  }

  @Test
  void multiplicationIsProved() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -6, 6);
    IntVar y = new IntVar(store, "y", -6, 6);
    IntVar z = new IntVar(store, "z", 6, 6);
    IntVar obj = new IntVar(store, "obj", -12, 12);
    store.impose(new XmulYeqZ(x, y, z));
    store.impose(new LinearInt(new IntVar[] {x, y, obj}, new int[] {1, 1, -1}, "==", 0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(-7);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS -7 -7");
  }

  // a weighted sum over variables with holes, minimised by core-guided search: the cores relax
  // order literals, a hole folds two levels into one soft literal, and the negative weight counts
  // from the upper bound; the optimum is checked by enumeration
  @Test
  void coreGuidedOptimumOfIntegersIsProved() {
    Store store = new Store();
    IntVar[] x = new IntVar[5];
    for (int i = 0; i < x.length; i++) {
      IntervalDomain d = new IntervalDomain(0, 1);
      d.unionAdapt(3, 4);
      x[i] = new IntVar(store, "x" + i, d);
    }
    int[][] atLeast = {{0, 1, 3}, {1, 2, 4}, {0, 4, 2}};
    for (int[] r : atLeast) {
      store.impose(new LinearInt(new IntVar[] {x[r[0]], x[r[1]]}, new int[] {1, 1}, ">=", r[2]));
    }
    store.impose(new LinearInt(new IntVar[] {x[2], x[3], x[4]}, new int[] {1, 1, 1}, ">=", 5));
    store.impose(new XneqY(x[3], x[4]));
    int[] w = {3, 2, 4, -2, 1};
    IntVar obj = new IntVar(store, "obj", -100, 100);
    IntVar[] all = {x[0], x[1], x[2], x[3], x[4], obj};
    store.impose(new LinearInt(all, new int[] {w[0], w[1], w[2], w[3], w[4], -1}, "==", 0));
    LcgSolver lcg = withProof(store);
    lcg.setCoreSearch(1.0, 1_000_000, 1_000_000);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    int[] values = {0, 1, 3, 4};
    int best = Integer.MAX_VALUE;
    for (int t = 0; t < 1024; t++) {
      int[] v = new int[5];
      for (int i = 0; i < 5; i++) {
        v[i] = values[t >> (2 * i) & 3];
      }
      boolean ok = v[0] + v[1] >= 3 && v[1] + v[2] >= 4 && v[0] + v[4] >= 2;
      ok &= v[2] + v[3] + v[4] >= 5 && v[3] != v[4];
      if (ok) {
        best = Math.min(best, w[0] * v[0] + w[1] * v[1] + w[2] * v[2] + w[3] * v[3] + w[4] * v[4]);
      }
    }
    assertThat(lcg.value(obj)).isEqualTo(best);
    assertThat(lcg.coreSearch()).isNotNull();
    assertThat(lcg.coreSearch().cores).isPositive();
    String steps = proof.toString(StandardCharsets.US_ASCII);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), steps)).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS " + best + " " + best);
  }

  // a weighted cover of 0/1 variables through two definitions (obj = cost + 5, cost = the sum),
  // whose cores of several literals add totalizers; the optimum is checked by enumeration
  @Test
  void coreGuidedOptimumOfBooleansIsProved() {
    Store store = new Store();
    int n = 7;
    BooleanVar[] b = new BooleanVar[n];
    for (int i = 0; i < n; i++) {
      b[i] = new BooleanVar(store, "b" + i);
    }
    int[][] sets = {{0, 1, 2}, {1, 3}, {2, 3, 4}, {4, 5}, {5, 6, 0}, {1, 6}, {3, 5}};
    for (int[] set : sets) {
      IntVar[] in = new IntVar[set.length];
      for (int k = 0; k < set.length; k++) {
        in[k] = b[set[k]];
      }
      store.impose(new SumBool(in, ">=", new IntVar(store, 1, 1)));
    }
    int[] w = {3, 5, 4, 2, 6, 3, 4};
    IntVar cost = new IntVar(store, "cost", 0, 100);
    IntVar[] all = new IntVar[n + 1];
    int[] a = new int[n + 1];
    for (int i = 0; i < n; i++) {
      all[i] = b[i];
      a[i] = w[i];
    }
    all[n] = cost;
    a[n] = -1;
    store.impose(new LinearInt(all, a, "==", 0));
    IntVar obj = new IntVar(store, "obj", 0, 200);
    store.impose(new LinearInt(new IntVar[] {obj, cost}, new int[] {1, -1}, "==", 5));
    LcgSolver lcg = withProof(store);
    lcg.setCoreSearch(1.0, 1_000_000, 1_000_000);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    int best = Integer.MAX_VALUE;
    for (int t = 0; t < 1 << n; t++) {
      boolean ok = true;
      for (int[] set : sets) {
        boolean covered = false;
        for (int i : set) {
          covered |= (t >> i & 1) == 1;
        }
        ok &= covered;
      }
      if (ok) {
        int c = 5;
        for (int i = 0; i < n; i++) {
          c += (t >> i & 1) * w[i];
        }
        best = Math.min(best, c);
      }
    }
    assertThat(lcg.value(obj)).isEqualTo(best);
    assertThat(lcg.coreSearch().cores).isPositive();
    String steps = proof.toString(StandardCharsets.US_ASCII);
    assertThat(steps).contains("red ");
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), steps)).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS " + best + " " + best);
  }

  // nine pigeons in eight holes at a cost of 1 each, which 300 conflicts do not refute: a
  // core per pigeon raises the lower bound to 9, and the proof concludes it, stated over the
  // objective's literals
  @Test
  void lowerBoundOfAStoppedSearchIsProved() {
    Store store = new Store();
    int pigeons = 9;
    int holes = 8;
    BooleanVar[][] p = new BooleanVar[pigeons][holes];
    IntVar[] all = new IntVar[pigeons * holes + 1];
    int[] a = new int[all.length];
    for (int i = 0; i < pigeons; i++) {
      for (int h = 0; h < holes; h++) {
        p[i][h] = new BooleanVar(store, "p" + i + "_" + h);
        all[i * holes + h] = p[i][h];
        a[i * holes + h] = 1;
      }
      store.impose(new SumBool(p[i], ">=", new IntVar(store, 1, 1)));
    }
    for (int h = 0; h < holes; h++) {
      IntVar[] column = new IntVar[pigeons];
      for (int i = 0; i < pigeons; i++) {
        column[i] = p[i][h];
      }
      store.impose(new SumBool(column, "<=", new IntVar(store, 0, 1)));
    }
    IntVar obj = new IntVar(store, "obj", 0, 1000);
    all[pigeons * holes] = obj;
    a[pigeons * holes] = -1;
    store.impose(new LinearInt(all, a, "==", 0));
    LcgSolver lcg = withProof(store);
    lcg.setCoreSearch(0.5, 1_000_000, 1_000_000);
    // core exhaustion would spend the 300 conflicts on outputs that only a pigeonhole proof refutes
    lcg.setCoreExhaust(0);
    lcg.sat().setConflictLimit(300);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.UNKNOWN);
    long bound = lcg.coreSearch().lowerBound;
    assertThat(bound).isGreaterThanOrEqualTo(pigeons);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS " + bound + " INF");
  }

  // the shortest circuit through 7 cities, whose subtours the proof refutes by positions along
  // the circuit; the optimum is checked by enumeration of the circuits
  @Test
  void circuitOptimumIsProved() {
    int n = 7;
    int[][] cost = new int[n][n];
    for (int i = 0; i < n; i++) {
      for (int j = 0; j < n; j++) {
        cost[i][j] = (7 * i + 3 * j + i * j) % 11 + 1;
      }
    }
    Store store = new Store();
    IntVar[] x = new IntVar[n];
    IntVar[] c = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 1, n);
      c[i] = new IntVar(store, "c" + i, 0, 12);
      store.impose(new ElementInteger(x[i], cost[i], c[i], 0));
    }
    store.impose(new Circuit(x));
    IntVar obj = new IntVar(store, "obj", 0, 100);
    IntVar[] all = new IntVar[n + 1];
    int[] a = new int[n + 1];
    for (int i = 0; i < n; i++) {
      all[i] = c[i];
      a[i] = 1;
    }
    all[n] = obj;
    a[n] = -1;
    store.impose(new LinearInt(all, a, "==", 0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(shortestCircuit(cost));
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).startsWith("BOUNDS");
  }

  // the length of the shortest circuit, over the orders of the nodes after node 0
  private static int shortestCircuit(int[][] cost) {
    int n = cost.length;
    int[] order = new int[n - 1];
    for (int k = 0; k < n - 1; k++) {
      order[k] = k + 1;
    }
    int best = Integer.MAX_VALUE;
    while (true) {
      int length = cost[0][order[0]] + cost[order[n - 2]][0];
      for (int k = 0; k + 1 < n - 1; k++) {
        length += cost[order[k]][order[k + 1]];
      }
      best = Math.min(best, length);
      // the next permutation
      int i = n - 3;
      while (i >= 0 && order[i] > order[i + 1]) {
        i--;
      }
      if (i < 0) {
        return best;
      }
      int j = n - 2;
      while (order[j] < order[i]) {
        j--;
      }
      int t = order[i];
      order[i] = order[j];
      order[j] = t;
      for (int l = i + 1, r = n - 2; l < r; l++, r--) {
        t = order[l];
        order[l] = order[r];
        order[r] = t;
      }
    }
  }

  /**
   * A run that overruns its time-out halts from another thread; the proof then ends after its last
   * whole step with no conclusion (it was cut in the middle of a step), and later steps are
   * dropped.
   */
  @Test
  void anAbandonedProofEndsAfterItsLastStep() {
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    VeriPbProof p = new VeriPbProof(out, d -> "x" + d);
    p.start(1);
    p.lemma("rup 1 x1 >= 1 ;\n");
    VeriPbProof.abandon();
    p.lemma("rup 1 x2 >= 1 ;\n");
    p.concludeNothing();
    try {
      p.close();
    } catch (IOException e) {
      throw new UncheckedIOException(e);
    }
    assertThat(out.toString(StandardCharsets.US_ASCII))
        .isEqualTo(
            "pseudo-Boolean proof version 3.0\nf 1 ;\nrup 1 x1 >= 1 ;\n"
                + "output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n");
  }

  /**
   * A reason for a bound of the value skips a position whose variable has no value in common with
   * it while the index still has the position; unit propagation finds that the index is not there
   * only through the support literals of the value's values.
   */
  @Test
  void elementValueBoundsWithAnOpenIndexAreProved() {
    // seed 360 of a sweep has such a reason
    Random random = new Random(360);
    Store store = new Store();
    int n = 2 + random.nextInt(4);
    IntVar[] list = new IntVar[n];
    for (int k = 0; k < n; k++) {
      list[k] = new IntVar(store, "x" + k, -5, 8);
      for (int h = 0; h < 6; h++) {
        int u = random.nextInt(14) - 5;
        if (list[k].getSize() > 2) {
          list[k].domain.inComplement(0, list[k], u);
        }
      }
    }
    IntVar index = new IntVar(store, "i", 1, n);
    IntVar value = new IntVar(store, "v", -5, 8);
    for (int h = 0; h < 6; h++) {
      value.domain.inComplement(0, value, random.nextInt(14) - 5);
    }
    store.impose(new ElementVariableFast(index, list, value));
    for (int k = 0; k + 1 < n; k++) {
      store.impose(new XneqY(list[k], list[k + 1]));
    }
    IntVar[] terms = new IntVar[n + 3];
    int[] w = new int[n + 3];
    for (int k = 0; k < n; k++) {
      terms[k] = list[k];
      w[k] = random.nextInt(9) - 4;
    }
    terms[n] = value;
    w[n] = random.nextInt(9) - 4;
    terms[n + 1] = index;
    w[n + 1] = random.nextInt(9) - 4;
    IntVar obj = new IntVar(store, "obj", -500, 500);
    terms[n + 2] = obj;
    w[n + 2] = -1;
    store.impose(new LinearInt(terms, w, "==", 0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
  }

  // list[index] = value over variables with holes; the optimum is checked by enumeration
  @Test
  void elementOfVariablesIsProved() {
    Store store = new Store();
    int n = 4;
    IntVar[] list = new IntVar[n];
    for (int i = 0; i < n; i++) {
      list[i] = new IntVar(store, "x" + i, 0, 4);
      list[i].domain.inComplement(0, list[i], i);
    }
    IntVar index = new IntVar(store, "i", 1, n);
    IntVar value = new IntVar(store, "v", 2, 4);
    IntVar obj = new IntVar(store, "obj", -100, 100);
    store.impose(new ElementVariableFast(index, list, value));
    store.impose(new Alldiff(list));
    int[] w = {3, -2, 1, 2, -3, -1};
    IntVar[] terms = {list[0], list[1], list[2], list[3], value, index, obj};
    store.impose(new LinearInt(terms, new int[] {w[0], w[1], w[2], w[3], w[4], w[5], -1}, "==", 0));
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    int best = Integer.MAX_VALUE;
    for (int t = 0; t < 625 * n; t++) {
      int[] v = {t % 5, t / 5 % 5, t / 25 % 5, t / 125 % 5};
      int i = t / 625;
      boolean ok = v[i] >= 2;
      for (int a = 0; a < n && ok; a++) {
        ok = v[a] != a;
        for (int b = a + 1; b < n && ok; b++) {
          ok = v[a] != v[b];
        }
      }
      if (ok) {
        best =
            Math.min(
                best,
                w[0] * v[0]
                    + w[1] * v[1]
                    + w[2] * v[2]
                    + w[3] * v[3]
                    + w[4] * v[i]
                    + w[5] * (i + 1));
      }
    }
    assertThat(lcg.value(obj)).isEqualTo(best);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS " + best + " " + best);
  }

  /**
   * A LinearBool of 32 terms or more watches values instead of sitting in the domains' constraint
   * lists, which the store's constraint list is built from; the OPB model left it out (speck
   * optimisation easy_3), so the proof's steps that need it were not rup.
   */
  @Test
  void aLongBooleanSumIsInTheModel() {
    Store store = new Store();
    int n = LinearBool.WATCH_MIN_LENGTH + 2;
    IntVar[] x = new IntVar[n + 1];
    int[] ones = new int[n];
    int[] w = new int[n + 1];
    Random random = new Random(5);
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
      ones[i] = 1;
      w[i] = 3 + random.nextInt(20);
    }
    store.impose(new LinearBool(Arrays.copyOf(x, n), ones, ">=", 2));
    IntVar obj = new IntVar(store, "obj", 0, 1000);
    x[n] = obj;
    w[n] = -1;
    store.impose(new LinearInt(x, w, "==", 0));
    int[] sorted = Arrays.copyOf(w, n);
    Arrays.sort(sorted);
    LcgSolver lcg = withProof(store);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(sorted[0] + sorted[1]);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion)
        .isEqualTo("BOUNDS " + (sorted[0] + sorted[1]) + " " + (sorted[0] + sorted[1]));
  }

  /**
   * A long Boolean sum imposed after the solver propagated the store watches no value before the
   * search propagates it, so it was in no list of the store when the model was written (hrc
   * exp1-1-945, whose flattened sums are imposed late); the store now keeps such constraints.
   */
  @Test
  void aLateLongBooleanSumIsInTheModel() {
    Store store = new Store();
    int n = LinearBool.WATCH_MIN_LENGTH;
    IntVar[] x = new IntVar[n];
    int[] ones = new int[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
      ones[i] = 1;
    }
    // b = 1 sets ten of them, which the sum refutes: the optimum obj = 1 - b is 1
    IntVar b = new IntVar(store, "b", 0, 1);
    for (int i = 0; i < 10; i++) {
      store.impose(new XeqY(x[3 * i % n], b));
    }
    IntVar obj = new IntVar(store, "obj", 0, 1);
    store.impose(new XplusYeqC(obj, b, 1));
    LcgSolver lcg = withProof(store);
    store.impose(new LinearBool(x, ones, "<=", 9));
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(1);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
    assertThat(checker.conclusion).isEqualTo("BOUNDS 1 1");
  }

  @Test
  void unsupportedConstraintIsRefused() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 3);
    }
    store.impose(new Not(new Member(new IntVar[] {x[0], x[1]}, x[2])));
    LcgSolver lcg = withProof(store);
    assertThatThrownBy(lcg::solve)
        .isInstanceOf(UnsupportedOperationException.class)
        .hasMessageContaining("Not of Member");
  }

  @Test
  void impliedRowOfOneVariableWithItselfIsRefused() {
    // b -> x + 1 <= x has no linear form: the encoder dereferenced it (fuzz seed 40000014, NPE)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 3);
    store.impose(new XplusClteqZImplied(b, x, 1, x));
    store.impose(new XplusYeqZ(x, b, y));
    LcgSolver lcg = withProof(store);
    assertThatThrownBy(lcg::solve).isInstanceOf(UnsupportedOperationException.class);
  }

  /**
   * Elimination rounds during the search delete the learnt clauses satisfied at the root, among
   * them the binary reasons of root facts that precedences give; the proof keeps those facts as
   * units of their own, since a deleted reason takes its fact out of a VeriPB database.
   */
  @Test
  void rootFactsOutliveEliminationRounds() {
    // seed 27 has such a fact (found by a sweep over seeds)
    Random random = new Random(27);
    Store store = new Store();
    int n = 9;
    IntVar[] s = new IntVar[n];
    IntVar[] d = new IntVar[n];
    IntVar[] r = new IntVar[n];
    IntVar end = new IntVar(store, "end", 0, 60);
    for (int i = 0; i < n; i++) {
      int duration = 1 + random.nextInt(5);
      s[i] = new IntVar(store, "s" + i, 0, 60);
      d[i] = new IntVar(store, duration, duration);
      int use = 1 + random.nextInt(3);
      r[i] = new IntVar(store, use, use);
      store.impose(new XplusClteqZ(s[i], duration, end));
      if (i > 0 && random.nextBoolean()) {
        int j = random.nextInt(i);
        store.impose(new XplusClteqZ(s[j], d[j].min(), s[i]));
      }
    }
    store.impose(new CumulativeBasic(s, d, r, new IntVar(store, "cap", 4, 4)));
    LcgSolver lcg = withProof(store);
    lcg.sat().setEliminationInterval(3);
    assertThat(lcg.minimize(end)).isEqualTo(CdclSolver.SAT);
    RupChecker checker = new RupChecker();
    assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
  }

  @Test
  void negatedControlRowHoldsUnderZero() {
    // b0 = 0 => x0 < x2: the row lemmas were guarded by b0 = 1, as for Implies, and the proof
    // claimed x0 >= 2 fails under b0 = 1 (fuzz proof seed 132561005)
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 0);
    x0.addDom(2, 3);
    IntVar x1 = new IntVar(store, "x1", -1, 2);
    x1.addDom(4, 4);
    IntVar x2 = new IntVar(store, "x2", 0, 0);
    x2.addDom(2, 2);
    IntVar x3 = new IntVar(store, "x3", 1, 1);
    x3.addDom(3, 3);
    IntVar b0 = new IntVar(store, "b0", 0, 1);
    IntVar obj = new IntVar(store, "obj", -30, 30);
    store.impose(new XplusYeqC(x1, x3, 2));
    store.impose(new ImpliesNot(b0, new XltY(x0, x2)));
    store.impose(new XneqC(x3, -1));
    store.impose(new LinearInt(new IntVar[] {x1, x0, x0, obj}, new int[] {3, -2, 1, -1}, "==", 0));
    LcgSolver lcg = new LcgSolver(store);
    lcg.sat().setExternalReasonKeep(3);
    lcg.setChecking(true);
    lcg.setProof(model, proof);
    assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
    assertThat(lcg.value(obj)).isEqualTo(-6);
    assertThat(new RupChecker().check(opb(), proof.toString(StandardCharsets.US_ASCII))).isNull();
  }

  // three different values among the top four ints, z above x
  private static IntVar[] topOfTheIntRange(Store store) {
    int max = Integer.MAX_VALUE;
    IntVar x = new IntVar(store, "x", max - 3, max);
    IntVar y = new IntVar(store, "y", max - 3, max);
    IntVar z = new IntVar(store, "z", max - 3, max);
    store.impose(new XneqY(x, y));
    store.impose(new XneqY(y, z));
    store.impose(new XneqY(x, z));
    store.impose(new LinearInt(new IntVar[] {z, x}, new int[] {1, -1}, ">=", 1));
    return new IntVar[] {x, y, z};
  }

  @Test
  void modelOverTheTopOfTheIntRangeIsSolvedWithAProof() {
    // the order and value literals of a variable, the logged solution and the objective were
    // written for v up to the maximum with an int, which never passes Integer.MAX_VALUE: writing
    // the model never ended
    assertTimeoutPreemptively(
        Duration.ofSeconds(20),
        () -> {
          Store store = new Store();
          topOfTheIntRange(store);
          assertThat(withProof(store).solve()).isEqualTo(CdclSolver.SAT);
          RupChecker checker = new RupChecker();
          assertThat(
                  checker.check(
                      opb("topOfTheIntRangeSolved"), proof.toString(StandardCharsets.US_ASCII)))
              .isNull();
          assertThat(checker.conclusion).isEqualTo("SAT");
        });
  }

  @Test
  void optimumAtTheTopOfTheIntRangeIsProved() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(20),
        () -> {
          Store store = new Store();
          IntVar z = topOfTheIntRange(store)[2];
          LcgSolver lcg = withProof(store);
          assertThat(lcg.minimize(z)).isEqualTo(CdclSolver.SAT);
          assertThat(lcg.value(z)).isEqualTo(Integer.MAX_VALUE - 2);
          RupChecker checker = new RupChecker();
          assertThat(
                  checker.check(
                      opb("topOfTheIntRangeOptimum"), proof.toString(StandardCharsets.US_ASCII)))
              .isNull();
          assertThat(checker.conclusion)
              .isEqualTo("BOUNDS " + (Integer.MAX_VALUE - 2) + " " + (Integer.MAX_VALUE - 2));
        });
  }

  @Test
  void constraintsOverTheTopOfTheIntRangeAreWrittenWithAProof() {
    // the encodings of these constraints walked v up to a maximum with an int, which never passes
    // Integer.MAX_VALUE (AbsXeqY from 1 up to it): writing the model never ended
    int max = Integer.MAX_VALUE;
    String[] cases = {
      "Max",
      "Min",
      "MaxSimple",
      "MinSimple",
      "Increasing",
      "IncreasingSum",
      "LexOrder",
      "AbsXeqY",
      "CumulativeBasic"
    };
    for (String c : cases) {
      assertTimeoutPreemptively(
          Duration.ofSeconds(20),
          () -> {
            Store store = new Store();
            IntVar[] v = new IntVar[4];
            for (int i = 0; i < v.length; i++) {
              v[i] = new IntVar(store, "v" + i, max - 3, max);
            }
            store.impose(new XneqY(v[0], v[1]));
            switch (c) {
              case "Max" -> store.impose(new Max(new IntVar[] {v[0], v[1]}, v[2]));
              case "Min" -> store.impose(new Min(new IntVar[] {v[0], v[1]}, v[2]));
              case "MaxSimple" -> store.impose(new MaxSimple(v[0], v[1], v[2]));
              case "MinSimple" -> store.impose(new MinSimple(v[0], v[1], v[2]));
              case "Increasing" -> store.impose(new Increasing(v, false));
              case "IncreasingSum" -> {
                // MIN + MAX + MAX = MAX - 1
                IntVar first = new IntVar(store, "first", Integer.MIN_VALUE, Integer.MIN_VALUE + 1);
                IntVar[] x = {first, v[2], v[3]};
                store.impose(new IncreasingSum(x, new IntVar(store, "s", max - 4, max), false));
              }
              case "LexOrder" ->
                  store.impose(
                      new LexOrder(new IntVar[] {v[0], v[1]}, new IntVar[] {v[2], v[3]}, true));
              case "AbsXeqY" -> store.impose(new AbsXeqY(v[0], v[2]));
              default -> {
                IntVar one = new IntVar(store, 1, 1);
                store.impose(
                    new CumulativeBasic(
                        new IntVar[] {new IntVar(store, "s0", 0, 1), new IntVar(store, "s1", 0, 1)},
                        new IntVar[] {one, one},
                        new IntVar[] {v[0], v[1]},
                        new IntVar(store, "cap", max, max)));
              }
            }
            ByteArrayOutputStream opb = new ByteArrayOutputStream();
            ByteArrayOutputStream steps = new ByteArrayOutputStream();
            LcgSolver lcg = new LcgSolver(store);
            lcg.setProof(opb, steps);
            boolean sat = lcg.solve() == CdclSolver.SAT;
            RupChecker checker = new RupChecker();
            assertThat(
                    checker.check(
                        opb.toString(StandardCharsets.US_ASCII),
                        steps.toString(StandardCharsets.US_ASCII)))
                .as(c)
                .isNull();
            assertThat(checker.conclusion).as(c).isEqualTo(sat ? "SAT" : "UNSAT");
            assertThat(sat).as(c).isTrue();
          });
    }
  }

  // rectangles 0 and 2 share both origin variables: Nooverlap's rule that two such rectangles
  // with positive lengths overlap is no rup step over the pairwise encoding (it needs a case split
  // on the origins), so pairwiseOnly, which proofs use, leaves it out and the search splits
  @Test
  void rectanglesSharingTheirOriginsUnderThePairwiseRulesHaveARupProof() {
    for (int variant = 0; variant < 4; variant++) {
      model.reset();
      proof.reset();
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 3);
      IntVar y = new IntVar(store, "y", 0, 3);
      IntVar t = new IntVar(store, "t", 0, 5);
      IntVar w0 = new IntVar(store, "w0", 1, 2);
      IntVar h0 = new IntVar(store, "h0", 1, 2);
      IntVar w2 = new IntVar(store, "w2", 0, 2);
      IntVar h2 = new IntVar(store, "h2", 0, 2);
      IntVar two = new IntVar(store, "two", 2, 2);
      IntVar obj = new IntVar(store, "obj", -10, 10);
      AtomicTrail rootTrail = variant % 2 == 1 ? new AtomicTrail(store) : null;
      store.impose(
          new LinearInt(
              new IntVar[] {w0, h0, w2, h2, obj}, new int[] {-1, -1, -1, -1, -1}, "==", 0));
      store.impose(
          new Nooverlap(
                  new IntVar[][] {{x, y, w0, h0}, {t, y, two, two}, {x, y, w2, h2}}, variant >= 2)
              .pairwiseOnly());
      LcgSolver lcg = rootTrail == null ? withProof(store) : withProof(store, rootTrail);
      assertThat(lcg.minimize(obj)).isEqualTo(CdclSolver.SAT);
      RupChecker checker = new RupChecker();
      assertThat(checker.check(opb(), proof.toString(StandardCharsets.US_ASCII)))
          .as("variant %d", variant)
          .isNull();
      // rectangle 2 has a length 0 at the origin of rectangle 0
      assertThat(checker.conclusion).as("variant %d", variant).isEqualTo("BOUNDS -6 -6");
    }
  }
}
