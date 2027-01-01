/*
 * SingleConstraintTest.java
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
 * along with this program.  If not, see http://www.gnu.org/licenses/.
 */

package org.jacop;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.assertThatThrownBy;
import static org.junit.jupiter.api.Assertions.assertTimeoutPreemptively;

import java.io.StringReader;
import java.lang.reflect.Field;
import java.time.Duration;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.BiFunction;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.function.Predicate;
import java.util.function.Supplier;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;
import lombok.extern.slf4j.Slf4j;
import org.jacop.api.Copyable;
import org.jacop.api.SatisfiedPresent;
import org.jacop.api.Stateful;
import org.jacop.api.VarMap;
import org.jacop.constraints.AbsXeqY;
import org.jacop.constraints.AllDifferentLists;
import org.jacop.constraints.AllEqual;
import org.jacop.constraints.Alldiff;
import org.jacop.constraints.Alldifferent;
import org.jacop.constraints.AlldifferentExcept;
import org.jacop.constraints.AlldifferentExceptZero;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.Alternative;
import org.jacop.constraints.Among;
import org.jacop.constraints.AmongSeq;
import org.jacop.constraints.AmongVar;
import org.jacop.constraints.And;
import org.jacop.constraints.AndBoolSimple;
import org.jacop.constraints.AndBoolVector;
import org.jacop.constraints.ArcTimes;
import org.jacop.constraints.ArgMax;
import org.jacop.constraints.ArgMaxMonotone;
import org.jacop.constraints.ArgMin;
import org.jacop.constraints.Assignment;
import org.jacop.constraints.AtLeast;
import org.jacop.constraints.AtMost;
import org.jacop.constraints.BoolClause;
import org.jacop.constraints.CardinalityMatrix;
import org.jacop.constraints.ChannelImply;
import org.jacop.constraints.ChannelReif;
import org.jacop.constraints.Circuit;
import org.jacop.constraints.CircuitCost;
import org.jacop.constraints.Conditional;
import org.jacop.constraints.ConditionalSelect;
import org.jacop.constraints.ConjunctionSum;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.ConvexAllocation;
import org.jacop.constraints.ConvexCost;
import org.jacop.constraints.Count;
import org.jacop.constraints.CountBounds;
import org.jacop.constraints.CountValues;
import org.jacop.constraints.CountValuesBounds;
import org.jacop.constraints.CountVar;
import org.jacop.constraints.DecomposedConstraint;
import org.jacop.constraints.Decreasing;
import org.jacop.constraints.Deviation;
import org.jacop.constraints.Diff2;
import org.jacop.constraints.DifferenceCycles;
import org.jacop.constraints.Disjoint;
import org.jacop.constraints.DisjointConditional;
import org.jacop.constraints.Distance;
import org.jacop.constraints.ElementBool;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.ElementIntegerFast;
import org.jacop.constraints.ElementVariable;
import org.jacop.constraints.ElementVariableFast;
import org.jacop.constraints.EqBool;
import org.jacop.constraints.ExactCover;
import org.jacop.constraints.ExtensionalConflictVa;
import org.jacop.constraints.ExtensionalSupportMdd;
import org.jacop.constraints.ExtensionalSupportStr;
import org.jacop.constraints.ExtensionalSupportVa;
import org.jacop.constraints.GCC;
import org.jacop.constraints.GlobalCardinality;
import org.jacop.constraints.IfThen;
import org.jacop.constraints.IfThenBool;
import org.jacop.constraints.IfThenElse;
import org.jacop.constraints.IfThenElseBool;
import org.jacop.constraints.Implies;
import org.jacop.constraints.ImpliesNot;
import org.jacop.constraints.In;
import org.jacop.constraints.Increasing;
import org.jacop.constraints.IncreasingNValue;
import org.jacop.constraints.IncreasingSum;
import org.jacop.constraints.InterDistance;
import org.jacop.constraints.LateCount;
import org.jacop.constraints.Lex;
import org.jacop.constraints.LexChain;
import org.jacop.constraints.LexOrder;
import org.jacop.constraints.LinearBool;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.LinearIntDom;
import org.jacop.constraints.Max;
import org.jacop.constraints.MaxCliqueBound;
import org.jacop.constraints.MaxSimple;
import org.jacop.constraints.Member;
import org.jacop.constraints.Min;
import org.jacop.constraints.MinOfSums;
import org.jacop.constraints.MinSimple;
import org.jacop.constraints.MultiInterDistance;
import org.jacop.constraints.NoGood;
import org.jacop.constraints.Not;
import org.jacop.constraints.Or;
import org.jacop.constraints.OrBoolSimple;
import org.jacop.constraints.OrBoolVector;
import org.jacop.constraints.OverlappingAlldiff;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.constraints.Routes;
import org.jacop.constraints.Same;
import org.jacop.constraints.SeqPrecedeChain;
import org.jacop.constraints.Sequence;
import org.jacop.constraints.SoftAlldifferent;
import org.jacop.constraints.SoftGCC;
import org.jacop.constraints.Sort;
import org.jacop.constraints.Spread;
import org.jacop.constraints.StockingCost;
import org.jacop.constraints.Stretch;
import org.jacop.constraints.Subcircuit;
import org.jacop.constraints.Sum;
import org.jacop.constraints.SumBool;
import org.jacop.constraints.SumInt;
import org.jacop.constraints.SumWeight;
import org.jacop.constraints.SymmetricGCC;
import org.jacop.constraints.TableCover;
import org.jacop.constraints.UsedBy;
import org.jacop.constraints.ValuePrecede;
import org.jacop.constraints.Values;
import org.jacop.constraints.ViolationMeasure;
import org.jacop.constraints.XdivYeqZ;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.XexpYeqZ;
import org.jacop.constraints.XgtC;
import org.jacop.constraints.XgtY;
import org.jacop.constraints.XgteqC;
import org.jacop.constraints.XgteqY;
import org.jacop.constraints.XltY;
import org.jacop.constraints.XlteqC;
import org.jacop.constraints.XlteqY;
import org.jacop.constraints.XmodYeqZ;
import org.jacop.constraints.XmulCeqZ;
import org.jacop.constraints.XmulYeqC;
import org.jacop.constraints.XmulYeqZ;
import org.jacop.constraints.XmulYeqZSaturated;
import org.jacop.constraints.XneqC;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.Xor;
import org.jacop.constraints.XorSystem;
import org.jacop.constraints.XplusCeqZ;
import org.jacop.constraints.XplusClteqZ;
import org.jacop.constraints.XplusClteqZImplied;
import org.jacop.constraints.XplusCneqZ;
import org.jacop.constraints.XplusYeqC;
import org.jacop.constraints.XplusYeqZ;
import org.jacop.constraints.XplusYgtC;
import org.jacop.constraints.XplusYlteqZ;
import org.jacop.constraints.binpacking.Binpacking;
import org.jacop.constraints.binpacking.VectorBinpacking;
import org.jacop.constraints.cfn.CostNetwork;
import org.jacop.constraints.cfn.CostNetworkBound;
import org.jacop.constraints.cumulative.Cumulative;
import org.jacop.constraints.cumulative.CumulativeBasic;
import org.jacop.constraints.cumulative.CumulativeOptional;
import org.jacop.constraints.cumulative.CumulativeUnary;
import org.jacop.constraints.cumulative.CumulativeUnaryOptional;
import org.jacop.constraints.cumulative.Cumulatives;
import org.jacop.constraints.cumulative.EnergyPrecedence;
import org.jacop.constraints.cumulative.MultiCumulative;
import org.jacop.constraints.cumulative.UnaryTransition;
import org.jacop.constraints.diffn.Diffn;
import org.jacop.constraints.diffn.DiffnDecomposed;
import org.jacop.constraints.diffn.DiffnK;
import org.jacop.constraints.diffn.Nooverlap;
import org.jacop.constraints.geost.Dbox;
import org.jacop.constraints.geost.ExternalConstraint;
import org.jacop.constraints.geost.Geost;
import org.jacop.constraints.geost.GeostObject;
import org.jacop.constraints.geost.InArea;
import org.jacop.constraints.geost.NonOverlapping;
import org.jacop.constraints.geost.Shape;
import org.jacop.constraints.graph.ArborescenceBound;
import org.jacop.constraints.graph.BoundedPath;
import org.jacop.constraints.graph.ColouredSpanningTreeBound;
import org.jacop.constraints.graph.Forest;
import org.jacop.constraints.graph.Reachable;
import org.jacop.constraints.knapsack.Knapsack;
import org.jacop.constraints.knapsack.KnapsackDP;
import org.jacop.constraints.knapsack.KnapsackRowBounds;
import org.jacop.constraints.lp.LinearRelaxation;
import org.jacop.constraints.lp.TreeCuts;
import org.jacop.constraints.netflow.Arithmetic;
import org.jacop.constraints.netflow.NetworkBuilder;
import org.jacop.constraints.netflow.NetworkFlow;
import org.jacop.constraints.netflow.simplex.Node;
import org.jacop.constraints.regular.CostMdd;
import org.jacop.constraints.regular.CostRegular;
import org.jacop.constraints.regular.MultiCostRegular;
import org.jacop.constraints.regular.Regular;
import org.jacop.constraints.table.BinaryBitTable;
import org.jacop.constraints.table.HybridTable;
import org.jacop.constraints.table.NegativeTable;
import org.jacop.constraints.table.Restriction;
import org.jacop.constraints.table.SimpleTable;
import org.jacop.constraints.table.Table;
import org.jacop.constraints.table.TableReified;
import org.jacop.core.AffineView;
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.LazyBitSetDomain;
import org.jacop.core.SmallDenseDomain;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.core.Var;
import org.jacop.lcg.AtomicTrail;
import org.jacop.lcg.EntryList;
import org.jacop.lcg.LinearForm;
import org.jacop.search.ConsistencyListener;
import org.jacop.search.CreditCalculator;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMax;
import org.jacop.search.IndomainMin;
import org.jacop.search.IndomainRandom;
import org.jacop.search.InputOrderSelect;
import org.jacop.search.Lds;
import org.jacop.search.MultiObjective;
import org.jacop.search.PrioritySearch;
import org.jacop.search.RandomSelect;
import org.jacop.search.Search;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.Shaving;
import org.jacop.search.SimpleSelect;
import org.jacop.search.SimpleSolutionListener;
import org.jacop.search.SmallestDomain;
import org.jacop.search.SplitSelect;
import org.jacop.search.free.RestartNoGoods;
import org.jacop.search.ls.LocalSearch;
import org.jacop.search.restart.ConstantCalculator;
import org.jacop.search.restart.RestartHook;
import org.jacop.search.restart.RestartSearch;
import org.jacop.util.DominatorTree;
import org.jacop.util.Mdd;
import org.jacop.util.QueueForward;
import org.jacop.util.fsm.Fsm;
import org.jacop.util.fsm.FsmState;
import org.jacop.util.fsm.FsmTransition;
import org.jacop.util.fsm.RegularExpressionParser;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.extension.BeforeEachCallback;
import org.junit.jupiter.api.extension.ExtendWith;
import org.junit.jupiter.api.extension.ExtensionContext;

/**
 * It is performing testing based on simple problems containing only one constraint.
 *
 * @author Radoslaw Szymanek and Krzysztof Kuchcinski
 * @version 5.0
 */
@ExtendWith(SingleConstraintTest.TestWatcherExtension.class)
@Slf4j
class SingleConstraintTest extends TestHelper {

  @Test
  void scopeKeepsTheFirstOccurrenceOrderOfDistinctVariables() {
    // the scope of a small constraint is an array instead of a LinkedHashSet (20 % of the heap of
    // ma-path-finding ins_g32_p20_a10 while posting); it must stay the same set, in the same order
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar y = new IntVar(store, "y", 0, 5);
    IntVar z = new IntVar(store, "z", 0, 10);
    IntVar w = new IntVar(store, "w", 0, 1);
    Constraint small = new XplusYeqZ(x, x, z);
    assertThat(small.arguments()).containsExactly(x, z);
    assertThat(small.arguments()).isEqualTo(new LinkedHashSet<>(List.of(x, z)));
    Set<Var> smallScope = small.arguments();
    assertThat(smallScope).hasSameHashCodeAs(new LinkedHashSet<>(List.of(x, z)));
    assertThat(smallScope).doesNotContain(y);
    assertThatThrownBy(() -> smallScope.add(y)).isInstanceOf(UnsupportedOperationException.class);
    IntVar[] many = new IntVar[12];
    for (int i = 0; i < many.length; i++) {
      many[i] = i % 3 == 0 ? w : new IntVar(store, "m" + i, 0, 1);
    }
    Constraint large = new SumBool(Arrays.copyOf(many, many.length, IntVar[].class), "<=", y);
    LinkedHashSet<Var> expected = new LinkedHashSet<>(Arrays.asList(many));
    expected.add(y);
    assertThat(large.arguments()).containsExactlyInAnyOrderElementsOf(expected);
    Set<Var> largeScope = large.arguments();
    assertThatThrownBy(() -> largeScope.remove(w))
        .isInstanceOf(UnsupportedOperationException.class);
  }

  @Test
  void testAnonymousConstraint() {

    Function<IntVar[], Constraint> listXeqY =
        (IntVar[] list) ->
            new Constraint(list) {

              @Override
              public void consistency(Store store) {

                do {

                  store.propagationHasOccurred = false;

                  for (int i = 0; i < list.length - 1; i++) {

                    IntVar x = list[i];
                    IntVar y = list[i + 1];

                    x.domain.in(store.level, x, y.domain);
                    y.domain.in(store.level, y, x.domain);
                  }

                } while (store.propagationHasOccurred);
              }
            };

    Store store = new Store();

    int xLength = 3;
    int xSize = 2;
    IntVar[] x = getIntVars(store, "vars", xLength, xSize);

    store.impose(listXeqY.apply(x));

    store.print();
    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(2);
  }

  @Test
  void testOverlappingAlldiffFailsWhenTheOwnVariablesCannotShare() {

    // x in 1..2 and z in 3..4 cannot share a value, so x, w1, w2, w3 and z need five of four
    // values;
    // each alldifferent apart is domain consistent
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 2);
    IntVar w1 = new IntVar(store, "w1", 1, 4);
    IntVar w2 = new IntVar(store, "w2", 1, 4);
    IntVar w3 = new IntVar(store, "w3", 1, 4);
    IntVar z = new IntVar(store, "z", 3, 4);
    IntVar[] s = {x, w1, w2, w3};
    IntVar[] t = {w1, w2, w3, z};

    store.impose(new Alldistinct(s));
    store.impose(new Alldistinct(t));
    assertThat(store.consistency()).isTrue();

    store.impose(new OverlappingAlldiff(s, t));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testOverlappingAlldiffPrunesWhatTwoAlldistinctsMiss() {

    // w1 and w2 take two of 1..3 and x and z both take the third, which must be 2
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 2, 3);
    IntVar w1 = new IntVar(store, "w1", 1, 3);
    IntVar w2 = new IntVar(store, "w2", 1, 3);
    IntVar z = new IntVar(store, "z", 1, 2);
    IntVar[] s = {x, w1, w2};
    IntVar[] t = {w1, w2, z};

    store.impose(new Alldistinct(s));
    store.impose(new Alldistinct(t));
    assertThat(store.consistency()).isTrue();
    assertThat(x.getSize()).isEqualTo(2);

    store.impose(new OverlappingAlldiff(s, t));
    assertThat(store.consistency()).isTrue();
    assertThat(x.value()).isEqualTo(2);
    assertThat(z.value()).isEqualTo(2);
    assertThat(w1.dom().contains(2)).isFalse();
    assertThat(noOfAllSolutions(store, new IntVar[] {x, w1, w2, z})).isEqualTo(2);
  }

  @Test
  void testNegatedIfThen() {

    Store store = new Store();

    int xLength = 3;
    int xSize = 2;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);

    IfThen ifThen = new IfThen(new XneqY(x[0], x[1]), new XeqY(x[1], x[2]));

    Not not = new Not(ifThen);
    store.impose(not);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(2);
  }

  @Test
  void testInvalidTable() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 3;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);
    int[][] tuples = {{0, 0, 0}, {1, 1, 1}, {2, 2, 2}, {1, 2, 1}, {2, 2, 1}, {2, 0, 0}};

    assertThatThrownBy(() -> new Table(x, tuples)).isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testBinaryBitTableAgainstBruteForce() {
    Random random = new Random(20261114);
    for (int trial = 0; trial < 300; trial++) {
      Store store = new Store();
      int span = 3 + random.nextInt(trial % 3 == 0 ? 70 : 6);
      int n = 3 + random.nextInt(2);
      IntVar[] v = new IntVar[n];
      for (int i = 0; i < n; i++) {
        v[i] = randomVar(store, "v" + i, -1, span - 2, random);
      }
      int tables = 1 + random.nextInt(4);
      List<int[]> scopes = new ArrayList<>();
      List<Set<Long>> relations = new ArrayList<>();
      for (int t = 0; t < tables; t++) {
        int a = random.nextInt(n);
        int b = (a + 1 + random.nextInt(n - 1)) % n;
        int[][] tuples = new int[1 + random.nextInt(4 * span)][];
        Set<Long> pairs = new HashSet<>();
        for (int k = 0; k < tuples.length; k++) {
          tuples[k] = new int[] {random.nextInt(span + 2) - 2, random.nextInt(span + 2) - 2};
          pairs.add(((long) tuples[k][0] << 32) ^ (tuples[k][1] & 0xffffffffL));
        }
        scopes.add(new int[] {a, b});
        relations.add(pairs);
        store.impose(new BinaryBitTable(v[a], v[b], tuples));
      }
      long expected =
          bruteForce(
                  v,
                  assignment -> {
                    for (int t = 0; t < scopes.size(); t++) {
                      int[] sc = scopes.get(t);
                      long key =
                          ((long) assignment[sc[0]] << 32) ^ (assignment[sc[1]] & 0xffffffffL);
                      if (!relations.get(t).contains(key)) {
                        return false;
                      }
                    }
                    return true;
                  })
              .size();
      if (tables == 1 && store.consistency()) {
        // a single table is domain consistent: every value left has a support
        int[] sc = scopes.get(0);
        for (int side = 0; side < 2; side++) {
          IntVar p = v[sc[side]];
          IntVar q = v[sc[1 - side]];
          for (int value : valuesOf(p)) {
            boolean supported = false;
            for (int w : valuesOf(q)) {
              long key =
                  side == 0
                      ? ((long) value << 32) ^ (w & 0xffffffffL)
                      : ((long) w << 32) ^ (value & 0xffffffffL);
              supported |= relations.get(0).contains(key);
            }
            assertThat(supported).as("trial " + trial + " value " + value + " of " + p).isTrue();
          }
        }
      }
      assertThat((long) countSolutions(store, v, random)).as("trial " + trial).isEqualTo(expected);
    }
  }

  /**
   * An element with its index fixed and a reification or an implication with its Boolean fixed
   * during search rewrite themselves to an equality and to the nested constraint; the solutions
   * stay those of the original constraints.
   */
  @Test
  void testRewritingDuringSearchKeepsSolutions() {
    Random random = new Random(20261115);
    for (int trial = 0; trial < 200; trial++) {
      Store store = new Store();
      IntVar[] v = new IntVar[7];
      v[0] = new IntVar(store, "i", 1, 3);
      for (int k = 1; k <= 4; k++) {
        v[k] = new IntVar(store, "x" + k, 0, 2 + random.nextInt(2));
      }
      v[5] = new IntVar(store, "b", 0, 1);
      v[6] = new IntVar(store, "c", 0, 1);
      store.impose(new ElementVariableFast(v[0], new IntVar[] {v[1], v[2], v[3]}, v[4]));
      store.impose(new Reified(new XlteqY(v[1], v[2]), v[5]));
      store.impose(new Implies(v[6], new XneqY(v[2], v[3])));
      long expected =
          bruteForce(
                  v,
                  a ->
                      a[4] == a[a[0]]
                          && (a[5] == 1) == (a[1] <= a[2])
                          && (a[6] == 0 || a[2] != a[3]))
              .size();
      assertThat((long) countSolutions(store, v, random)).as("trial " + trial).isEqualTo(expected);
    }
  }

  /**
   * A rewriting during search imposes its target at the current level, which copies the lists of
   * constraints of each variable whose domain is not of that level yet. On variables in thousands
   * of constraints these copies, one per level, took more than 5 GB in 40 s of XCSP 2025
   * LotteryDesign-32-6-6-2-3000. An implication over such a variable is not rewritten: the domain
   * stays the one of the root, and the implication still propagates.
   */
  @Test
  void testNoRewritingCopiesALongListOfConstraints() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 9);
    IntVar y = new IntVar(store, "y", 0, 9);
    IntVar b = new IntVar(store, "b", 0, 1);
    for (int k = 0; k < 100; k++) {
      store.impose(new XneqY(x, new IntVar(store, "z" + k, 0, 9)));
    }
    store.impose(new Implies(b, new XneqY(x, y)));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().stamp()).isLessThan(store.level);
    y.domain.in(store.level, y, 3, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().contains(3)).isFalse();
    store.removeLevel(store.level);
    store.setLevel(store.level - 1);

    // a variable in a few constraints is still rewritten onto
    Store small = new Store();
    IntVar u = new IntVar(small, "u", 0, 9);
    IntVar w = new IntVar(small, "w", 0, 9);
    IntVar c = new IntVar(small, "c", 0, 1);
    small.impose(new Implies(c, new XneqY(u, w)));
    assertThat(small.consistency()).isTrue();
    small.setLevel(small.level + 1);
    c.domain.in(small.level, c, 1, 1);
    assertThat(small.consistency()).isTrue();
    assertThat(u.dom().stamp()).isEqualTo(small.level);
  }

  @Test
  void testInvalidSimpleTable() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 3;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);
    int[][] tuples = {{0, 0, 0}, {1, 1, 1}, {2, 2, 2}, {1, 2, 1}, {2, 2, 1}, {2, 0, 0}};

    assertThatThrownBy(() -> new SimpleTable(x, tuples))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testSimpleTable() {

    Store store = new Store();

    int xLength = 3;
    int xSize = 3;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);
    int[][] tuples = {{0, 0, 0}, {1, 1, 1}, {2, 2, 2}, {1, 2, 1}, {2, 2, 1}, {2, 0, 0}};

    SimpleTable c = new SimpleTable(x, tuples);
    store.impose(c);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(6);
  }

  @Test
  void testBinpacking() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 3;
    IntVar[] items = getIntVars(store, "item", xLength, xSize);
    int[] itemSize = {1, 2, 1, 2};
    IntVar[] binLoad = getIntVars(store, "binLoad", xSize, 4);
    Binpacking c = new Binpacking(items, binLoad, itemSize, 0);
    store.impose(c);

    store.print();
    int noOfSolutions =
        noOfAllSolutions(
            store,
            Stream.concat(Arrays.stream(items), Arrays.stream(binLoad)).toArray(IntVar[]::new));

    assertThat(noOfSolutions).isEqualTo(42);
  }

  // Among ignored events on the count variable, so when the count variable was also in the list
  // its value was never counted and wrong solutions were accepted, e.g. x = [3, 3, 1] with
  // n = x[2] and K = {1}. Such models are now rejected.
  @Test
  void testAmongRejectsCountVariableInList() {

    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 0, 3), new IntVar(store, "x1", 1, 3), new IntVar(store, "x2", 0, 3)
    };

    assertThatThrownBy(() -> new Among(x, new IntervalDomain(1, 1), x[2]))
        .isInstanceOf(IllegalArgumentException.class);
  }

  // AmongVar gave wrong solutions and removed supported values when x, y and n shared variables,
  // e.g. x = [a], y = [n, b, c] removed a supported value of a. Such models are now rejected.
  @Test
  void testAmongVarRejectsSharedVariables() {

    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 3);
    IntVar b = new IntVar(store, "b", 0, 3);
    IntVar n = new IntVar(store, "n", 0, 3);

    assertThatThrownBy(() -> new AmongVar(new IntVar[] {a}, new IntVar[] {n, b}, n))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new AmongVar(new IntVar[] {a, b}, new IntVar[] {b}, n))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new AmongVar(new IntVar[] {a, n}, new IntVar[] {b}, n))
        .isInstanceOf(IllegalArgumentException.class);
  }

  // Bins numbered from a negative value: the lower bound pruning indexed a BitSet by bin number
  // and threw NegativeArraySizeException or IndexOutOfBoundsException.
  @Test
  void testBinpackingNegativeBinNumbers() {

    Store store = new Store();
    IntVar[] items = {
      new IntVar(store, "i0", -4, -2),
      new IntVar(store, "i1", -4, -2),
      new IntVar(store, "i2", -4, -2)
    };
    IntVar[] binLoad = getIntVars(store, "binLoad", 3, 7);
    store.impose(new Binpacking(items, binLoad, new int[] {3, 2, 1}, -4));

    int noOfSolutions =
        noOfAllSolutions(
            store,
            Stream.concat(Arrays.stream(items), Arrays.stream(binLoad)).toArray(IntVar[]::new));

    assertThat(noOfSolutions).isEqualTo(27);
  }

  // Sizes (w, 80 - w) in bins of capacity (100, 100): every item takes 80 of the 200 of the summed
  // dimension, so no bin holds three items and seven items need four bins. Each dimension alone
  // fits them in three bins; only the surrogate dimension of VectorBinpacking sees it at the root.
  @Test
  void testVectorBinpackingSurrogateDimension() {
    int[] first = {10, 20, 30, 40, 50, 60, 70};
    int[][] w = {first, Arrays.stream(first).map(v -> 80 - v).toArray()};
    int[][] capacity = {{100, 100, 100}, {100, 100, 100}};

    Store perDimension = new Store();
    IntVar[] bins = getIntVars(perDimension, "x", 7, 3);
    IntVar[][] load = {
      getIntVars(perDimension, "a", 3, 101), getIntVars(perDimension, "b", 3, 101)
    };
    for (int d = 0; d < 2; d++) {
      perDimension.impose(new Binpacking(bins, load[d], w[d]));
    }
    assertThat(perDimension.consistency()).isTrue();

    Store store = new Store();
    IntVar[] x = getIntVars(store, "x", 7, 3);
    new VectorBinpacking(store, x, capacity, w, 0).imposeDecomposition(store);
    assertThat(store.consistency()).isFalse();
  }

  // Items of weight zero were dropped from the constraint, so their bin variables could take
  // values outside the bins (MiniZinc bin_packing_capa and bin_packing_load require every item
  // to be in one of the bins).
  @Test
  void testBinpackingZeroWeightItemInExistingBin() {

    Store store = new Store();
    IntVar[] items = {new IntVar(store, "i0", 0, 3), new IntVar(store, "i1", 0, 3)};
    IntVar[] binLoad = getIntVars(store, "binLoad", 2, 3);
    store.impose(new Binpacking(items, binLoad, new int[] {0, 2}, 1));

    int noOfSolutions =
        noOfAllSolutions(
            store,
            Stream.concat(Arrays.stream(items), Arrays.stream(binLoad)).toArray(IntVar[]::new));

    // i0 in {1, 2}, i1 in {1, 2}
    assertThat(noOfSolutions).isEqualTo(4);
  }

  // The constructor without minBin computes the first bin from items of non-zero weight, but it
  // started from the first item even when its weight was zero, shifting all bins.
  @Test
  void testBinpackingDefaultMinBinIgnoresZeroWeightItems() {

    Store store = new Store();
    IntVar[] items = {
      new IntVar(store, "i0", 0, 2), new IntVar(store, "i1", 1, 2), new IntVar(store, "i2", 2, 2)
    };
    IntVar[] binLoad = {new IntVar(store, "l1", 0, 0), new IntVar(store, "l2", 4, 4)};
    store.impose(new Binpacking(items, binLoad, new int[] {0, 3, 1}));

    int noOfSolutions =
        noOfAllSolutions(
            store,
            Stream.concat(Arrays.stream(items), Arrays.stream(binLoad)).toArray(IntVar[]::new));

    // bins are 1 and 2: i1 = i2 = 2, i0 in {1, 2}
    assertThat(noOfSolutions).isEqualTo(2);
  }

  // The total weight of all items exceeded Integer.MAX_VALUE and overflowed, so the constraint
  // failed on a satisfiable problem.
  @Test
  void testBinpackingTotalWeightAboveIntRange() {

    Store store = new Store();
    IntVar[] items = getIntVars(store, "item", 5, 5);
    IntVar[] binLoad = new IntVar[5];
    for (int i = 0; i < binLoad.length; i++) {
      binLoad[i] = new IntVar(store, "binLoad" + i, 0, IntDomain.MAX_INT);
    }
    int[] w = new int[5];
    Arrays.fill(w, 500_000_000);
    store.impose(new Binpacking(items, binLoad, w, 0));

    // one item per bin
    assertThat(noOfAllSolutions(store, items)).isEqualTo(120);
  }

  // Changes made by Binpacking itself are not queued again by the store, and bins affected by its
  // own pruning were not processed again. Here the propagator fixed item 0 to bin 3 and removed
  // bin 3 from item 2, but did not process bin 1 again, whose load can then be at most 10.
  @Test
  void testBinpackingReachesFixpoint() {

    Store store = new Store();
    int[][] binDomains = {{1, 3}, {0, 1, 2}, {0, 2, 3}, {0, 1, 2}, {0, 1, 2}, {3}, {1}};
    IntVar[] items = new IntVar[binDomains.length];
    for (int i = 0; i < items.length; i++) {
      items[i] = new IntVar(store, "item" + i);
      for (int v : binDomains[i]) {
        items[i].addDom(v, v);
      }
    }
    IntVar[] binLoad = {
      new IntVar(store, "l0"),
      new IntVar(store, "l1", 1, 11),
      new IntVar(store, "l2", 0, 11),
      new IntVar(store, "l3", 9, 11)
    };
    binLoad[0].addDom(0, 2);
    binLoad[0].addDom(6, 11);
    store.impose(new Binpacking(items, binLoad, new int[] {5, 1, 3, 5, 8, 5, 1}, 0));

    assertThat(store.consistency()).isTrue();
    assertThat(items[0].value()).isEqualTo(3);
    assertThat(binLoad[3].value()).isEqualTo(10);
    assertThat(binLoad[1].max()).isEqualTo(10);
  }

  // Bins of capacity 9 hold 3, 2, 6 and 6, so their free space is 6, 7, 3 and 3: the items 5, 5
  // and 4 cannot all be packed. The bin-count lower bound used capacity 9 and padded only bins
  // with items (reduction R0), and was switched off once every bin was used; with the largest free
  // space as capacity (reduction RMin) it detects the failure.
  @Test
  void testBinpackingLowerBoundWithAllBinsUsed() {

    Store store = new Store();
    IntVar[] items = new IntVar[9];
    for (int i = 0; i < 4; i++) {
      items[i] = new IntVar(store, "f" + i, i, i);
    }
    for (int i = 4; i < 9; i++) {
      items[i] = new IntVar(store, "x" + i, 0, 3);
    }
    IntVar[] binLoad = getIntVars(store, "binLoad", 4, 10);
    store.impose(new Binpacking(items, binLoad, new int[] {3, 2, 6, 6, 5, 1, 2, 4, 5}, 0));

    assertThat(store.consistency()).isFalse();
  }

  // Items 6, 4, 4, 2 and 2 fill two bins of capacity 9 exactly, which even sizes cannot do. L2
  // gives two bins; the dual feasible function f_CCM1 with lambda = 2 maps the sizes to 6, 4, 4, 2,
  // 2 and the capacity to 8, so three bins are needed.
  @Test
  void testBinpackingDualFeasibleFunctionBound() {

    Store store = new Store();
    IntVar[] items = getIntVars(store, "item", 5, 2);
    IntVar[] binLoad = getIntVars(store, "binLoad", 2, 10);
    store.impose(new Binpacking(items, binLoad, new int[] {2, 6, 4, 2, 4}, 0));

    assertThat(store.consistency()).isFalse();
  }

  // Bins 0 and 1 hold 4 and 5 and have 5 free; the three items of size 6 must go to bins 2 and 3.
  // With capacity 10 the virtual items are 5, 5, 0 and 0 and every bound allows four bins.
  // Reduction RMax adds 1 to the capacity and to the virtual items, which become 6, 6, 1 and 1:
  // five items larger than half of 11 need five bins.
  @Test
  void testBinpackingLowerBoundReductionRMax() {

    Store store = new Store();
    int[] w = {4, 6, 1, 6, 2, 4, 5, 6};
    IntVar[] items = getIntVars(store, "item", w.length, 4);
    items[5] = new IntVar(store, "fixed0", 0, 0);
    items[6] = new IntVar(store, "fixed1", 1, 1);
    IntVar[] binLoad = {
      new IntVar(store, "l0", 0, 9),
      new IntVar(store, "l1", 0, 10),
      new IntVar(store, "l2", 0, 10),
      new IntVar(store, "l3", 0, 10)
    };
    store.impose(new Binpacking(items, binLoad, w, 0));

    assertThat(store.consistency()).isFalse();
  }

  // Bins 0 and 1 take at most 3, so each holds at most one of the items 2, 2, 2 and 3; bin 2 gets
  // at least two items and a load of at least 2 + 2. The load coherence and NoSum give only 3.
  @Test
  void testBinpackingCardinalityFromLoads() {

    Store store = new Store();
    IntVar[] items = getIntVars(store, "item", 4, 3);
    IntVar[] binLoad = {
      new IntVar(store, "l0", 0, 3), new IntVar(store, "l1", 0, 3), new IntVar(store, "l2", 0, 9)
    };
    store.impose(
        new Binpacking(items, binLoad, new int[] {2, 2, 2, 3}, 0).cardinalityReasoning(true));

    assertThat(store.consistency()).isTrue();
    assertThat(binLoad[2].min()).isEqualTo(4);
  }

  // A copy of a bin packing with card variables dropped linearRulesOnly: the copy ran the
  // subset-sum rules the original leaves out, and failed where the original does not. Bin 1 must
  // weigh exactly 16, which no subset of the items 1, 4, 9, 9, 8 does; the load sums and the card
  // rules alone do not see it.
  @Test
  void testBinpackingCopyWithCardKeepsLinearRulesOnly() {
    int[] w = {1, 4, 9, 9, 8};
    Store store = new Store();
    IntVar[] items = getIntVars(store, "item", 5, 2);
    IntVar[] binLoad = {new IntVar(store, "l0", 15, 17), new IntVar(store, "l1", 16, 16)};
    IntVar[] card = {new IntVar(store, "c0", 0, 5), new IntVar(store, "c1", 0, 5)};
    Binpacking original = new Binpacking(items, binLoad, w, 0, card).linearRulesOnly();
    store.impose(original);
    assertThat(store.consistency()).isTrue();

    Store target = new Store();
    Map<Var, Var> copies = new HashMap<>();
    VarMap map =
        new VarMap() {
          @Override
          public Store target() {
            return target;
          }

          @Override
          @SuppressWarnings("unchecked")
          public <V extends Var> V get(V v) {
            return (V)
                copies.computeIfAbsent(v, k -> new IntVar(target, ((IntVar) k).dom().cloneLight()));
          }
        };
    target.impose(original.copy(map));
    assertThat(target.consistency()).isTrue();

    // with every rule the subset sums of bin 1 fail
    Store full = new Store();
    IntVar[] fullItems = getIntVars(full, "item", 5, 2);
    IntVar[] fullLoad = {new IntVar(full, "l0", 15, 17), new IntVar(full, "l1", 16, 16)};
    IntVar[] fullCard = {new IntVar(full, "c0", 0, 5), new IntVar(full, "c1", 0, 5)};
    full.impose(new Binpacking(fullItems, fullLoad, w, 0, fullCard));
    assertThat(full.consistency()).isFalse();
  }

  // Bin 0 holds at least two items and at most 5, so the item of size 5 cannot go there: the
  // lightest other item makes 6 ("too big", Derval, Régin and Schaus 2018).
  @Test
  void testBinpackingCardinalityTooBig() {

    Store store = new Store();
    IntVar[] items = getIntVars(store, "item", 4, 2);
    IntVar[] binLoad = {new IntVar(store, "l0", 0, 5), new IntVar(store, "l1", 0, 10)};
    IntVar[] card = {new IntVar(store, "c0", 2, 4), new IntVar(store, "c1", 0, 4)};
    store.impose(new Binpacking(items, binLoad, new int[] {5, 3, 1, 1}, 0, card));

    assertThat(store.consistency()).isTrue();
    assertThat(items[0].singleton(1)).isTrue();
  }

  // Bins 0 and 1 hold at least 2 + 1 of the six items, so bins 2 and 3 together hold at most 3,
  // and items 2, 3 and 5 can only go there. Item 4 is out of bin 2 although each bin alone could
  // still take it: bin 2 has room for one more item and bin 3 is not full either.
  @Test
  void testBinpackingGroupOfBinsIsFull() {

    Store store = new Store();
    IntVar[] items = {
      new IntVar(store, "x0", 0, 1),
      new IntVar(store, "x1", 0, 0),
      new IntVar(store, "x2", 2, 3),
      new IntVar(store, "x3", 2, 3),
      new IntVar(store, "x4", 0, 2),
      new IntVar(store, "x5", 2, 3)
    };
    IntVar[] binLoad = {
      new IntVar(store, "l0", 5, 7),
      new IntVar(store, "l1", 2, 5),
      new IntVar(store, "l2", 1, 4),
      new IntVar(store, "l3", 2, 5)
    };
    IntVar[] card = {
      new IntVar(store, "c0", 2, 3),
      new IntVar(store, "c1", 1, 2),
      new IntVar(store, "c2", 1, 2),
      new IntVar(store, "c3", 2, 2)
    };
    store.impose(new Binpacking(items, binLoad, new int[] {2, 3, 1, 4, 3, 2}, 0, card));

    assertThat(store.consistency()).isTrue();
    assertThat(items[4].max()).isEqualTo(1);
  }

  // The items of weight 0 are counted too: three items and two bins of at most one item each.
  @Test
  void testBinpackingCardinalityCountsZeroWeights() {

    Store store = new Store();
    IntVar[] items = getIntVars(store, "item", 3, 2);
    IntVar[] binLoad = getIntVars(store, "binLoad", 2, 10);
    IntVar[] card = getIntVars(store, "card", 2, 2);
    store.impose(new Binpacking(items, binLoad, new int[] {0, 4, 0}, 0, card));

    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testBinpackingCardinalityRejectsSharedVariable() {

    Store store = new Store();
    IntVar[] items = getIntVars(store, "item", 3, 2);
    IntVar[] binLoad = getIntVars(store, "binLoad", 2, 10);
    IntVar[] card = {binLoad[0], new IntVar(store, "c1", 0, 3)};

    assertThatThrownBy(() -> new Binpacking(items, binLoad, new int[] {1, 2, 3}, 0, card))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testCheckForInputDuplicationSkippsingSingletons2() {

    Store store = new Store();
    int xLength = 4;
    IntVar[] list = getIntVars(store, "list", xLength, 2);
    IntVar dubleton = new IntVar(store, "dubleton", 2, 3);
    IntVar[] parameters = Arrays.copyOf(list, xLength + 2);
    parameters[xLength] = dubleton;
    parameters[xLength + 1] = dubleton;

    Set<Var> dubletons = DecomposedConstraint.getDubletonsSkipSingletons(parameters);

    assertThat(dubletons).hasSize(1);
  }

  @Test
  void testCheckForInputDuplicationSkippsingSingletons1() {

    Store store = new Store();
    int xLength = 4;
    IntVar[] list = getIntVars(store, "list", xLength, 2);
    IntVar dubleton = new IntVar(store, "dubleton", 2, 2);
    IntVar[] parameters = Arrays.copyOf(list, xLength + 2);
    parameters[xLength] = dubleton;
    parameters[xLength + 1] = dubleton;

    Set<Var> dubletons = DecomposedConstraint.getDubletonsSkipSingletons(parameters);

    assertThat(dubletons).isEmpty();
  }

  @Test
  void testSubcircuit() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 5;
    IntVar[] list = getIntVars(store, "list", xLength, xSize);
    Subcircuit c = new Subcircuit(list);
    store.impose(c);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, list);

    assertThat(noOfSolutions).isEqualTo(21);
  }

  @Test
  void testInvalidSubcircuit() {

    Store store = new Store();
    IntVar[] list = getIntVars(store, "list", 3, 3);
    list[list.length - 1] = list[0];
    assertThatThrownBy(() -> new Subcircuit(list)).isInstanceOf(IllegalArgumentException.class);
  }

  // Subcircuit picks the dominance root at random; the choice must come from a fixed seed so the
  // same model explores the same search tree on every run.
  @Test
  void testSubcircuitSearchIsReproducible() {

    Set<Integer> failures = new HashSet<>();
    for (int run = 0; run < 4; run++) {
      Store store = new Store();
      IntVar[] x = new IntVar[8];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 1, x.length);
      }
      store.impose(new Subcircuit(x));
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      search.setPrintInfo(false);
      search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));
      // 1 + sum over k = 2..8 of C(8, k) * (k - 1)! subcircuits
      assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(16_065);
      failures.add(search.getWrongDecisions());
    }
    assertThat(failures).hasSize(1);
  }

  // x is a subcircuit when x[i] = i + 1 marks node i as outside the circuit and the other nodes
  // follow x as successors around exactly one cycle (no cycle at all is allowed too).
  private static boolean isSubcircuit(int[] x) {
    int n = x.length;
    int start = -1;
    int inCircuit = 0;
    for (int i = 0; i < n; i++) {
      if (x[i] < 1 || x[i] > n) {
        return false;
      }
      if (x[i] != i + 1) {
        start = i;
        inCircuit++;
      }
    }
    if (inCircuit == 0) {
      return true;
    }
    int length = 0;
    int node = start;
    do {
      node = x[node] - 1;
      length++;
    } while (node != start && length <= n);
    return node == start && length == inCircuit;
  }

  // Domains mix values inside 1..n with values outside it, so the first propagation also has to
  // trim the list to 1..n.
  private static IntVar[] randomSubcircuitVars(Store store, int n, Random random) {
    IntVar[] x = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = randomSubsetVar(store, "x" + (i + 1), random.nextInt(4) == 0 ? 0 : 1, n, random);
      if (random.nextInt(8) == 0) {
        x[i].addDom(n + 1, n + 1);
      }
    }
    return x;
  }

  // Subcircuit is not idempotent on purpose: dominator pruning pauses after calls that find
  // nothing. So the walk checks that no solution is lost, and not the fixpoint.
  @Test
  void subcircuitKeepsSupports() {
    Random random = new Random(31);
    for (int run = 0; run < 3000; run++) {
      Store store = new Store();
      IntVar[] x = randomSubcircuitVars(store, 1 + random.nextInt(6), random);
      String instance = "run " + run + " subcircuit " + domainsOf(x);
      store.impose(new Subcircuit(x));
      checkSupportsAndFixpointAlongRandomWalk(
          instance,
          store,
          x,
          vs -> bruteForce(vs, SingleConstraintTest::isSubcircuit),
          () -> domainsOf(x),
          random);
    }
  }

  // Nodes 3, 4 and 5 must be on the circuit, so nodes 1 and 2 stay out. Their component is found
  // inside the search that starts at node 1, and the component pruning used to leave it unchecked.
  @Test
  void subcircuitKeepsNodesOutsideTheCircuitComponentOut() {
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", 1, 3);
    IntVar x2 = new IntVar(store, "x2", 1, 2);
    IntVar x3 = new IntVar(store, "x3", 4, 5);
    IntVar x4 = new IntVar(store, "x4", 3, 3);
    x4.addDom(5, 5);
    IntVar x5 = new IntVar(store, "x5", 3, 4);
    // only the component pruning, dominator pruning would find this too
    System.setProperty("sub_circuit_dominance_pruning", "false");
    try {
      store.impose(new Subcircuit(new IntVar[] {x1, x2, x3, x4, x5}));
    } finally {
      System.clearProperty("sub_circuit_dominance_pruning");
    }

    assertThat(store.consistency()).isTrue();
    assertThat(x1.singleton(1)).as("%s", x1).isTrue();
    assertThat(x2.singleton(2)).as("%s", x2).isTrue();
  }

  @Test
  void subcircuitFindsExactlyTheBruteForceSolutions() {
    Random random = new Random(37);
    for (int run = 0; run < 1500; run++) {
      Store store = new Store();
      IntVar[] x = randomSubcircuitVars(store, 1 + random.nextInt(6), random);
      String instance = "run " + run + " subcircuit " + domainsOf(x);
      Set<String> expected =
          bruteForce(x, SingleConstraintTest::isSubcircuit).stream()
              .map(Arrays::toString)
              .collect(Collectors.toSet());
      store.impose(new Subcircuit(x));

      Set<String> found = new HashSet<>();
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.setSolutionListener(
          new SimpleSolutionListener<>() {
            @Override
            public boolean executeAfterSolution(Search<IntVar> s, SelectChoicePoint<IntVar> sel) {
              int[] solution = Arrays.stream(x).mapToInt(IntVar::value).toArray();
              assertThat(isSubcircuit(solution))
                  .as(instance + " " + Arrays.toString(solution))
                  .isTrue();
              found.add(Arrays.toString(solution));
              return super.executeAfterSolution(s, sel);
            }
          });
      search.getSolutionListener().searchAll(true);
      search.labeling(store, new SimpleSelect<>(x, null, new IndomainRandom<>(run)));
      assertThat(found).as(instance).isEqualTo(expected);
    }
  }

  // a dominates b iff b cannot be reached from the root once a is removed (a != root)
  @Test
  void dominatorTreeMatchesReachability() {
    Random random = new Random(41);
    for (int run = 0; run < 500; run++) {
      int n = 1 + random.nextInt(9);
      boolean[][] arc = new boolean[n][n];
      DominatorTree tree = new DominatorTree(n);
      for (int u = 0; u < n; u++) {
        for (int v = 0; v < n; v++) {
          if (random.nextInt(4) == 0) {
            arc[u][v] = true;
            tree.addArc(u, v);
          }
        }
      }
      int root = random.nextInt(n);
      boolean allReached = reached(arc, root, -1).cardinality() == n;
      assertThat(tree.compute(root)).as("run " + run).isEqualTo(allReached);
      if (!allReached) {
        continue;
      }
      for (int a = 0; a < n; a++) {
        BitSet withoutA = a == root ? new BitSet() : reached(arc, root, a);
        for (int b = 0; b < n; b++) {
          boolean expected = a == b || !withoutA.get(b);
          assertThat(tree.dominates(a, b))
              .as("run " + run + " " + a + " dom " + b)
              .isEqualTo(expected);
        }
      }
    }
  }

  private static BitSet reached(boolean[][] arc, int root, int removed) {
    BitSet seen = new BitSet();
    if (root == removed) {
      return seen;
    }
    Deque<Integer> todo = new ArrayDeque<>();
    seen.set(root);
    todo.push(root);
    while (!todo.isEmpty()) {
      int u = todo.pop();
      for (int v = 0; v < arc.length; v++) {
        if (arc[u][v] && v != removed && !seen.get(v)) {
          seen.set(v);
          todo.push(v);
        }
      }
    }
    return seen;
  }

  @Test
  void testSeededRandomIsReproducible() {

    try {
      Store.setSeed(17);
      int[] first = IntStream.range(0, 20).map(i -> Store.getRandom().nextInt(1000)).toArray();
      Store.setSeed(17);
      int[] second = IntStream.range(0, 20).map(i -> Store.getRandom().nextInt(1000)).toArray();
      assertThat(second).containsExactly(first);

      IndomainRandom<IntVar> a = new IndomainRandom<>(5);
      IndomainRandom<IntVar> b = new IndomainRandom<>(5);
      Store store = new Store();
      IntVar v = new IntVar(store, "v", 0, 1000);
      for (int i = 0; i < 20; i++) {
        assertThat(b.indomain(v)).isEqualTo(a.indomain(v));
      }
    } finally {
      Store.resetSeed();
    }
  }

  @Test
  void testInvalidStretch() {
    IntVar[] list = null;
    assertThatThrownBy(() -> new Stretch(null, null, null, list))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testStretch() {

    Store store = new Store();

    int[] values = {1, 2};
    int[] min = {1, 2};
    int[] max = {2, 3};
    int xLength = 4;
    int xSize = 4;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);

    Stretch stretch = new Stretch(values, min, max, x);

    store.imposeDecomposition(stretch);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(5);
  }

  @Test
  void testInvalidElementVariable() {

    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 4);
    IntVar[] list = null;
    assertThatThrownBy(() -> new ElementVariable(x, list, x))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testInvalidAmong3() {

    Store store = new Store();
    IntVar[] list = getIntVars(store, "list", 3, 3);
    list[list.length - 1] = null;
    assertThatThrownBy(() -> new Among(list, new IntervalDomain(1, 2), null))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testInvalidAmong2() {

    Store store = new Store();

    IntVar[] list = getIntVars(store, "list", 3, 3);
    assertThatThrownBy(() -> new Among(list, new IntervalDomain(1, 2), null))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testInvalidAmong1() {

    Store store = new Store();

    IntVar min = new IntVar(store, "x", 0, 4);
    IntVar[] list = getIntVars(store, "list", 3, 3);
    assertThatThrownBy(() -> new Among(list, null, min))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testInvalidMin2() {

    Store store = new Store();

    IntVar min = new IntVar(store, "x", 0, 4);
    IntVar[] list = getIntVars(store, "list", 3, 3);
    list[list.length - 1] = null;
    assertThatThrownBy(() -> new Min(list, min)).isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testInvalidMin1() {

    Store store = new Store();

    IntVar min = new IntVar(store, "x", 0, 4);
    IntVar[] list = null;

    assertThatThrownBy(() -> new Min(list, min)).isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testInvalidAbs() {

    Store store = new Store();

    IntVar x = new IntVar(store, "x", 0, 4);
    IntVar y = null;

    assertThatThrownBy(() -> new AbsXeqY(x, y)).isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void absXeqYBoundConsistencyReachesFixpoint() {
    // When pruning x left only non-negative values, y kept the lower bound 0, and the constraint
    // was not run again. In all_interval this left |1| = {0..1} and gave non-solutions.
    Store store = new Store();
    IntVar x = new IntVar(store, "x");
    x.addDom(-3, -3);
    x.addDom(1, 2);
    x.addDom(4, 5);
    IntVar y = new IntVar(store, "y");
    y.addDom(0, 0);
    y.addDom(2, 2);
    y.addDom(6, 7);

    store.impose(new AbsXeqY(x, y));

    assertThat(store.consistency()).isTrue();
    assertThat(x.singleton(2)).as("x = %s", x.dom()).isTrue();
    assertThat(y.singleton(2)).as("y = %s", y.dom()).isTrue();
  }

  @Test
  void distanceIsNeverNegative() {
    // |x - y| = z: the value -2 of z has no support, but the propagator only imposed z >= 0 when
    // a flag that was never initialised to true was set.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -4, 2);
    IntVar y = new IntVar(store, "y", -4, 3);
    IntVar z = new IntVar(store, "z", -2, 7);
    store.impose(new Distance(x, y, z));

    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isEqualTo(0);
  }

  @Test
  void xmulYeqZPrunesFactorWhenOtherFactorSpansZero() {
    // x * y = -11 with y in -3..2: over the reals x = -11 / y is at least 11 / 3 for y < 0 and at
    // most -5.5 for y > 0, so only x = 4 is left in -3..4; y = -11 / 4 is no integer, so it fails.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -3, 4);
    IntVar y = new IntVar(store, "y", -3, 2);
    IntVar z = new IntVar(store, "z", -11, -11);
    store.impose(new XmulYeqZ(x, y, z));
    assertThat(store.consistency()).isFalse();

    // with z = -8, x in -3..4 and y in -3..2: y < 0 gives x >= 8 / 3, y > 0 gives x <= -4
    store = new Store();
    x = new IntVar(store, "x", -3, 4);
    y = new IntVar(store, "y", -3, 2);
    z = new IntVar(store, "z", -8, -8);
    store.impose(new XmulYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().toString()).isEqualTo("4");
    assertThat(y.dom().toString()).isEqualTo("-2");
  }

  @Test
  void xmulYeqZSaturatedKeepsEveryPairOfFactors() {
    // z = x * y saturated at the ends of the range stands for a product declared beyond it (2022
    // arithmetic-target): XmulYeqZ over the narrowed z removed every pair whose product does not
    // fit. Factors around sqrt(MAX_INT) = 23170, of both signs, and z within a random interval
    // around an end: the solutions are the pairs whose saturated product lies in it.
    Random random = new Random(11);
    for (int trial = 0; trial < 300; trial++) {
      Store store = new Store();
      int sx = random.nextBoolean() ? 1 : -1;
      int sy = random.nextBoolean() ? 1 : -1;
      IntVar x = randomSubsetVar(store, "x", 23160, 23185, random);
      IntVar y = randomSubsetVar(store, "y", 23160, 23185, random);
      IntVar fx = new IntVar(store, "fx", -23185, 23185);
      IntVar fy = new IntVar(store, "fy", -23185, 23185);
      store.impose(new XmulCeqZ(x, sx, fx));
      store.impose(new XmulCeqZ(y, sy, fy));
      boolean positive = sx == sy;
      int end = positive ? IntDomain.MAX_INT : IntDomain.MIN_INT;
      int width = 1 + random.nextInt(2_000_000);
      int low = positive ? end - random.nextInt(2_000_000) : end;
      int high = positive ? IntDomain.MAX_INT : end + width;
      if (random.nextBoolean()) {
        // an interval away from the end, where z is the product itself
        low =
            positive
                ? 535_000_000 + random.nextInt(1_000_000)
                : Math.max(-536_000_000 - width, IntDomain.MIN_INT + 1);
        high = positive ? Math.min(low + width, IntDomain.MAX_INT - 1) : -535_000_000;
      }
      IntVar z = new IntVar(store, "z", low, high);
      store.impose(new XmulYeqZSaturated(fx, fy, z));
      long expected = 0;
      for (int a : valuesOf(x)) {
        for (int b : valuesOf(y)) {
          int p = XmulYeqZSaturated.saturatedProduct(sx * a, sy * b);
          if (p >= low && p <= high) {
            expected++;
          }
        }
      }
      if (!store.consistency()) {
        assertThat(expected).as("trial " + trial).isZero();
        continue;
      }
      assertThat((long) countSolutions(store, new IntVar[] {x, y, z}, random))
          .as("trial " + trial)
          .isEqualTo(expected);
    }

    // the end of the range stands for every product beyond it, and only for those
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 68720);
    IntVar y = new IntVar(store, "y", 0, 68720);
    IntVar z = new IntVar(store, "z", IntDomain.MAX_INT, IntDomain.MAX_INT);
    store.impose(new XmulYeqZSaturated(x, y, z));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    x.domain.in(1, x, 68720, 68720);
    assertThat(store.consistency()).isTrue();
    y.domain.in(1, y, 7813, 7813); // 68720 * 7813 = 536,909,360
    assertThat(store.consistency()).isTrue();
    store.removeLevel(1);
    store.setLevel(1);
    x.domain.in(1, x, 68720, 68720);
    y.domain.in(1, y, 7812, 7812); // 536,840,640 fits
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void absXeqYPrunesOnlyUnsupportedValuesAndReachesFixpoint() {
    Random random = new Random(7);
    for (int run = 0; run < 2000; run++) {
      boolean domainConsistency = run % 2 == 0;
      Store store = new Store();
      IntVar x = randomSubsetVar(store, "x", -5, 5, random);
      IntVar y = randomSubsetVar(store, "y", -2, 6, random);
      int[] xValues = valuesOf(x);
      int[] yValues = valuesOf(y);
      AbsXeqY abs = new AbsXeqY(x, y, domainConsistency);
      store.impose(abs);

      boolean supported = false;
      for (int v : xValues) {
        supported |= y.domain.contains(Math.abs(v));
      }
      boolean consistent = store.consistency();
      String instance =
          "run " + run + " x " + Arrays.toString(xValues) + " y " + Arrays.toString(yValues);
      if (!supported) {
        // bounds propagation may miss a failure that the search finds later
        continue;
      }
      assertThat(consistent).as(instance).isTrue();
      for (int v : xValues) {
        if (Arrays.stream(yValues).anyMatch(w -> w == Math.abs(v))) {
          assertThat(x.domain.contains(v)).as(instance).isTrue();
          assertThat(y.domain.contains(Math.abs(v))).as(instance).isTrue();
        }
      }
      String afterPropagation = x.dom() + " " + y.dom();
      store.setLevel(store.level + 1);
      abs.consistency(store);
      assertThat(x.dom() + " " + y.dom()).as(instance).isEqualTo(afterPropagation);
    }
  }

  @Test
  void longLinearIntKeepsIncrementalBoundsOverBacktracking() {
    // an imposed LinearInt of 200 terms or more keeps its bounds incrementally; at every node of
    // random dives with backtracking it must prune exactly as a fresh, rescanning copy does
    Random random = new Random(20261115L);
    String[] relations = {"==", "<=", ">=", "<", ">"};
    for (int run = 0; run < 12; run++) {
      Store store = new Store();
      int n = 200 + random.nextInt(40);
      IntVar[] x = new IntVar[n + 1];
      int[] w = new int[n + 1];
      long value = 0;
      for (int i = 0; i < n; i++) {
        if (random.nextInt(3) == 0) {
          x[i] = new BooleanVar(store, "b" + i);
        } else {
          int lo = random.nextInt(11) - 5;
          x[i] = new IntVar(store, "x" + i, lo, lo + random.nextInt(9));
          if (random.nextBoolean()) {
            x[i].domain.inComplement(0, x[i], lo + 1);
          }
        }
        w[i] = (random.nextInt(4) + 1) * (random.nextBoolean() ? 1 : -1);
        value += (long) w[i] * x[i].min();
      }
      x[n] = new IntVar(store, "s", -2000, 2000);
      w[n] = -1;
      String rel = relations[run % relations.length];
      int b = (int) Math.max(-1500, Math.min(1500, value)) / 4;
      store.impose(new LinearInt(x, w, rel, -b));
      if (!store.consistency()) {
        continue;
      }
      for (int step = 0; step < 300; step++) {
        IntVar v = x[random.nextInt(n + 1)];
        if (v.singleton()) {
          continue;
        }
        store.setLevel(store.level + 1);
        int pivot = v.min() + random.nextInt(v.max() - v.min() + 1);
        try {
          switch (random.nextInt(4)) {
            case 0 -> v.domain.in(store.level, v, pivot, pivot);
            case 1 -> v.domain.inMax(store.level, v, pivot);
            case 2 -> v.domain.inMin(store.level, v, pivot);
            default -> v.domain.inComplement(store.level, v, pivot);
          }
        } catch (FailException e) {
          // an empty domain; the level is removed below
        }
        boolean empty = Arrays.stream(x).anyMatch(Var::isEmpty);
        // a rescanning copy over the domains of this node before propagation
        Store fresh = new Store();
        IntVar[] copy = new IntVar[n + 1];
        for (int i = 0; i <= n && !empty; i++) {
          copy[i] = new IntVar(fresh, x[i].id(), x[i].dom().cloneLight());
        }
        boolean consistent = !empty && store.consistency();
        if (!empty) {
          String instance = "run " + run + " step " + step + " " + rel;
          IntVar one = new IntVar(fresh, "one", 1, 1);
          fresh.impose(new Reified(new LinearInt(copy, w, rel, -b), one));
          assertThat(fresh.consistency()).as(instance).isEqualTo(consistent);
          if (consistent) {
            assertThat(Arrays.toString(Arrays.stream(copy).map(IntVar::dom).toArray()))
                .as(instance)
                .isEqualTo(Arrays.toString(Arrays.stream(x).map(IntVar::dom).toArray()));
          }
        }
        if (!consistent || random.nextInt(8) == 0) {
          int back = 1 + random.nextInt(Math.max(1, store.level));
          for (int k = 0; k < back && store.level > 0; k++) {
            store.removeLevel(store.level);
            store.setLevel(store.level - 1);
          }
        }
      }
    }
  }

  @Test
  void linearIntDomWakesUpOnHoleRemoval() {
    // LinearIntDom is domain consistent but inherited the BOUND pruning event of LinearInt, so
    // removing an inner value of a variable did not re-run it.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 1);
    IntVar y = new IntVar(store, "y", 2, 4);
    IntVar z = new IntVar(store, "z", 5, 13);
    // x + 4 * y - z = 4, so z = 4 * y - 3
    store.impose(new LinearIntDom(new IntVar[] {x, y, z}, new int[] {1, 4, -1}, "==", 4));
    assertThat(store.consistency()).isTrue();
    assertThat(z.dom().toString()).isEqualTo("{5, 9, 13}");

    store.setLevel(store.level + 1);
    y.domain.inComplement(store.level, y, 3);
    assertThat(store.consistency()).isTrue();

    assertThat(z.dom().toString()).isEqualTo("{5, 13}");
  }

  @Test
  void xmodYeqZWakesUpOnHoleRemoval() {
    // With y ground XmodYeqZ filters x with the holes of z, but it inherited the BOUND pruning
    // event of AbstractXopYeqZ, so removing an inner value of z did not re-run it.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 5);
    IntVar y = new IntVar(store, "y", 5, 5);
    IntVar z = new IntVar(store, "z", 0, 4);
    store.impose(new XmodYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().toString()).isEqualTo("{1..5}");

    store.setLevel(store.level + 1);
    z.domain.inComplement(store.level, z, 1);
    assertThat(store.consistency()).isTrue();

    // 1 mod 5 = 1 is no longer in z
    assertThat(x.dom().toString()).isEqualTo("{2..5}");
  }

  @Test
  void xexpYeqZWakesUpOnHoleRemoval() {
    // XexpYeqZ keeps only supported values but inherited the BOUND pruning event of
    // AbstractXopYeqZ, so removing an inner value of z did not re-run it.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 2, 4);
    IntVar y = new IntVar(store, "y", 2, 2);
    IntVar z = new IntVar(store, "z", 4, 16);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(z.dom().toString()).isEqualTo("{4, 9, 16}");

    store.setLevel(store.level + 1);
    z.domain.inComplement(store.level, z, 9);
    assertThat(store.consistency()).isTrue();

    assertThat(x.dom().toString()).isEqualTo("{2, 4}");
  }

  @Test
  void xexpYeqZKeepsNegativePowers() {
    // computeZi returned -1 to mean "no value", so every negative power such as (-2)^3 or
    // (-1)^-1 was dropped. A negative exponent truncates towards zero, as in Gecode.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -3, 3);
    IntVar y = new IntVar(store, "y", -3, 3);
    IntVar z = new IntVar(store, "z", -30, 30);
    store.impose(new XexpYeqZ(x, y, z));

    int expected = 0;
    for (int xi = -3; xi <= 3; xi++) {
      for (int yi = -3; yi <= 3; yi++) {
        if (xi != 0 || yi >= 0) {
          long zi = (long) Math.pow(xi, yi);
          if (zi >= -30 && zi <= 30) {
            expected++;
          }
        }
      }
    }
    assertThat(expected).isEqualTo(46);
    assertThat(noOfAllSolutions(store, new IntVar[] {x, y, z})).isEqualTo(expected);
  }

  @Test
  void circuitAndSubcircuitSolutionCountsMatchBruteForce() {
    Random random = new Random(5);
    for (int trial = 0; trial < 300; trial++) {
      int n = 2 + random.nextInt(5);
      int[][] domains = new int[n][];
      for (int i = 0; i < n; i++) {
        domains[i] =
            random.ints(1, n + 1).limit(1 + random.nextInt(n)).distinct().sorted().toArray();
      }
      for (boolean sub : new boolean[] {false, true}) {
        Store store = new Store();
        IntVar[] x = new IntVar[n];
        for (int i = 0; i < n; i++) {
          x[i] = new IntVar(store, "x" + i);
          for (int v : domains[i]) {
            x[i].addDom(v, v);
          }
        }
        store.impose(sub ? new Subcircuit(x) : new Circuit(x));
        int expected = circuitSolutions(domains, new int[n], 0, sub);
        int actual = store.consistency() ? noOfAllSolutions(store, x) : 0;
        assertThat(actual)
            .as("trial %d, subcircuit %b, domains %s", trial, sub, Arrays.deepToString(domains))
            .isEqualTo(expected);
      }
    }
  }

  @Test
  void circuitWithOffsetMatchesBruteForceAndShiftedCircuit() {
    // Circuit numbered from an offset must have the solutions of the 1-based circuit on values
    // shifted by 1 - offset, and prune the same at the root.
    Random random = new Random(11);
    for (int trial = 0; trial < 500; trial++) {
      int n = 2 + random.nextInt(5);
      int offset = random.nextInt(7) - 3;
      int[][] domains = new int[n][]; // 1-based, with values outside 1..n
      for (int i = 0; i < n; i++) {
        domains[i] =
            random.ints(0, n + 2).limit(1 + random.nextInt(n)).distinct().sorted().toArray();
      }
      int[][] inRange = new int[n][];
      for (int i = 0; i < n; i++) {
        inRange[i] = Arrays.stream(domains[i]).filter(v -> v >= 1 && v <= n).toArray();
      }
      int expected = circuitSolutions(inRange, new int[n], 0, false);
      String[] pruned = new String[2];
      for (int shifted = 0; shifted < 2; shifted++) {
        int base = shifted == 0 ? offset : 1;
        Store store = new Store();
        IntVar[] x = new IntVar[n];
        for (int i = 0; i < n; i++) {
          x[i] = new IntVar(store, "x" + i);
          for (int v : domains[i]) {
            x[i].addDom(v - 1 + base, v - 1 + base);
          }
        }
        store.impose(shifted == 0 ? new Circuit(x, offset) : new Circuit(x));
        boolean consistent = store.consistency();
        // root domains in the 1-based numbering
        StringBuilder after = new StringBuilder();
        for (IntVar v : x) {
          after.append(consistent ? shift(v.dom(), 1 - base) : "fail").append(' ');
        }
        pruned[shifted] = after.toString();
        int actual = consistent ? noOfAllSolutions(store, x) : 0;
        assertThat(actual)
            .as("trial %d, offset %d, domains %s", trial, base, Arrays.deepToString(domains))
            .isEqualTo(expected);
      }
      assertThat(pruned[0])
          .as("trial %d, offset %d, domains %s", trial, offset, Arrays.deepToString(domains))
          .isEqualTo(pruned[1]);
    }
    Store store = new Store();
    IntVar[] x = {new IntVar(store, 0, 1), new IntVar(store, 0, 1)};
    assertThatThrownBy(() -> new Circuit(x, IntDomain.MAX_INT))
        .isInstanceOf(IllegalArgumentException.class);
  }

  private static String shift(IntDomain dom, int by) {
    IntervalDomain result = new IntervalDomain();
    for (ValueEnumeration e = dom.valueEnumeration(); e.hasMoreElements(); ) {
      int v = e.nextElement() + by;
      result.unionAdapt(v, v);
    }
    return result.toString();
  }

  private static int circuitSolutions(int[][] domains, int[] values, int i, boolean sub) {
    int n = values.length;
    if (i == n) {
      boolean[] seen = new boolean[n];
      int inCycle = 0;
      int start = -1;
      for (int j = 0; j < n; j++) {
        if (seen[values[j] - 1]) {
          return 0;
        }
        seen[values[j] - 1] = true;
        if (values[j] != j + 1) {
          inCycle++;
          start = j;
        }
      }
      if (!sub && inCycle < n) {
        return 0;
      }
      if (start < 0) {
        return 1;
      }
      int length = 0;
      int j = start;
      do {
        j = values[j] - 1;
        length++;
      } while (j != start);
      return length == inCycle ? 1 : 0;
    }
    int count = 0;
    for (int v : domains[i]) {
      values[i] = v;
      count += circuitSolutions(domains, values, i + 1, sub);
    }
    return count;
  }

  @Test
  void circuitWakesUpOnHoleRemoval() {
    // Circuit inherited the BOUND pruning event of Alldiff, so removing an inner value did not
    // re-run it. Here no variable can take 3 any more, so node 3 has no predecessor.
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    x[0] = new IntVar(store, "x0", 2, 4);
    x[1] = new IntVar(store, "x1");
    x[1].addDom(1, 1);
    x[1].addDom(4, 4);
    x[2] = new IntVar(store, "x2");
    x[2].addDom(1, 2);
    x[2].addDom(4, 4);
    x[3] = new IntVar(store, "x3", 1, 2);
    store.impose(new Circuit(x));
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    x[0].domain.inComplement(store.level, x[0], 3);

    assertThat(store.consistency()).isFalse();
  }

  @Test
  void assignmentRejectsArraysOfDifferentLength() {
    // a shorter ds threw ArrayIndexOutOfBoundsException, a longer one NullPointerException later
    Store store = new Store();
    IntVar[] x = {new IntVar(store, 0, 2), new IntVar(store, 0, 2)};
    IntVar[] d = {new IntVar(store, 0, 1), new IntVar(store, 0, 1), new IntVar(store, 0, 1)};
    assertThatThrownBy(() -> new Assignment(x, d)).isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new Assignment(d, x)).isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void assignmentPropagatesVariablesSharedByBothArraysInBothRoles() {
    // A variable occurring in both xs and ds was only propagated as an x when its domain changed,
    // so it pruned less than the same model with a separate copy joined by XeqY.
    Random random = new Random(3);
    for (int trial = 0; trial < 400; trial++) {
      int n = 2 + random.nextInt(4);
      int[][] domains = new int[2 * n][];
      for (int i = 0; i < 2 * n; i++) {
        domains[i] =
            random.ints(0, n).limit(1 + random.nextInt(n + 1)).distinct().sorted().toArray();
      }
      int[] shared = new int[n]; // ds[j] is xs[shared[j]] when shared[j] >= 0
      for (int j = 0; j < n; j++) {
        shared[j] = random.nextInt(3) == 0 ? random.nextInt(n) : -1;
      }
      String[] result = new String[2];
      for (int copy = 0; copy < 2; copy++) {
        Store store = new Store();
        IntVar[] v = new IntVar[2 * n];
        for (int i = 0; i < 2 * n; i++) {
          v[i] = new IntVar(store, "v" + i);
          for (int value : domains[i]) {
            v[i].addDom(value, value);
          }
        }
        IntVar[] xs = Arrays.copyOfRange(v, 0, n);
        IntVar[] ds = Arrays.copyOfRange(v, n, 2 * n);
        for (int j = 0; j < n; j++) {
          if (shared[j] >= 0) {
            if (copy == 0) {
              ds[j] = xs[shared[j]];
            } else {
              ds[j] = new IntVar(store, "copy" + j, 0, n - 1);
              store.impose(new XeqY(ds[j], xs[shared[j]]));
            }
          }
        }
        store.impose(new Assignment(xs, ds));
        boolean consistent = store.consistency();
        // compare the variables that both models have: xs and the ds that are not shared
        StringBuilder domainsAfter = new StringBuilder();
        for (int i = 0; i < 2 * n; i++) {
          if (i < n || shared[i - n] < 0) {
            domainsAfter.append(v[i].dom()).append(' ');
          }
        }
        result[copy] = consistent ? domainsAfter.toString() : "fail";
      }
      if (!result[1].equals("fail")) {
        assertThat(result[0])
            .as(
                "trial %d, shared %s, domains %s",
                trial, Arrays.toString(shared), Arrays.deepToString(domains))
            .isEqualTo(result[1]);
      }
    }
  }

  @Test
  void circuitFailsWhenGraphIsNotStronglyConnected() {
    // No successor domain contains 1 (first graph), or nodes 3..6 never lead back to 1 or 2
    // (second graph), so no Hamiltonian circuit exists. The SCC check only failed when the DFS
    // from node 1 had not yet visited all nodes at the moment it closed a component; here the
    // component without node 1 is closed after all nodes have been visited.
    int[][][] graphs = {
      {{2, 3}, {3, 4, 5}, {2, 4, 5}, {2, 3, 5}, {2, 3, 4}},
      {{2}, {1, 3}, {4, 5, 6}, {3, 5, 6}, {3, 4, 6}, {3, 4, 5}}
    };
    for (int[][] graph : graphs) {
      assertThat(circuitSolutions(graph, new int[graph.length], 0, false)).isZero();
      Store store = new Store();
      IntVar[] x = new IntVar[graph.length];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + (i + 1));
        for (int v : graph[i]) {
          x[i].addDom(v, v);
        }
      }
      store.impose(new Circuit(x));
      assertThat(store.consistency()).as(Arrays.deepToString(graph)).isFalse();
    }
  }

  @Test
  void circuitOnLargeGraphDoesNotOverflowTheStack() throws InterruptedException {
    // The SCC check was a recursive DFS, one Java frame per node, and threw StackOverflowError
    // for circuits of a few ten thousand nodes with the default thread stack. Every node i may go
    // to i - 1 or i + 1 (cyclic). Run on a thread with a 512 KB stack, since tests use -Xss100m.
    int n = 100_000;
    boolean[] result = new boolean[1];
    Throwable[] error = new Throwable[1];
    Thread thread =
        new Thread(
            null,
            () -> {
              try {
                Store store = new Store();
                IntVar[] x = new IntVar[n];
                for (int i = 0; i < n; i++) {
                  x[i] = new IntVar(store, "x" + i);
                  x[i].addDom((i + 1) % n + 1, (i + 1) % n + 1);
                  x[i].addDom((i + n - 1) % n + 1, (i + n - 1) % n + 1);
                }
                store.impose(new Circuit(x));
                result[0] = store.consistency();
              } catch (Throwable t) {
                error[0] = t;
              }
            },
            "small-stack",
            512 * 1024);
    thread.start();
    thread.join();
    assertThat(error[0]).isNull();
    assertThat(result[0]).isTrue();
  }

  @Test
  void minSimpleReachesFixpoint() {
    // Intersecting x2 with min.dom() lowered x2.max, but min.max was not recomputed in the same
    // call and the constraint is not re-run for its own changes, leaving min = 0 unsupported.
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", 1, 1);
    IntVar x2 = new IntVar(store, "x2");
    x2.addDom(-4, -2);
    x2.addDom(1, 1);
    x2.addDom(5, 6);
    IntVar min = new IntVar(store, "min");
    min.addDom(-4, -2);
    min.addDom(0, 0);
    min.addDom(5, 5);

    store.impose(new MinSimple(x1, x2, min));

    assertThat(store.consistency()).isTrue();
    assertThat(min.dom().toString()).isEqualTo("{-4..-2}");
    assertThat(x2.dom().toString()).isEqualTo("{-4..-2}");
  }

  @Test
  void minAndMaxSimpleKeepSupportsAndReachFixpoint() {
    Random random = new Random(11);
    for (int run = 0; run < 2000; run++) {
      boolean minimum = run % 2 == 0;
      Store store = new Store();
      IntVar x1 = randomSubsetVar(store, "x1", -4, 6, random);
      IntVar x2 = randomSubsetVar(store, "x2", -4, 6, random);
      IntVar r = randomSubsetVar(store, "r", -4, 6, random);
      int[] x1Values = valuesOf(x1);
      int[] x2Values = valuesOf(x2);
      int[] rValues = valuesOf(r);
      Constraint c = minimum ? new MinSimple(x1, x2, r) : new MaxSimple(x1, x2, r);
      store.impose(c);

      Set<Integer> x1Support = new HashSet<>();
      Set<Integer> x2Support = new HashSet<>();
      Set<Integer> rSupport = new HashSet<>();
      for (int a : x1Values) {
        for (int b : x2Values) {
          int v = minimum ? Math.min(a, b) : Math.max(a, b);
          if (Arrays.stream(rValues).anyMatch(w -> w == v)) {
            x1Support.add(a);
            x2Support.add(b);
            rSupport.add(v);
          }
        }
      }
      String instance =
          (minimum ? "min" : "max")
              + " run "
              + run
              + " x1 "
              + Arrays.toString(x1Values)
              + " x2 "
              + Arrays.toString(x2Values)
              + " r "
              + Arrays.toString(rValues);
      boolean consistent = store.consistency();
      if (rSupport.isEmpty()) {
        continue;
      }
      assertThat(consistent).as(instance).isTrue();
      x1Support.forEach(v -> assertThat(x1.domain.contains(v)).as(instance).isTrue());
      x2Support.forEach(v -> assertThat(x2.domain.contains(v)).as(instance).isTrue());
      rSupport.forEach(v -> assertThat(r.domain.contains(v)).as(instance).isTrue());

      String afterPropagation = x1.dom() + " " + x2.dom() + " " + r.dom();
      store.setLevel(store.level + 1);
      c.consistency(store);
      assertThat(x1.dom() + " " + x2.dom() + " " + r.dom())
          .as(instance)
          .isEqualTo(afterPropagation);
    }
  }

  @Test
  void testRegularPrunesAllUnsupportedValues() {

    // Words of length 2 accepted by the automaton; with x1 = 1 only x0 = 3 has a support. The
    // pruning loop of Regular removes values from a domain while enumerating it, and the
    // enumeration stopped after the first removed value, so x0 = 4 stayed.
    FsmState[] s = new FsmState[4];
    Fsm fsm = new Fsm();
    for (int i = 0; i < s.length; i++) {
      s[i] = new FsmState();
      fsm.allStates.add(s[i]);
    }
    fsm.initState = s[0];
    fsm.finalStates.add(s[2]);
    IntervalDomain oneOrFour = new IntervalDomain(1, 1);
    oneOrFour.unionAdapt(4, 4);
    s[0].addTransition(new FsmTransition(oneOrFour, s[0]));
    s[0].addTransition(new FsmTransition(new IntervalDomain(3, 3), s[2]));
    s[0].addTransition(new FsmTransition(new IntervalDomain(2, 2), s[3]));
    s[2].addTransition(new FsmTransition(new IntervalDomain(1, 1), s[2]));
    s[3].addTransition(new FsmTransition(new IntervalDomain(3, 3), s[2]));

    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 4);
    IntVar x1 = new IntVar(store, "x1", 1, 4);
    store.impose(new Regular(fsm, new IntVar[] {x0, x1}));
    assertThat(store.consistency()).isTrue();

    store.setLevel(1);
    x0.domain.inComplement(1, x0, 2);
    x1.domain.inComplement(1, x1, 3);

    assertThat(store.consistency()).isTrue();
    assertThat(x1.value()).isEqualTo(1);
    assertThat(x0.singleton()).isTrue();
    assertThat(x0.value()).isEqualTo(3);
  }

  // On graphs large enough for Regular to remove nodes a level at a time and to compact its
  // adjacency arrays, its domains must equal those of its decomposition into a chain of ternary
  // tables, which is domain consistent too because the chain is Berge-acyclic. Both stores take the
  // same random dives and backtrack out of them again and again.
  @Test
  void testRegularMatchesDecompositionOnLargeGraphs() {

    Random random = new Random(11);
    for (int trial = 0; trial < 6; trial++) {
      int n = 40 + random.nextInt(30);
      int states = 120 + random.nextInt(60);
      Fsm fsm = new Fsm();
      FsmState[] s = new FsmState[states];
      for (int q = 0; q < states; q++) {
        s[q] = new FsmState();
        fsm.allStates.add(s[q]);
      }
      fsm.initState = s[0];
      for (int q = 0; q < states; q++) {
        if (random.nextInt(4) > 0) {
          fsm.finalStates.add(s[q]);
        }
        for (int c = 0; c < 4; c++) {
          Set<Integer> successors = new HashSet<>();
          for (int k = random.nextInt(3); k >= 0; k--) {
            successors.add(random.nextInt(states));
          }
          for (int next : successors) {
            s[q].addTransition(new FsmTransition(new IntervalDomain(c, c), s[next]));
          }
        }
      }

      Store regularStore = new Store();
      Store tableStore = new Store();
      IntVar[] x = new IntVar[n];
      IntVar[] y = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(regularStore, "x" + i, 0, 3);
        y[i] = new IntVar(tableStore, "x" + i, 0, 3);
      }
      regularStore.impose(new Regular(fsm, x));
      new Regular(fsm, y).imposeDecomposition(tableStore);
      String instance = "trial " + trial;
      assertThat(regularStore.consistency()).as(instance).isEqualTo(tableStore.consistency());
      assertThat(Arrays.toString(x)).as(instance).isEqualTo(Arrays.toString(y));

      // Level 1 fixes most of the variables, so most edges are removed below it. Every
      // value left is in an accepted word, so any choice is consistent.
      regularStore.setLevel(1);
      tableStore.setLevel(1);
      for (int i = 0; i < 3 * n / 4; i++) {
        int[] values = valuesOf(x[i]);
        int value = values[random.nextInt(values.length)];
        x[i].domain.in(1, x[i], value, value);
        y[i].domain.in(1, y[i], value, value);
        assertThat(regularStore.consistency()).as(instance).isTrue();
        assertThat(tableStore.consistency()).as(instance).isTrue();
      }
      assertThat(Arrays.toString(x)).as(instance).isEqualTo(Arrays.toString(y));

      for (int dive = 0; dive < 200; dive++) {
        int base = regularStore.level;
        String atBase = Arrays.toString(x);
        boolean consistent = true;
        while (consistent) {
          List<Integer> free =
              IntStream.range(0, n).filter(i -> !x[i].singleton()).boxed().toList();
          if (free.isEmpty()) {
            break;
          }
          int i = free.get(random.nextInt(free.size()));
          int[] values = valuesOf(x[i]);
          int value = values[random.nextInt(values.length)];
          regularStore.setLevel(regularStore.level + 1);
          tableStore.setLevel(tableStore.level + 1);
          if (random.nextInt(5) == 0) {
            x[i].domain.in(regularStore.level, x[i], value, value);
            y[i].domain.in(tableStore.level, y[i], value, value);
          } else {
            x[i].domain.inComplement(regularStore.level, x[i], value);
            y[i].domain.inComplement(tableStore.level, y[i], value);
          }
          consistent = regularStore.consistency();
          assertThat(consistent).as(instance).isEqualTo(tableStore.consistency());
          if (consistent) {
            assertThat(Arrays.toString(x)).as(instance).isEqualTo(Arrays.toString(y));
          }
        }
        // Backtrack to a random level below level 2, so that many dives share the subtree of
        // level 2, and sometimes to level 1, which removes that subtree.
        int deepest = regularStore.level;
        int target =
            deepest < 2 || random.nextInt(40) == 0
                ? Math.min(1, deepest)
                : 2 + random.nextInt(deepest - 1);
        while (regularStore.level > target) {
          regularStore.removeLevel(regularStore.level);
          regularStore.setLevel(regularStore.level - 1);
          tableStore.removeLevel(tableStore.level);
          tableStore.setLevel(tableStore.level - 1);
        }
        assertThat(Arrays.toString(x)).as(instance).isEqualTo(Arrays.toString(y));
        if (target == base) {
          assertThat(Arrays.toString(x)).as(instance).isEqualTo(atBase);
        }
      }
    }
  }

  // Regular and Among undo only the store levels at which they changed, so the store does not call
  // them at every backtrack. Here a dive level prunes a variable of a Regular on a large graph
  // (which compacts its adjacency arrays), of an Among, of both or of neither, so many levels leave
  // a constraint untouched; the domains must stay equal to those of the decompositions after every
  // step and every backtrack.
  @Test
  void testRegularAndAmongUndoOnlyTheLevelsWhereTheyChanged() {

    Random random = new Random(5);
    for (int trial = 0; trial < 4; trial++) {
      int n = 40 + random.nextInt(30);
      Store store = new Store();
      Store reference = new Store();
      IntVar[] x = new IntVar[n];
      IntVar[] y = new IntVar[n];
      IntVar[] z = new IntVar[6];
      IntVar[] zReference = new IntVar[z.length];
      Fsm fsm = randomFsm(random, 120 + random.nextInt(60));
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 3);
        y[i] = new IntVar(reference, "x" + i, 0, 3);
      }
      for (int i = 0; i < z.length; i++) {
        z[i] = new IntVar(store, "z" + i, 0, 3);
        zReference[i] = new IntVar(reference, "z" + i, 0, 3);
      }
      List<Constraint> imposed = new ArrayList<>();
      Regular regular = new Regular(fsm, x);
      store.impose(regular);
      imposed.add(regular);
      new Regular(fsm, y).imposeDecomposition(reference);
      // The Among counts the values 0 and 1 among two variables of the Regular and the z variables.
      IntVar[] counted = {x[0], x[1], z[0], z[1], z[2], z[3]};
      IntVar[] countedReference = {
        y[0], y[1], zReference[0], zReference[1], zReference[2], zReference[3]
      };
      IntVar count = new IntVar(store, "count", 1, 3);
      IntVar countReference = new IntVar(reference, "count", 1, 3);
      Among among = new Among(counted, new IntervalDomain(0, 1), count);
      store.impose(among);
      imposed.add(among);
      IntVar[] in = new IntVar[counted.length];
      for (int i = 0; i < counted.length; i++) {
        in[i] = new IntVar(reference, "in" + i, 0, 1);
        reference.impose(new Reified(new XlteqC(countedReference[i], 1), in[i]));
      }
      reference.impose(new SumBool(in, "==", countReference));
      for (Constraint c : imposed) {
        assertThat(store.removeLevelListeners).doesNotContain((Stateful) c);
      }

      List<IntVar> all = new ArrayList<>(Arrays.asList(x));
      List<IntVar> allReference = new ArrayList<>(Arrays.asList(y));
      all.addAll(Arrays.asList(z));
      allReference.addAll(Arrays.asList(zReference));
      all.add(count);
      allReference.add(countReference);
      String instance = "trial " + trial;
      boolean consistent = store.consistency();
      assertThat(consistent).as(instance).isEqualTo(reference.consistency());
      assertThat(all.toString()).as(instance).isEqualTo(allReference.toString());
      // Level 1 fixes most variables of the Regular, so most of its edges are removed below it and
      // it compacts its arrays after dives that visit many removed edges.
      store.setLevel(1);
      reference.setLevel(1);
      for (int i = 2; consistent && i < 3 * n / 4; i++) {
        int[] values = valuesOf(x[i]);
        int value = values[random.nextInt(values.length)];
        x[i].domain.in(1, x[i], value, value);
        y[i].domain.in(1, y[i], value, value);
        consistent = store.consistency();
        assertThat(consistent).as(instance).isEqualTo(reference.consistency());
      }
      for (int dive = 0; consistent && dive < 300; dive++) {
        boolean ok = true;
        while (ok) {
          List<Integer> free =
              IntStream.range(0, all.size()).filter(i -> !all.get(i).singleton()).boxed().toList();
          if (free.isEmpty()) {
            break;
          }
          int i = free.get(random.nextInt(free.size()));
          int[] values = valuesOf(all.get(i));
          int value = values[random.nextInt(values.length)];
          store.setLevel(store.level + 1);
          reference.setLevel(reference.level + 1);
          IntVar v = all.get(i);
          IntVar w = allReference.get(i);
          if (random.nextInt(5) == 0) {
            v.domain.in(store.level, v, value, value);
            w.domain.in(reference.level, w, value, value);
          } else {
            v.domain.inComplement(store.level, v, value);
            w.domain.inComplement(reference.level, w, value);
          }
          ok = store.consistency();
          assertThat(ok).as(instance).isEqualTo(reference.consistency());
          if (ok) {
            assertThat(all.toString()).as(instance).isEqualTo(allReference.toString());
          }
        }
        // Back to a random level from 2 on, so that many dives share the levels above it, and
        // sometimes to level 1.
        int deepest = store.level;
        int target =
            deepest < 2 || random.nextInt(40) == 0
                ? Math.min(1, deepest)
                : 2 + random.nextInt(deepest - 1);
        while (store.level > target) {
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
          reference.removeLevel(reference.level);
          reference.setLevel(reference.level - 1);
        }
        assertThat(all.toString()).as(instance).isEqualTo(allReference.toString());
      }
    }
  }

  private static Fsm randomFsm(Random random, int states) {
    Fsm fsm = new Fsm();
    FsmState[] s = new FsmState[states];
    for (int q = 0; q < states; q++) {
      s[q] = new FsmState();
      fsm.allStates.add(s[q]);
    }
    fsm.initState = s[0];
    for (int q = 0; q < states; q++) {
      if (random.nextInt(4) > 0) {
        fsm.finalStates.add(s[q]);
      }
      for (int c = 0; c < 4; c++) {
        Set<Integer> successors = new HashSet<>();
        for (int k = random.nextInt(3); k >= 0; k--) {
          successors.add(random.nextInt(states));
        }
        for (int next : successors) {
          s[q].addTransition(new FsmTransition(new IntervalDomain(c, c), s[next]));
        }
      }
    }
    return fsm;
  }

  // Regular on random (possibly non-deterministic) automata must keep every domain equal to the
  // values that appear in some accepted word, after each pruning step of a dive and after
  // backtracking out of it, and must fail exactly when no accepted word remains.
  @Test
  void testRegularIsDomainConsistentAcrossBacktracking() {

    Random random = new Random(7);
    for (int trial = 0; trial < 400; trial++) {
      int n = 1 + random.nextInt(6);
      int states = 1 + random.nextInt(5);
      // transitions[q][c] is the set of successors of state q on value c (bit mask).
      int[][] transitions = new int[states][4];
      FsmState[] s = new FsmState[states];
      Fsm fsm = new Fsm();
      for (int q = 0; q < states; q++) {
        s[q] = new FsmState();
        fsm.allStates.add(s[q]);
      }
      fsm.initState = s[0];
      boolean[] accepting = new boolean[states];
      for (int q = 0; q < states; q++) {
        accepting[q] = random.nextInt(3) > 0;
        if (accepting[q]) {
          fsm.finalStates.add(s[q]);
        }
        for (int t = random.nextInt(2 * states + 3); t > 0; t--) {
          int c = random.nextInt(4);
          int next = random.nextInt(states);
          if ((transitions[q][c] & (1 << next)) == 0) {
            transitions[q][c] |= 1 << next;
            s[q].addTransition(new FsmTransition(new IntervalDomain(c, c), s[next]));
          }
        }
      }
      Predicate<int[]> accepts =
          word -> {
            int current = 1;
            for (int c : word) {
              int next = 0;
              for (int q = 0; q < states; q++) {
                if ((current & (1 << q)) != 0) {
                  next |= transitions[q][c];
                }
              }
              current = next;
            }
            for (int q = 0; q < states; q++) {
              if ((current & (1 << q)) != 0 && accepting[q]) {
                return true;
              }
            }
            return false;
          };

      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 3);
        if (random.nextInt(4) == 0) {
          x[i].domain.inComplement(0, x[i], random.nextInt(4));
        }
      }
      String instance = "trial " + trial + " " + Arrays.deepToString(transitions);
      store.impose(new Regular(fsm, x));

      List<String> domainsAtLevel = new ArrayList<>();
      boolean consistent = store.consistency();
      assertRegularDomainConsistent(x, accepts, consistent, instance);
      while (consistent) {
        domainsAtLevel.add(Arrays.toString(x));
        List<IntVar> free = Arrays.stream(x).filter(v -> !v.singleton()).toList();
        if (free.isEmpty()) {
          break;
        }
        IntVar v = free.get(random.nextInt(free.size()));
        int[] values = valuesOf(v);
        store.setLevel(store.level + 1);
        v.domain.inComplement(store.level, v, values[random.nextInt(values.length)]);
        consistent = store.consistency();
        assertRegularDomainConsistent(x, accepts, consistent, instance);
      }
      // Backtrack level by level; domains must come back and propagation must still be correct.
      while (store.level > 0) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
        if (store.level < domainsAtLevel.size()) {
          assertThat(Arrays.toString(x)).as(instance).isEqualTo(domainsAtLevel.get(store.level));
        }
        List<IntVar> free = Arrays.stream(x).filter(v -> !v.singleton()).toList();
        if (!free.isEmpty() && random.nextBoolean()) {
          IntVar v = free.get(random.nextInt(free.size()));
          store.setLevel(store.level + 1);
          v.domain.in(store.level, v, v.min(), v.min());
          assertRegularDomainConsistent(x, accepts, store.consistency(), instance);
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
          if (store.level < domainsAtLevel.size()) {
            assertThat(Arrays.toString(x)).as(instance).isEqualTo(domainsAtLevel.get(store.level));
          }
        }
      }
    }
  }

  private static void assertRegularDomainConsistent(
      IntVar[] x, Predicate<int[]> accepts, boolean consistent, String instance) {
    if (!consistent) {
      assertThat(bruteForce(x, accepts)).as(instance + " failed with solutions").isEmpty();
      return;
    }
    List<int[]> solutions = bruteForce(x, accepts);
    assertThat(solutions).as(instance + " no solution " + Arrays.toString(x)).isNotEmpty();
    for (int i = 0; i < x.length; i++) {
      int position = i;
      int[] supported = solutions.stream().mapToInt(w -> w[position]).distinct().sorted().toArray();
      assertThat(valuesOf(x[i])).as(instance + " " + Arrays.toString(x)).containsExactly(supported);
    }
  }

  // Alldistinct must keep exactly the values that appear in some solution (domain consistency)
  // after every propagation of a dive, also when several domains change between two calls, after
  // backtracking (the matching is reused), and for dense, interval and sparse value sets.
  @Test
  void testAlldistinctIsDomainConsistentAcrossBacktracking() {

    Random random = new Random(23);
    Predicate<int[]> distinct = a -> Arrays.stream(a).distinct().count() == a.length;
    for (int trial = 0; trial < 2000; trial++) {
      int n = 1 + random.nextInt(6);
      int m = n + random.nextInt(3);
      int kind = trial % 3;
      // kind 0: SmallDenseDomain, 1: IntervalDomain, 2: IntervalDomain with sparse values
      int[] base = IntStream.range(0, m).map(k -> kind == 2 ? 100_000 * k - 7 : k - 2).toArray();

      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        IntDomain dom = kind == 0 ? new SmallDenseDomain() : new IntervalDomain();
        for (int k = 0; k < m; k++) {
          if (random.nextInt(3) > 0) {
            dom.unionAdapt(base[k], base[k]);
          }
        }
        if (dom.isEmpty()) {
          int k = random.nextInt(m);
          dom.unionAdapt(base[k], base[k]);
        }
        x[i] = new IntVar(store, "x" + i, dom);
      }
      String instance = "trial " + trial + " " + Arrays.toString(x);
      store.impose(new Alldistinct(x));

      // imposition raises the level before the first propagation
      Map<Integer, String> domainsAtLevel = new HashMap<>();
      boolean consistent = store.consistency();
      assertRegularDomainConsistent(x, distinct, consistent, instance);
      while (consistent) {
        domainsAtLevel.put(store.level, Arrays.toString(x));
        List<IntVar> free = Arrays.stream(x).filter(v -> !v.singleton()).toList();
        if (free.isEmpty()) {
          break;
        }
        store.setLevel(store.level + 1);
        for (int change = 1 + random.nextInt(2); change > 0; change--) {
          IntVar v = free.get(random.nextInt(free.size()));
          if (v.singleton()) {
            continue;
          }
          int[] values = valuesOf(v);
          int value = values[random.nextInt(values.length)];
          if (random.nextInt(3) == 0) {
            v.domain.in(store.level, v, value, value);
          } else {
            v.domain.inComplement(store.level, v, value);
          }
        }
        consistent = store.consistency();
        assertRegularDomainConsistent(x, distinct, consistent, instance);
      }
      while (store.level > 0) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
        if (domainsAtLevel.containsKey(store.level)) {
          assertThat(Arrays.toString(x)).as(instance).isEqualTo(domainsAtLevel.get(store.level));
        }
        List<IntVar> free = Arrays.stream(x).filter(v -> !v.singleton()).toList();
        if (!free.isEmpty() && random.nextBoolean()) {
          IntVar v = free.get(random.nextInt(free.size()));
          store.setLevel(store.level + 1);
          v.domain.in(store.level, v, v.max(), v.max());
          assertRegularDomainConsistent(x, distinct, store.consistency(), instance);
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
          if (domainsAtLevel.containsKey(store.level)) {
            assertThat(Arrays.toString(x)).as(instance).isEqualTo(domainsAtLevel.get(store.level));
          }
        }
      }
    }
  }

  // Alldistinct keeps its graph in bit sets over value offsets when the union of initial domains
  // spans at most 512 values, in bit sets over value indexes when it has at most 512 values, and in
  // adjacency lists otherwise. In each representation, with domains spread over several words and
  // mixed domain types, the remaining values after every propagation of a dive must be exactly the
  // values that take part in a matching (domain consistency), and backtracking must restore them.
  @Test
  void testAlldistinctIsDomainConsistentInEveryRepresentation() {

    Random random = new Random(31);
    for (int trial = 0; trial < 1600; trial++) {
      int kind = trial % 4;
      int n = 2 + random.nextInt(7);
      int m = n + random.nextInt(4);
      // kind 0: one word, 1: offsets over several words, 2: sparse indexes, 3: adjacency lists
      int span = kind == 0 ? 64 : kind == 1 ? 65 + random.nextInt(448) : 1_000_000;
      int origin = random.nextInt(201) - 100;
      int[] pool = random.ints(origin, origin + span).distinct().limit(m).sorted().toArray();

      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        IntDomain dom = new IntervalDomain();
        for (int value : pool) {
          if (random.nextInt(3) > 0) {
            dom.unionAdapt(value, value);
          }
        }
        if (kind == 3 && i < 2) {
          // wide variables make the union larger than 512 values
          random.ints(origin, origin + 3000).limit(600).forEach(v -> dom.unionAdapt(v, v));
        }
        if (dom.isEmpty()) {
          int value = pool[random.nextInt(m)];
          dom.unionAdapt(value, value);
        }
        if (dom.max() - dom.min() < 64 && random.nextBoolean()) {
          SmallDenseDomain small = new SmallDenseDomain();
          small.unionAdapt(dom);
          x[i] = new IntVar(store, "x" + i, small);
        } else {
          x[i] = new IntVar(store, "x" + i, dom);
        }
      }
      String instance = "trial " + trial + " " + Arrays.toString(x);
      store.impose(new Alldistinct(x));

      Map<Integer, String> domainsAtLevel = new HashMap<>();
      boolean consistent = store.consistency();
      assertAlldistinctDomainConsistent(x, consistent, instance);
      while (consistent) {
        domainsAtLevel.put(store.level, Arrays.toString(x));
        List<IntVar> free = Arrays.stream(x).filter(v -> !v.singleton()).toList();
        if (free.isEmpty()) {
          break;
        }
        store.setLevel(store.level + 1);
        for (int change = 1 + random.nextInt(3); change > 0; change--) {
          IntVar v = free.get(random.nextInt(free.size()));
          if (v.singleton()) {
            continue;
          }
          int[] values = valuesOf(v);
          int value = values[random.nextInt(values.length)];
          switch (random.nextInt(4)) {
            case 0 -> v.domain.in(store.level, v, value, value);
            case 1 -> v.domain.in(store.level, v, value, v.max());
            default -> v.domain.inComplement(store.level, v, value);
          }
        }
        consistent = store.consistency();
        assertAlldistinctDomainConsistent(x, consistent, instance);
      }
      while (store.level > 0) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
        if (domainsAtLevel.containsKey(store.level)) {
          assertThat(Arrays.toString(x)).as(instance).isEqualTo(domainsAtLevel.get(store.level));
        }
      }
    }
  }

  // The values of each variable which take part in a matching of all variables to distinct values
  // (computed by augmenting paths, so domains may be large), or null if there is no such matching.
  private static int[][] alldistinctSupports(IntVar[] x) {
    int n = x.length;
    int[][] domains = new int[n][];
    for (int i = 0; i < n; i++) {
      domains[i] = valuesOf(x[i]);
    }
    int[][] supports = new int[n][];
    for (int i = 0; i < n; i++) {
      int variable = i;
      supports[i] =
          Arrays.stream(domains[i]).filter(v -> matchingExists(domains, variable, v)).toArray();
      if (supports[i].length == 0) {
        return null;
      }
    }
    return supports;
  }

  private static boolean matchingExists(int[][] domains, int fixed, int fixedValue) {
    Map<Integer, Integer> holder = new HashMap<>();
    holder.put(fixedValue, fixed);
    for (int i = 0; i < domains.length; i++) {
      if (i != fixed && !augmentMatching(domains, i, fixed, fixedValue, holder, new HashSet<>())) {
        return false;
      }
    }
    return true;
  }

  private static boolean augmentMatching(
      int[][] domains,
      int i,
      int fixed,
      int fixedValue,
      Map<Integer, Integer> holder,
      Set<Integer> visited) {
    for (int v : domains[i]) {
      if (v != fixedValue && visited.add(v)) {
        Integer j = holder.get(v);
        if (j == null || augmentMatching(domains, j, fixed, fixedValue, holder, visited)) {
          holder.put(v, i);
          return true;
        }
      }
    }
    return false;
  }

  private static void assertAlldistinctDomainConsistent(
      IntVar[] x, boolean consistent, String instance) {
    if (!consistent) {
      assertThat(alldistinctSupports(x)).as(instance + " failed with solutions").isNull();
      return;
    }
    int[][] supports = alldistinctSupports(x);
    assertThat(supports).as(instance + " no solution " + Arrays.toString(x)).isNotNull();
    for (int i = 0; i < x.length; i++) {
      assertThat(valuesOf(x[i]))
          .as(instance + " " + Arrays.toString(x))
          .containsExactly(supports[i]);
    }
  }

  // Alldiff must be bounds(Z) consistent: after propagation the minimum and the maximum of every
  // variable take part in an all different assignment where every variable ranges over the interval
  // between its bounds. It must also never remove a solution, along random dives and after
  // backtracking.
  @Test
  void testAlldiffIsBoundsConsistentAcrossBacktracking() {

    Random random = new Random(29);
    for (int trial = 0; trial < 500; trial++) {
      int n = 1 + random.nextInt(6);
      int m = n + random.nextInt(3);
      boolean dense = trial % 2 == 0;

      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        IntDomain dom = dense ? new SmallDenseDomain() : new IntervalDomain();
        for (int k = 0; k < m; k++) {
          if (random.nextInt(3) > 0) {
            dom.unionAdapt(k, k);
          }
        }
        if (dom.isEmpty()) {
          int k = random.nextInt(m);
          dom.unionAdapt(k, k);
        }
        x[i] = new IntVar(store, "x" + i, dom);
      }
      String instance = "trial " + trial + " " + Arrays.toString(x);
      store.impose(new Alldiff(x));

      List<int[]> solutions = bruteForce(x, SingleConstraintTest::allDifferent);
      boolean consistent = store.consistency();
      assertAlldiffBoundsConsistent(x, solutions, consistent, instance);
      while (consistent) {
        List<IntVar> free = Arrays.stream(x).filter(v -> !v.singleton()).toList();
        if (free.isEmpty()) {
          break;
        }
        store.setLevel(store.level + 1);
        for (int change = 1 + random.nextInt(2); change > 0; change--) {
          IntVar v = free.get(random.nextInt(free.size()));
          if (v.singleton()) {
            continue;
          }
          int[] values = valuesOf(v);
          int value = values[random.nextInt(values.length)];
          if (random.nextInt(3) == 0) {
            v.domain.in(store.level, v, value, value);
          } else {
            v.domain.inComplement(store.level, v, value);
          }
        }
        solutions = bruteForce(x, SingleConstraintTest::allDifferent);
        consistent = store.consistency();
        assertAlldiffBoundsConsistent(x, solutions, consistent, instance);
      }
      while (store.level > 0) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
        List<IntVar> free = Arrays.stream(x).filter(v -> !v.singleton()).toList();
        if (!free.isEmpty() && random.nextBoolean()) {
          IntVar v = free.get(random.nextInt(free.size()));
          store.setLevel(store.level + 1);
          v.domain.in(store.level, v, v.max(), v.max());
          solutions = bruteForce(x, SingleConstraintTest::allDifferent);
          assertAlldiffBoundsConsistent(x, solutions, store.consistency(), instance);
          store.removeLevel(store.level);
          store.setLevel(store.level - 1);
        }
      }
    }
  }

  private static boolean allDifferent(int[] a) {
    return Arrays.stream(a).distinct().count() == a.length;
  }

  private static void assertAlldiffBoundsConsistent(
      IntVar[] x, List<int[]> solutionsBefore, boolean consistent, String instance) {
    String state = instance + " " + Arrays.toString(x);
    if (!consistent) {
      assertThat(solutionsBefore).as(state + " failed with solutions").isEmpty();
      return;
    }
    for (int[] solution : solutionsBefore) {
      for (int i = 0; i < x.length; i++) {
        assertThat(x[i].domain.contains(solution[i]))
            .as(state + " keeps solution " + Arrays.toString(solution))
            .isTrue();
      }
    }
    IntVar[] relaxed = new IntVar[x.length];
    Store relaxedStore = new Store();
    for (int i = 0; i < x.length; i++) {
      relaxed[i] = new IntVar(relaxedStore, x[i].min(), x[i].max());
    }
    List<int[]> relaxedSolutions = bruteForce(relaxed, SingleConstraintTest::allDifferent);
    for (int i = 0; i < x.length; i++) {
      int position = i;
      assertThat(relaxedSolutions.stream().anyMatch(w -> w[position] == x[position].min()))
          .as(state + " min of x" + i + " supported")
          .isTrue();
      assertThat(relaxedSolutions.stream().anyMatch(w -> w[position] == x[position].max()))
          .as(state + " max of x" + i + " supported")
          .isTrue();
    }
  }

  @Test
  void testValueEnumerationContinuesAfterDomainChange() {

    // Remove the value just returned and the next one, as Regular does while it prunes.
    for (IntDomain domain : new IntDomain[] {new IntervalDomain(), new SmallDenseDomain()}) {
      for (int v : new int[] {1, 3, 5}) {
        domain.unionAdapt(v, v);
      }
      List<Integer> values = new ArrayList<>();
      for (ValueEnumeration e = domain.valueEnumeration(); e.hasMoreElements(); ) {
        int v = e.nextElement();
        values.add(v);
        if (v == 1) {
          domain.subtractAdapt(1);
          domain.subtractAdapt(3);
          e.domainHasChanged();
        }
      }
      assertThat(values).as(domain.getClass().getSimpleName()).containsExactly(1, 5);
    }
  }

  // LinearBool keeps the bounds of the sum in trailed counters updated when a 0/1 variable is
  // fixed, so
  // counting all solutions by search checks that the sums are restored on backtracking; repeated
  // variables, variables fixed before imposing and both kinds of right hand side are covered.
  @Test
  void testLinearBoolCountsMatchBruteForce() {

    Random random = new Random(41);
    String[] relations = {"==", "<=", ">="};
    for (int trial = 0; trial < 1500; trial++) {
      Store store = new Store();
      int n = 3 + random.nextInt(5);
      IntVar[] distinct = new IntVar[n];
      for (int i = 0; i < n; i++) {
        distinct[i] =
            random.nextBoolean()
                ? new BooleanVar(store, "b" + i)
                : new IntVar(store, "b" + i, 0, 1);
        if (random.nextInt(6) == 0) {
          distinct[i].domain.in(store.level, distinct[i], random.nextInt(2), 1);
        }
      }
      // a few positions repeat an earlier variable, so that the weights are merged
      int m = n + random.nextInt(3);
      IntVar[] b = new IntVar[m];
      int[] w = new int[m];
      for (int i = 0; i < m; i++) {
        b[i] = i < n ? distinct[i] : distinct[random.nextInt(n)];
        w[i] = (1 + random.nextInt(6)) * (random.nextBoolean() ? 1 : -1);
      }
      String rel = relations[random.nextInt(relations.length)];
      boolean constant = random.nextBoolean();
      int c = random.nextInt(15) - 7;
      IntVar z = new IntVar(store, "z");
      for (int v = -10; v <= 14; v++) {
        if (random.nextInt(3) > 0) {
          z.addDom(v, v);
        }
      }
      if (z.getSize() == 0) {
        z.addDom(0, 0);
      }
      IntVar[] all =
          constant
              ? distinct
              : Stream.concat(Arrays.stream(distinct), Stream.of(z)).toArray(IntVar[]::new);
      Predicate<int[]> holds =
          a -> {
            long sum = 0;
            for (int i = 0; i < m; i++) {
              sum += (long) w[i] * a[Arrays.asList(distinct).indexOf(b[i])];
            }
            long rhs = constant ? c : a[n];
            return switch (rel) {
              case "==" -> sum == rhs;
              case "<=" -> sum <= rhs;
              default -> sum >= rhs;
            };
          };
      int expected = bruteForce(all, holds).size();

      LinearBool linear = constant ? new LinearBool(b, w, rel, c) : new LinearBool(b, w, rel, z);
      // half of the constraints with a constant use watched propagation, despite their length
      boolean watched = constant && random.nextBoolean();
      if (watched) {
        linear.setWatchMinLength(0);
      }
      store.impose(linear);
      assertThat(linear.isWatched()).isEqualTo(watched);
      List<IntVar> order = new ArrayList<>(Arrays.asList(all));
      Collections.shuffle(order, random);
      assertThat(countSolutions(store, order.toArray(new IntVar[0]), random))
          .as("trial %d: %s %s %s", trial, Arrays.toString(w), rel, constant ? c : z)
          .isEqualTo(expected);
    }
  }

  // Several overlapping LinearBool constraints with constant right hand sides, all using watched
  // propagation, against brute force. Counting all solutions backtracks over every watch move; a
  // second run with the counter propagation and the same search must visit the same number of
  // nodes, since both reach the same bounds consistent fixpoint.
  @Test
  void testWatchedLinearBoolSystemsMatchBruteForce() {

    Random random = new Random(43);
    String[] relations = {"==", "<=", ">="};
    for (int trial = 0; trial < 600; trial++) {
      int n = 5 + random.nextInt(9);
      int constraints = 1 + random.nextInt(4);
      int[][] scopes = new int[constraints][];
      int[][] weights = new int[constraints][];
      String[] rels = new String[constraints];
      int[] rhs = new int[constraints];
      for (int k = 0; k < constraints; k++) {
        int m = 3 + random.nextInt(n + 2);
        scopes[k] = new int[m];
        weights[k] = new int[m];
        int big = random.nextInt(3) == 0 ? 20 : 4;
        long positive = 0;
        long negative = 0;
        for (int i = 0; i < m; i++) {
          scopes[k][i] = random.nextInt(n);
          weights[k][i] =
              (1 + random.nextInt(random.nextInt(4) == 0 ? big : 4))
                  * (random.nextInt(4) == 0 ? -1 : 1);
          if (weights[k][i] > 0) {
            positive += weights[k][i];
          } else {
            negative += weights[k][i];
          }
        }
        rels[k] = relations[random.nextInt(relations.length)];
        rhs[k] = (int) (negative + random.nextInt((int) (positive - negative) + 1));
      }
      // most equalities hold for some assignment, so that the search goes deep on both sides
      int[] witness = random.ints(n, 0, 2).toArray();
      for (int k = 0; k < constraints; k++) {
        if (rels[k].equals("==") && random.nextInt(4) > 0) {
          rhs[k] = 0;
          for (int i = 0; i < scopes[k].length; i++) {
            rhs[k] += weights[k][i] * witness[scopes[k][i]];
          }
        }
      }
      int[] fixedBefore = new int[n];
      for (int i = 0; i < n; i++) {
        fixedBefore[i] = random.nextInt(8) == 0 ? random.nextInt(2) : -1;
      }
      int seed = random.nextInt();

      long[] nodes = new long[2];
      int[] counts = new int[2];
      int expected = -1;
      for (int mode = 0; mode < 2; mode++) {
        Store store = new Store();
        IntVar[] x = new IntVar[n];
        for (int i = 0; i < n; i++) {
          x[i] = i % 2 == 0 ? new BooleanVar(store, "b" + i) : new IntVar(store, "b" + i, 0, 1);
          if (fixedBefore[i] >= 0) {
            x[i].domain.in(store.level, x[i], fixedBefore[i], fixedBefore[i]);
          }
        }
        if (mode == 0) {
          expected =
              bruteForce(
                      x,
                      a -> {
                        for (int k = 0; k < constraints; k++) {
                          long sum = 0;
                          for (int i = 0; i < scopes[k].length; i++) {
                            sum += (long) weights[k][i] * a[scopes[k][i]];
                          }
                          boolean holds =
                              switch (rels[k]) {
                                case "==" -> sum == rhs[k];
                                case "<=" -> sum <= rhs[k];
                                default -> sum >= rhs[k];
                              };
                          if (!holds) {
                            return false;
                          }
                        }
                        return true;
                      })
                  .size();
        }
        for (int k = 0; k < constraints; k++) {
          IntVar[] scope = Arrays.stream(scopes[k]).mapToObj(i -> x[i]).toArray(IntVar[]::new);
          LinearBool linear = new LinearBool(scope, weights[k], rels[k], rhs[k]);
          linear.setWatchMinLength(mode == 0 ? 0 : Integer.MAX_VALUE);
          store.impose(linear);
          assertThat(linear.isWatched()).isEqualTo(mode == 0);
        }
        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);
        search.getSolutionListener().searchAll(true);
        search.getSolutionListener().recordSolutions(false);
        boolean found =
            search.labeling(store, new SimpleSelect<>(x, null, new IndomainRandom<>(seed)));
        counts[mode] = found ? search.getSolutionListener().solutionsNo() : 0;
        nodes[mode] = search.getNodes();
      }
      String description =
          "trial "
              + trial
              + ": "
              + IntStream.range(0, constraints)
                  .mapToObj(
                      k ->
                          Arrays.toString(scopes[k])
                              + Arrays.toString(weights[k])
                              + rels[k]
                              + rhs[k])
                  .collect(Collectors.joining(", "))
              + " fixed "
              + Arrays.toString(fixedBefore);
      assertThat(counts[0]).as(description).isEqualTo(expected);
      assertThat(counts[1]).as(description).isEqualTo(expected);
      assertThat(nodes[0]).as(description).isEqualTo(nodes[1]);
    }
  }

  // The watches of a watched LinearBool are kept on backtracking, while the prefix and its slack
  // are restored. A random walk that goes down by decisions and jumps back by several levels at a
  // time checks that the watched constraint prunes the same domains as the counters at every node.
  @Test
  void testWatchedLinearBoolPrunesAsCountersAfterBacktracking() {

    Random random = new Random(47);
    String[] relations = {"==", "<=", ">="};
    for (int trial = 0; trial < 200; trial++) {
      int n = 20 + random.nextInt(30);
      int constraints = 1 + random.nextInt(3);
      int[][] scopes = new int[constraints][];
      int[][] weights = new int[constraints][];
      String[] rels = new String[constraints];
      int[] rhs = new int[constraints];
      for (int k = 0; k < constraints; k++) {
        int m = n / 2 + random.nextInt(n / 2 + 1);
        scopes[k] = random.ints(m, 0, n).toArray();
        weights[k] = new int[m];
        long positive = 0;
        long negative = 0;
        for (int i = 0; i < m; i++) {
          weights[k][i] =
              (1 + random.nextInt(random.nextInt(4) == 0 ? 30 : 5))
                  * (random.nextInt(4) == 0 ? -1 : 1);
          if (weights[k][i] > 0) {
            positive += weights[k][i];
          } else {
            negative += weights[k][i];
          }
        }
        rels[k] = relations[random.nextInt(relations.length)];
        // close to one end of the range, so that both sides propagate early in a dive
        long range = positive - negative;
        rhs[k] =
            (int)
                (random.nextBoolean()
                    ? negative + random.nextInt((int) range / 3 + 1)
                    : positive - random.nextInt((int) range / 3 + 1));
      }

      Store[] stores = new Store[2];
      IntVar[][] x = new IntVar[2][n];
      for (int mode = 0; mode < 2; mode++) {
        stores[mode] = new Store();
        for (int i = 0; i < n; i++) {
          x[mode][i] = new BooleanVar(stores[mode], "b" + i);
        }
        for (int k = 0; k < constraints; k++) {
          IntVar[] modeVars = x[mode];
          IntVar[] vars =
              Arrays.stream(scopes[k]).mapToObj(i -> modeVars[i]).toArray(IntVar[]::new);
          LinearBool linear = new LinearBool(vars, weights[k], rels[k], rhs[k]);
          linear.setWatchMinLength(mode == 0 ? 0 : Integer.MAX_VALUE);
          stores[mode].impose(linear);
        }
      }
      boolean[] consistent = {stores[0].consistency(), stores[1].consistency()};
      assertThat(consistent[0]).as("trial " + trial + " root").isEqualTo(consistent[1]);
      if (!consistent[0]) {
        continue;
      }
      List<String> path = new ArrayList<>();
      for (int step = 0; step < 300; step++) {
        int level = stores[0].level;
        boolean allFixed = Arrays.stream(x[0]).allMatch(IntVar::singleton);
        if (level > 0 && (!consistent[0] || allFixed || random.nextInt(4) == 0)) {
          int target = random.nextInt(level);
          for (int mode = 0; mode < 2; mode++) {
            while (stores[mode].level > target) {
              stores[mode].removeLevel(stores[mode].level);
              stores[mode].setLevel(stores[mode].level - 1);
            }
          }
          path.add("back to " + target);
          consistent[0] = true;
          continue;
        }
        if (!consistent[0] || allFixed) {
          break;
        }
        int i = random.nextInt(n);
        while (x[0][i].singleton()) {
          i = random.nextInt(n);
        }
        int value = random.nextInt(2);
        path.add("b" + i + "=" + value);
        for (int mode = 0; mode < 2; mode++) {
          Store store = stores[mode];
          store.setLevel(store.level + 1);
          IntVar v = x[mode][i];
          v.domain.in(store.level, v, value, value);
          consistent[mode] = store.consistency();
        }
        String description = "trial " + trial + " path " + path;
        assertThat(consistent[0]).as(description).isEqualTo(consistent[1]);
        if (consistent[0]) {
          for (int j = 0; j < n; j++) {
            assertThat(x[0][j].dom().toString())
                .as(description + " b" + j)
                .isEqualTo(x[1][j].dom().toString());
          }
        }
      }
    }
  }

  // A LinearBool imposed during search keeps the counter propagation, as the watches of the store
  // are not removed on backtracking.
  @Test
  void testLinearBoolImposedDuringSearchIsNotWatched() {
    Store store = new Store();
    IntVar[] x = new IntVar[10];
    for (int i = 0; i < x.length; i++) {
      x[i] = new BooleanVar(store, "b" + i);
    }
    int[] w = new int[x.length];
    Arrays.fill(w, 1);
    store.setLevel(1);
    LinearBool linear = new LinearBool(x, w, "<=", 2);
    linear.setWatchMinLength(0);
    store.impose(linear);
    assertThat(linear.isWatched()).isFalse();
    assertThat(store.consistency()).isTrue();
  }

  @Test
  void testLinearBoolRejectsInvalidArguments() {

    Store store = new Store();
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar x = new IntVar(store, "x", 0, 2);
    assertThatThrownBy(() -> new LinearBool(new IntVar[] {b, x}, new int[] {1, 1}, "==", 1))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new LinearBool(new IntVar[] {b}, new int[] {1}, "==", b))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new LinearBool(new IntVar[] {b}, new int[] {1}, "!=", 0))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new LinearBool(new IntVar[] {b}, new int[] {1, 2}, "==", 0))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void sumIntWithARepeatedVariableCountsMatchBruteForce() {
    // a variable repeated in the list, or also the sum: pruning one occurrence changes the others
    String[] relations = {"==", "<=", "<", ">", ">=", "!="};
    Random random = new Random(47);
    for (int trial = 0; trial < 2000; trial++) {
      Store store = new Store();
      int k = 2 + random.nextInt(2);
      IntVar[] v = new IntVar[k];
      for (int i = 0; i < k; i++) {
        v[i] = randomVar(store, "v" + i, -3, 4, random);
      }
      int[] pick = new int[2 + random.nextInt(3)];
      IntVar[] list = new IntVar[pick.length];
      for (int i = 0; i < pick.length; i++) {
        pick[i] = random.nextInt(k);
        list[i] = v[pick[i]];
      }
      int sumIndex = random.nextInt(k);
      String rel = relations[random.nextInt(relations.length)];
      int expected =
          bruteForce(
                  v,
                  a -> {
                    long total = 0;
                    for (int p : pick) {
                      total += a[p];
                    }
                    long s = a[sumIndex];
                    return switch (rel) {
                      case "==" -> total == s;
                      case "<=" -> total <= s;
                      case "<" -> total < s;
                      case ">" -> total > s;
                      case ">=" -> total >= s;
                      default -> total != s;
                    };
                  })
              .size();

      store.impose(new SumInt(list, rel, v[sumIndex]));
      assertThat(countSolutions(store, v, random))
          .as("trial %d: sum %s %s %s", trial, Arrays.toString(list), rel, v[sumIndex])
          .isEqualTo(expected);
    }
  }

  @Test
  void sumIntAndLinearIntReachTheirFixpointThroughDivesAndBacktracks() {
    // SumInt ==: when sum.max falls into a hole of the sum's domain the pruning must run again;
    // SumInt over more than three variables drops fixed terms on a trail; LinearInt and SumInt skip
    // a
    // pruning pass when no term can lose a value. After every decision and every backtrack the
    // domains must be those a fresh store reaches from the same domains.
    String[] relations = {"==", "<=", ">=", "!="};
    Random random = new Random(61);
    for (int trial = 0; trial < 1500; trial++) {
      Store store = new Store();
      int n = 2 + random.nextInt(4);
      IntVar[] x = new IntVar[n + 1];
      for (int i = 0; i <= n; i++) {
        x[i] =
            i < n
                ? randomVar(store, "x" + i, -2, 4, random)
                : randomVar(store, "s", -4, 12, random);
      }
      int[] w = new int[n + 1];
      boolean weighted = random.nextBoolean();
      for (int i = 0; i < n; i++) {
        w[i] = weighted ? random.nextInt(7) - 3 : 1;
      }
      w[n] = -1;
      String rel = relations[random.nextInt(relations.length)];
      Function<IntVar[], Constraint> make =
          v -> weighted ? new LinearInt(v, w, rel, 0) : new SumInt(Arrays.copyOf(v, n), rel, v[n]);
      String instance =
          "trial " + trial + " " + (weighted ? Arrays.toString(w) : "sum") + " " + rel;
      store.impose(make.apply(x));
      boolean consistent = store.consistency();
      assertSameAsFreshStore(x, make, consistent, instance);
      List<String> domainsAtLevel = new ArrayList<>();
      while (consistent) {
        domainsAtLevel.add(Arrays.toString(x));
        List<IntVar> free = Arrays.stream(x).filter(v -> !v.singleton()).toList();
        if (free.isEmpty()) {
          break;
        }
        IntVar v = free.get(random.nextInt(free.size()));
        int[] values = valuesOf(v);
        int value = values[random.nextInt(values.length)];
        store.setLevel(store.level + 1);
        switch (random.nextInt(3)) {
          case 0 -> v.domain.inComplement(store.level, v, value);
          case 1 -> v.domain.inMax(store.level, v, Math.max(value, v.min()));
          default -> v.domain.inMin(store.level, v, Math.min(value, v.max()));
        }
        consistent = store.consistency();
        assertSameAsFreshStore(x, make, consistent, instance);
      }
      while (store.level > 0) {
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
        if (store.level < domainsAtLevel.size()) {
          assertThat(Arrays.toString(x)).as(instance).isEqualTo(domainsAtLevel.get(store.level));
        }
      }
    }
  }

  private static void assertSameAsFreshStore(
      IntVar[] x, Function<IntVar[], Constraint> make, boolean consistent, String instance) {
    Store fresh = new Store();
    IntVar[] y = new IntVar[x.length];
    for (int i = 0; i < x.length; i++) {
      y[i] = new IntVar(fresh, x[i].id(), x[i].dom().cloneLight());
    }
    fresh.impose(make.apply(y));
    boolean freshConsistent = fresh.consistency();
    if (!consistent) {
      return;
    }
    assertThat(freshConsistent).as(instance + " " + Arrays.toString(x)).isTrue();
    assertThat(Arrays.toString(y)).as(instance + " not at fixpoint").isEqualTo(Arrays.toString(x));
  }

  @Test
  void networkFlowWithAWeightThatIsAnotherArcsFlowCountsMatchBruteForce() {
    // the weight of one arc is the flow of another: pruning the flow during the sensitivity
    // analysis left the arc cost behind its weight (AssertionError in Pruning.analyzeArc); and a
    // cost that is also an arc variable never told the network of its changes
    Random random = new Random(59);
    for (int trial = 0; trial < 1000; trial++) {
      int[] supply = {random.nextInt(3), random.nextInt(3)};
      int d0 = random.nextInt(supply[0] + supply[1] + 1);
      int[] demand = {d0, supply[0] + supply[1] - d0};
      int[] w = {random.nextInt(3), random.nextInt(3), random.nextInt(3), random.nextInt(3)};
      int[] hi = {1 + random.nextInt(3), 1 + random.nextInt(3), 1 + random.nextInt(3), 3};
      // arc wk has the flow of arc fk as its weight; with costIsFlow the cost is the flow of arc 3
      int wk = random.nextInt(3);
      int fk = (wk + 1 + random.nextInt(2)) % 3;
      boolean costIsFlow = random.nextInt(3) == 0;
      Store store = new Store();
      IntVar[] f = new IntVar[4];
      for (int k = 0; k < 4; k++) {
        f[k] = new IntVar(store, "f" + k, 0, hi[k]);
      }
      IntVar cost = costIsFlow ? f[3] : new IntVar(store, "cost", 0, 40);
      int expected = 0;
      for (int[] t : tuples(hi)) {
        if (t[0] + t[1] != supply[0]
            || t[2] + t[3] != supply[1]
            || t[0] + t[2] != demand[0]
            || t[1] + t[3] != demand[1]) {
          continue;
        }
        int total = 0;
        for (int k = 0; k < 4; k++) {
          total += (k == wk ? t[fk] : w[k]) * t[k];
        }
        if (costIsFlow ? total == t[3] : total <= 40) {
          expected++;
        }
      }
      NetworkBuilder net = new NetworkBuilder();
      Node[] sources = {net.addNode("s0", supply[0]), net.addNode("s1", supply[1])};
      Node[] sinks = {net.addNode("t0", -demand[0]), net.addNode("t1", -demand[1])};
      for (int k = 0; k < 4; k++) {
        if (k == wk) {
          net.addArc(sources[k / 2], sinks[k % 2], f[fk], f[k]);
        } else {
          net.addArc(sources[k / 2], sinks[k % 2], w[k], f[k]);
        }
      }
      net.setCostVariable(cost);
      store.impose(net.build());
      IntVar[] all = costIsFlow ? f : new IntVar[] {f[0], f[1], f[2], f[3], cost};
      assertThat(countSolutions(store, all, random))
          .as(
              "trial %d supply %s demand %s weights %s wk %d fk %d",
              trial, Arrays.toString(supply), Arrays.toString(demand), Arrays.toString(w), wk, fk)
          .isEqualTo(expected);
    }
  }

  @Test
  void softAlldifferentWithTheCostAlsoInTheList() {
    // the cost c is also x1: the network's cost handler replaced the handler of x1, so changes of
    // x1 never reached the value graph and both solutions were lost
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 1);
    x0.addDom(3, 3);
    IntVar c = new IntVar(store, "c", 1, 2);
    IntVar x2 = new IntVar(store, "x2", 0, 1);
    store.imposeDecomposition(
        new SoftAlldifferent(new IntVar[] {x0, c, x2}, c, ViolationMeasure.VARIABLE_BASED));
    // c = 1 = 3 - |distinct values|: [1, 1, 0] and [3, 1, 1]
    assertThat(countSolutions(store, new IntVar[] {x0, c, x2}, new Random(1))).isEqualTo(2);
  }

  /** All tuples t with 0 <= t[i] <= hi[i]. */
  private static List<int[]> tuples(int[] hi) {
    List<int[]> all = new ArrayList<>();
    all.add(new int[0]);
    for (int h : hi) {
      List<int[]> next = new ArrayList<>();
      for (int[] t : all) {
        for (int v = 0; v <= h; v++) {
          int[] u = Arrays.copyOf(t, t.length + 1);
          u[t.length] = v;
          next.add(u);
        }
      }
      all = next;
    }
    return all;
  }

  @Test
  void channelReifWithXAlsoItsOwnBoolean() {
    // x is the 0/1 variable of both values 1 and 3: setting it to 0 for value 3 fixed x to 0, a
    // value without an item, and the lookup of its 0/1 variable threw NullPointerException
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    store.impose(new ChannelReif(x, new IntVar[] {x, x}, new int[] {1, 3}));
    // x = 0: both items off and x is neither 1 nor 3; x = 1 would turn the item of 3 on
    assertThat(countSolutions(store, new IntVar[] {x}, new Random(1))).isEqualTo(1);
  }

  @Test
  void spreadFailsWhenNoValueFitsTheCostBound() {
    // cost <= 3 allows |4 * v - 10| <= 1, which no integer v satisfies; narrow() used to call in()
    // with min 3 > max 2 and threw IllegalStateException instead of failing
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", -1, 4), new IntVar(store, "x1", -1, 4)};
    IntVar cost = new IntVar(store, "cost", 0, 3);
    store.impose(new Spread(x, 4, 10, 5, cost));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void knapsackRejectsAQuantityThatIsTheProfitOrTheCapacity() {
    // a free quantity that is also the profit or the capacity broke the tree invariants
    // (IllegalStateException "Slice variable has not been adjusted"); fixed values still share
    Store store = new Store();
    IntVar q = new IntVar(store, "q", 1, 2);
    IntVar capacity = new IntVar(store, "capacity", 0, 10);
    assertThatThrownBy(
            () -> new Knapsack(new int[] {1}, new int[] {2}, new IntVar[] {q}, capacity, q))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(
            () -> new Knapsack(new int[] {1}, new int[] {2}, new IntVar[] {q}, q, capacity))
        .isInstanceOf(IllegalArgumentException.class);

    IntVar two = new IntVar(store, "two", 2, 2);
    IntVar other = new IntVar(store, "other", 0, 3);
    IntVar weight = new IntVar(store, "weight", 0, 20);
    store.impose(
        new Knapsack(new int[] {1, 2}, new int[] {1, 1}, new IntVar[] {two, other}, weight, two));
    assertThat(countSolutions(store, new IntVar[] {other, weight}, new Random(1))).isEqualTo(1);
  }

  @Test
  void directedReachableWithTheRootAlsoANodeVariable() {
    // ns[2] is also the root: removing root candidates fixed ns[2] while the count of selected
    // nodes was already taken, and the stale count lost both solutions
    Store store = new Store();
    IntVar n0 = new IntVar(store, "n0", 0, 1);
    IntVar n1 = new IntVar(store, "n1", 1, 1);
    IntVar r = new IntVar(store, "r", 0, 1);
    IntVar e0 = new IntVar(store, "e0", 0, 1);
    IntVar e1 = new IntVar(store, "e1", 0, 1);
    store.impose(
        new Reachable(
            new int[] {2, 1},
            new int[] {0, 2},
            r,
            new IntVar[] {n0, n1, r},
            new IntVar[] {e0, e1},
            0,
            true));
    // root 1 = ns[2] selected, e1 = 1->2 selected; n0 and e0 = 2->0 both on or both off
    assertThat(countSolutions(store, new IntVar[] {n0, n1, r, e0, e1}, new Random(1))).isEqualTo(2);
  }

  @Test
  void sumBoolWithARepeatedVariableCountsMatchBruteForce() {
    // the sum also in the list, or a list variable repeated: x0 + x1 > x1 with x0 = 0 pruned x1 to
    // 0 through the sum and kept the stale bound of the list, so it accepted 0 + 0 > 0
    String[] relations = {"==", "<=", "<", ">", ">=", "!="};
    Random random = new Random(53);
    for (int trial = 0; trial < 2000; trial++) {
      Store store = new Store();
      int k = 2 + random.nextInt(2);
      IntVar[] v = new IntVar[k + 1];
      for (int i = 0; i < k; i++) {
        v[i] = new IntVar(store, "v" + i, 0, 1);
      }
      v[k] = randomVar(store, "s", -1, 4, random);
      int[] pick = new int[2 + random.nextInt(3)];
      IntVar[] list = new IntVar[pick.length];
      for (int i = 0; i < pick.length; i++) {
        pick[i] = random.nextInt(k);
        list[i] = v[pick[i]];
      }
      int sumIndex = random.nextInt(k + 1);
      String rel = relations[random.nextInt(relations.length)];
      boolean reified = random.nextBoolean();
      IntVar b = new IntVar(store, "b", 0, 1);
      IntVar[] all = Arrays.copyOf(v, k + 2);
      all[k + 1] = b;
      int expected =
          bruteForce(
                  all,
                  a -> {
                    int total = 0;
                    for (int p : pick) {
                      total += a[p];
                    }
                    int s = a[sumIndex];
                    boolean holds =
                        switch (rel) {
                          case "==" -> total == s;
                          case "<=" -> total <= s;
                          case "<" -> total < s;
                          case ">" -> total > s;
                          case ">=" -> total >= s;
                          default -> total != s;
                        };
                    return reified ? holds == (a[k + 1] == 1) : holds && a[k + 1] == 0;
                  })
              .size();

      SumBool c = new SumBool(list, rel, v[sumIndex]);
      if (reified) {
        store.impose(new Reified(c, b));
      } else {
        store.impose(c);
        store.impose(new XeqC(b, 0));
      }
      assertThat(countSolutions(store, all, random))
          .as(
              "trial %d: sum %s %s %s reified %b",
              trial, Arrays.toString(list), rel, v[sumIndex], reified)
          .isEqualTo(expected);
    }
  }

  @Test
  void testConditionalSelectCountsMatchBruteForce() {

    Random random = new Random(47);
    for (int trial = 0; trial < 2000; trial++) {
      Store store = new Store();
      int n = 1 + random.nextInt(4);
      IntVar[] b = new IntVar[n];
      IntVar[] x = new IntVar[n];
      IntVar y = randomVar(store, "y", -2, 2, random);
      List<IntVar> all = new ArrayList<>(List.of(y));
      for (int i = 0; i < n; i++) {
        int kind = random.nextInt(4);
        b[i] = new IntVar(store, "b" + i, kind == 0 ? 0 : kind == 1 ? 1 : 0, kind == 0 ? 0 : 1);
        all.add(b[i]);
        int share = random.nextInt(6);
        if (share == 0) {
          x[i] = y;
        } else if (share == 1 && i > 0) {
          x[i] = x[random.nextInt(i)];
        } else {
          x[i] = randomVar(store, "x" + i, -2, 2, random);
          all.add(x[i]);
        }
      }
      IntVar[] vars = all.toArray(new IntVar[0]);
      int[] bAt = new int[n];
      int[] xAt = new int[n];
      for (int i = 0; i < n; i++) {
        bAt[i] = all.indexOf(b[i]);
        xAt[i] = all.indexOf(x[i]);
      }
      int expected =
          bruteForce(
                  vars,
                  a -> {
                    for (int i = 0; i < n; i++) {
                      if (a[bAt[i]] == 1) {
                        return a[xAt[i]] == a[0];
                      }
                    }
                    return false;
                  })
              .size();

      try {
        store.impose(new ConditionalSelect(b, x, y));
      } catch (FailException _) {
        assertThat(expected).as("trial %d: failed at imposition", trial).isZero();
        continue;
      }
      Collections.shuffle(all, random);
      assertThat(countSolutions(store, all.toArray(new IntVar[0]), random))
          .as(
              "trial %d: ConditionalSelect(%s, %s, %s)",
              trial, Arrays.toString(b), Arrays.toString(x), y)
          .isEqualTo(expected);
    }
  }

  @Test
  void conditionalSelectBoundsResultByPossibleBranches() {

    Store store = new Store();
    BooleanVar c = new BooleanVar(store, "c");
    IntVar t = new IntVar(store, "t", 3, 5);
    IntVar e = new IntVar(store, "e", 7, 9);
    IntVar y = new IntVar(store, "y", 0, 20);
    store.impose(
        new ConditionalSelect(new IntVar[] {c, new IntVar(store, 1, 1)}, new IntVar[] {t, e}, y));
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isEqualTo(3);
    assertThat(y.max()).isEqualTo(9);

    // the then branch cannot reach y any more, so the else branch is selected
    store.impose(new XgtC(y, 6));
    assertThat(store.consistency()).isTrue();
    assertThat(c.max()).isZero();
    assertThat(y.dom().toString()).isEqualTo(e.dom().toString());
  }

  @Test
  void reifiedLinearEntailedByGcdOfFreeWeights() {

    // -x0 - 3 * x1 != -1 holds for x0 = 2 whatever x1 is, since 3 does not divide 1 - 2
    // (found by ConsistencyChecker case ReifiedLinear)
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -2, 3);
    IntVar x1 = new IntVar(store, "x1", -2, 3);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(
        new Reified(new LinearInt(new IntVar[] {x0, x1}, new int[] {-1, -3}, "!=", -1), b));
    assertThat(store.consistency()).isTrue();
    assertThat(b.max()).isOne();
    assertThat(b.min()).isZero();
    store.setLevel(store.level + 1);
    x0.domain.in(store.level, x0, 2, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(b.min()).isOne();

    // 3 * y - 3 * z == -2 has no integer solution: the implication sets c to 0 at once
    IntVar y = new IntVar(store, "y", -2, 3);
    IntVar z = new IntVar(store, "z", -2, 3);
    IntVar c = new IntVar(store, "c", 0, 1);
    store.impose(new Implies(c, new LinearInt(new IntVar[] {y, z}, new int[] {3, -3}, "==", -2)));
    assertThat(store.consistency()).isTrue();
    assertThat(c.max()).isZero();
  }

  @Test
  void testXplusCneqZCountsMatchBruteForce() {

    Random random = new Random(43);
    for (int trial = 0; trial < 1000; trial++) {
      Store store = new Store();
      IntVar x = randomVar(store, "x", -4, 4, random);
      IntVar z = randomVar(store, "z", -4, 4, random);
      int c = random.nextInt(9) - 4;
      IntVar[] all = {x, z};
      int expected = bruteForce(all, a -> a[0] + c != a[1]).size();

      store.impose(new XplusCneqZ(x, c, z));
      assertThat(countSolutions(store, random.nextBoolean() ? all : new IntVar[] {z, x}, random))
          .as("trial %d: %s + %d != %s", trial, x, c, z)
          .isEqualTo(expected);
    }
  }

  @Test
  void testXplusCneqZOnTheSameVariable() {

    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    store.impose(new XplusCneqZ(x, 2, x));
    assertThat(store.consistency()).isTrue();
    assertThat(x.getSize()).isEqualTo(4);
    assertThatThrownBy(() -> store.impose(new XplusCneqZ(x, 0, x)))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testXplusClteqZImpliedCountsMatchBruteForce() {

    Random random = new Random(47);
    for (int trial = 0; trial < 1000; trial++) {
      Store store = new Store();
      IntVar b = random.nextBoolean() ? new BooleanVar(store, "b") : new IntVar(store, "b", 0, 1);
      IntVar x = randomVar(store, "x", -4, 4, random);
      IntVar z = randomVar(store, "z", -4, 4, random);
      int c = random.nextInt(9) - 4;
      IntVar[] all = {b, x, z};
      int expected = bruteForce(all, a -> a[0] == 0 || a[1] + c <= a[2]).size();

      store.impose(new XplusClteqZImplied(b, x, c, z));
      List<IntVar> order = new ArrayList<>(Arrays.asList(all));
      Collections.shuffle(order, random);
      assertThat(countSolutions(store, order.toArray(new IntVar[0]), random))
          .as("trial %d: %s => %s + %d <= %s", trial, b, x, c, z)
          .isEqualTo(expected);
    }
  }

  // An entailed constraint is only marked during search: it is not woken and not counted by
  // sizeConstraints until the store backtracks below the level of the mark, when it propagates
  // again. At the root it is still detached from its variables.
  @Test
  void testEntailedConstraintIsSkippedUntilBacktrack() {

    Store store = new Store();
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar y = new IntVar(store, "y", 0, 10);
    XplusClteqZImplied c = new XplusClteqZImplied(b, x, 0, y);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    int attached = x.sizeConstraints();

    store.setLevel(1);
    b.domain.in(store.level, b, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(c.isEntailed()).isTrue();
    assertThat(x.sizeConstraints()).isEqualTo(attached - 1);
    assertThat(x.dom().constraints()).doesNotContain(c);

    store.setLevel(2);
    x.domain.in(store.level, x, 6, 10);
    assertThat(store.changed[c.getQueueIndex()].contains(c)).isFalse();
    assertThat(store.consistency()).isTrue();
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);

    assertThat(c.isEntailed()).isFalse();
    assertThat(x.sizeConstraints()).isEqualTo(attached);
    store.setLevel(1);
    b.domain.in(store.level, b, 1, 1);
    x.domain.in(store.level, x, 6, 10);
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isEqualTo(6);
    store.removeLevel(1);
    store.setLevel(0);

    b.domain.in(store.level, b, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(c.isEntailed()).isFalse();
    assertThat(x.sizeConstraints()).isEqualTo(attached - 1);
  }

  // A constraint that holds for every value left is marked entailed during search when it is woken,
  // so later changes of its variables do not wake it again; the mark goes on backtracking and the
  // constraint prunes again.
  @Test
  void testEntailedPrimitivesAndExtremaDropThemselves() {
    record Case(
        String name,
        Function<IntVar[], Constraint> make,
        java.util.function.Consumer<IntVar[]> entail,
        java.util.function.Consumer<IntVar[]> afterBacktrack,
        Predicate<IntVar[]> pruned) {}
    List<Case> cases =
        List.of(
            new Case(
                "x <= y",
                v -> new XlteqY(v[0], v[1]),
                v -> {
                  v[0].domain.in(1, v[0], 1, 3);
                  v[1].domain.in(1, v[1], 3, 9);
                },
                v -> v[1].domain.in(1, v[1], 0, 4),
                v -> v[0].max() == 4),
            new Case(
                "x + 2 <= y",
                v -> new XplusClteqZ(v[0], 2, v[1]),
                v -> {
                  v[0].domain.in(1, v[0], 1, 3);
                  v[1].domain.in(1, v[1], 5, 9);
                },
                v -> v[1].domain.in(1, v[1], 0, 4),
                v -> v[0].max() == 2),
            new Case(
                "x + y <= z",
                v -> new XplusYlteqZ(v[0], v[1], v[2]),
                v -> {
                  v[0].domain.in(1, v[0], 1, 2);
                  v[1].domain.in(1, v[1], 1, 2);
                  v[2].domain.in(1, v[2], 5, 9);
                },
                v -> v[2].domain.in(1, v[2], 0, 3),
                v -> v[0].max() == 3),
            new Case(
                "min",
                v -> new Min(new IntVar[] {v[0], v[1]}, v[2]),
                v -> {
                  v[2].domain.in(1, v[2], 2, 2);
                  v[0].domain.in(1, v[0], 2, 2);
                },
                v -> v[1].domain.in(1, v[1], 0, 1),
                v -> v[2].max() == 1),
            new Case(
                "max",
                v -> new Max(new IntVar[] {v[0], v[1]}, v[2]),
                v -> {
                  v[2].domain.in(1, v[2], 8, 8);
                  v[0].domain.in(1, v[0], 8, 8);
                },
                v -> v[1].domain.in(1, v[1], 9, 10),
                v -> v[2].min() == 9),
            new Case(
                "max of two",
                v -> new MaxSimple(v[0], v[1], v[2]),
                v -> {
                  v[2].domain.in(1, v[2], 8, 8);
                  v[0].domain.in(1, v[0], 8, 8);
                },
                v -> v[1].domain.in(1, v[1], 9, 10),
                v -> v[2].min() == 9),
            new Case(
                "element, index fixed",
                v -> new ElementVariableFast(v[3], new IntVar[] {v[0], v[1]}, v[2]),
                v -> {
                  v[3].domain.in(1, v[3], 1, 1);
                  v[2].domain.in(1, v[2], 5, 5);
                },
                v -> {
                  v[3].domain.in(1, v[3], 1, 1);
                  v[2].domain.in(1, v[2], 6, 6);
                },
                v -> v[0].singleton() && v[0].value() == 6),
            new Case(
                "element, all positions hold the value",
                v -> new ElementVariableFast(v[3], new IntVar[] {v[0], v[1]}, v[2]),
                v -> {
                  v[0].domain.in(1, v[0], 5, 5);
                  v[1].domain.in(1, v[1], 5, 5);
                  v[2].domain.in(1, v[2], 5, 5);
                },
                v -> {
                  v[3].domain.in(1, v[3], 1, 1);
                  v[0].domain.in(1, v[0], 3, 3);
                },
                v -> v[2].singleton() && v[2].value() == 3),
            new Case(
                "x != y",
                v -> new XneqY(v[0], v[1]),
                v -> v[0].domain.in(1, v[0], 3, 3),
                v -> v[1].domain.in(1, v[1], 4, 4),
                v -> !v[0].domain.contains(4)),
            new Case(
                "not (x <= y)",
                v -> new Not(new XlteqY(v[0], v[1])),
                v -> {
                  v[0].domain.in(1, v[0], 6, 10);
                  v[1].domain.in(1, v[1], 0, 3);
                },
                v -> v[1].domain.in(1, v[1], 5, 10),
                v -> v[1].max() == 9),
            new Case(
                "sum of Booleans != c",
                v -> new SumBool(new IntVar[] {v[4], v[5]}, "!=", v[2]),
                v -> {
                  v[4].domain.in(1, v[4], 1, 1);
                  v[2].domain.in(1, v[2], 0, 0);
                },
                v -> {
                  v[2].domain.in(1, v[2], 1, 1);
                  v[4].domain.in(1, v[4], 0, 0);
                },
                v -> v[5].max() == 0),
            new Case(
                "count of a value",
                v -> new CountValues(new IntVar[] {v[4], v[5]}, new IntVar[] {v[2]}, new int[] {1}),
                v -> {
                  v[4].domain.in(1, v[4], 1, 1);
                  v[5].domain.in(1, v[5], 0, 0);
                },
                v -> v[2].domain.in(1, v[2], 2, 2),
                v -> v[5].min() == 1));
    for (Case k : cases) {
      Store store = new Store();
      IntVar[] v = {
        new IntVar(store, "a", 0, 10),
        new IntVar(store, "b", 0, 10),
        new IntVar(store, "c", 0, 10),
        new IntVar(store, "i", 1, 2),
        new IntVar(store, "p", 0, 1),
        new IntVar(store, "q", 0, 1)
      };
      Constraint c = k.make().apply(v);
      store.impose(c);
      assertThat(store.consistency()).as(k.name()).isTrue();
      assertThat(c.isEntailed()).as(k.name()).isFalse();

      store.setLevel(1);
      k.entail().accept(v);
      assertThat(store.consistency()).as(k.name()).isTrue();
      assertThat(c.isEntailed()).as(k.name() + " entailed").isTrue();
      store.removeLevel(1);
      store.setLevel(0);
      assertThat(c.isEntailed()).as(k.name() + " after backtrack").isFalse();

      store.setLevel(1);
      k.afterBacktrack().accept(v);
      assertThat(store.consistency()).as(k.name()).isTrue();
      assertThat(k.pruned().test(v)).as(k.name() + " prunes after backtrack").isTrue();
      store.removeLevel(1);
      store.setLevel(0);
    }
  }

  // A constraint that reads one bound of a variable is attached with the MIN_EVENT or MAX_EVENT
  // event and is
  // not woken when only the other bound changes.
  @Test
  void testBoundConstraintIsWokenOnlyByTheBoundItReads() {

    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar z = new IntVar(store, "z", 0, 10);
    XplusClteqZ c = new XplusClteqZ(x, 2, z);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().modelConstraints[IntDomain.MIN_EVENT]).contains(c);
    assertThat(z.dom().modelConstraints[IntDomain.MAX_EVENT]).contains(c);

    store.setLevel(1);
    x.domain.inMax(store.level, x, 7);
    z.domain.inMin(store.level, z, 3);
    assertThat(store.changed[c.getQueueIndex()].contains(c)).isFalse();
    x.domain.inMin(store.level, x, 2);
    assertThat(store.changed[c.getQueueIndex()].contains(c)).isTrue();
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isEqualTo(4);
    z.domain.inMax(store.level, z, 6);
    assertThat(store.consistency()).isTrue();
    assertThat(x.max()).isEqualTo(4);

    // with the same variable on both sides, or an event set by the user, both bounds are watched
    XlteqY same = new XlteqY(x, x);
    assertThat(same.getBoundPruningEvent(x)).isEqualTo(IntDomain.BOUND);
    XplusClteqZ set = new XplusClteqZ(x, 1, z);
    set.setConsistencyPruningEvent(x, IntDomain.BOUND);
    store.impose(set);
    assertThat(x.dom().modelConstraints[IntDomain.BOUND]).contains(set);
  }

  // Constraints attached with MIN_EVENT or MAX_EVENT keep every solution and reach a fixpoint after
  // any
  // decision, including decisions that change only one bound.
  @Test
  void testBoundSideConstraintsKeepSupportsAndReachFixpoint() {

    record Case(
        String name, int arity, Function<IntVar[], Constraint> constraint, Predicate<int[]> test) {}

    List<Case> cases =
        List.of(
            new Case("x <= y", 2, v -> new XlteqY(v[0], v[1]), t -> t[0] <= t[1]),
            new Case("x < y", 2, v -> new XltY(v[0], v[1]), t -> t[0] < t[1]),
            new Case("x >= y", 2, v -> new XgteqY(v[0], v[1]), t -> t[0] >= t[1]),
            new Case("x > y", 2, v -> new XgtY(v[0], v[1]), t -> t[0] > t[1]),
            new Case("x + 2 <= z", 2, v -> new XplusClteqZ(v[0], 2, v[1]), t -> t[0] + 2 <= t[1]),
            new Case(
                "x + y <= z", 3, v -> new XplusYlteqZ(v[0], v[1], v[2]), t -> t[0] + t[1] <= t[2]),
            new Case(
                "b => x - 1 <= z",
                3,
                v -> new XplusClteqZImplied(v[0], v[1], -1, v[2]),
                t -> t[0] == 0 || t[1] - 1 <= t[2]),
            new Case(
                "2x - 3y + z <= 4",
                3,
                v -> new LinearInt(v, new int[] {2, -3, 1}, "<=", 4),
                t -> 2 * t[0] - 3 * t[1] + t[2] <= 4),
            new Case(
                "2x - 3y + z < 4",
                3,
                v -> new LinearInt(v, new int[] {2, -3, 1}, "<", 4),
                t -> 2 * t[0] - 3 * t[1] + t[2] < 4),
            new Case(
                "x - 2y + 3z >= 5",
                3,
                v -> new LinearInt(v, new int[] {1, -2, 3}, ">=", 5),
                t -> t[0] - 2 * t[1] + 3 * t[2] >= 5),
            new Case(
                "x - 2y + 3z > 5",
                3,
                v -> new LinearInt(v, new int[] {1, -2, 3}, ">", 5),
                t -> t[0] - 2 * t[1] + 3 * t[2] > 5),
            new Case(
                "x + y <= z (sum)",
                3,
                v -> new SumInt(new IntVar[] {v[0], v[1]}, "<=", v[2]),
                t -> t[0] + t[1] <= t[2]),
            new Case(
                "x + y > z (sum)",
                3,
                v -> new SumInt(new IntVar[] {v[0], v[1]}, ">", v[2]),
                t -> t[0] + t[1] > t[2]));

    Random random = new Random(53);
    for (Case c : cases) {
      for (int run = 0; run < 300; run++) {
        Store store = new Store();
        IntVar[] vars = new IntVar[c.arity()];
        for (int i = 0; i < vars.length; i++) {
          vars[i] =
              c.name().startsWith("b ") && i == 0
                  ? new IntVar(store, "b", 0, 1)
                  : randomVar(store, "v" + i, -3, 6, random);
        }
        Constraint constraint = c.constraint().apply(vars);
        store.impose(constraint);
        String instance = c.name() + " run " + run + " " + domainsOf(vars);
        checkSupportsAndFixpoint(
            instance,
            store,
            vars,
            v -> bruteForce(v, c.test()),
            () -> rerunAtNewLevel(store, constraint, vars),
            random,
            true);
      }
    }
  }

  private static void decideOnBound(Store store, IntVar v, int value, Random random) {
    switch (random.nextInt(4)) {
      case 0 -> v.domain.inMin(store.level, v, value);
      case 1 -> v.domain.inMax(store.level, v, value);
      case 2 -> v.domain.inComplement(store.level, v, value);
      default -> v.domain.inComplement(store.level, v, random.nextBoolean() ? v.min() : v.max());
    }
  }

  private static IntVar randomVar(Store store, String name, int lo, int hi, Random random) {
    IntVar v = new IntVar(store, name);
    for (int k = lo; k <= hi; k++) {
      if (random.nextInt(4) > 0) {
        v.addDom(k, k);
      }
    }
    if (v.getSize() == 0) {
      v.addDom(lo, lo);
    }
    return v;
  }

  private static int countSolutions(Store store, IntVar[] vars, Random random) {
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    boolean found =
        search.labeling(
            store, new SimpleSelect<>(vars, null, new IndomainRandom<>(random.nextInt())));
    return found ? search.getSolutionListener().solutionsNo() : 0;
  }

  private static List<int[]> bruteForce(IntVar[] vars, Predicate<int[]> constraint) {
    List<int[]> solutions = new ArrayList<>();
    int[][] domains = Arrays.stream(vars).map(SingleConstraintTest::valuesOf).toArray(int[][]::new);
    int[] index = new int[vars.length];
    while (true) {
      int[] assignment = new int[vars.length];
      for (int i = 0; i < vars.length; i++) {
        assignment[i] = domains[i][index[i]];
      }
      if (constraint.test(assignment)) {
        solutions.add(assignment);
      }
      int k = 0;
      while (k < vars.length && ++index[k] == domains[k].length) {
        index[k] = 0;
        k++;
      }
      if (k == vars.length) {
        return solutions;
      }
    }
  }

  private static String domainsOf(IntVar[] vars) {
    return Arrays.stream(vars).map(v -> v.dom().toString()).collect(Collectors.joining(" "));
  }

  private static String rerunAtNewLevel(Store store, Constraint c, IntVar[] vars) {
    int level = store.level;
    store.setLevel(level + 1);
    String result;
    try {
      c.consistency(store);
      result = domainsOf(vars);
    } catch (FailException _) {
      result = "FAIL";
    }
    store.removeLevel(level + 1);
    store.setLevel(level);
    return result;
  }

  /**
   * Propagates, then makes random decisions. After each propagation it checks that no solution
   * listed by the solver for the domains before propagation was removed, and that re-running the
   * constraint does not prune anything more.
   */
  private static void checkSupportsAndFixpointAlongRandomWalk(
      String instance,
      Store store,
      IntVar[] vars,
      Function<IntVar[], List<int[]>> solver,
      Supplier<String> rerun,
      Random random) {
    checkSupportsAndFixpoint(instance, store, vars, solver, rerun, random, false);
  }

  /**
   * Checks supports and fixpoint along a random walk. With bound decisions, the decisions also move
   * a single bound, so that a constraint that misses the event of the bound it reads leaves values
   * it should prune.
   */
  private static void checkSupportsAndFixpoint(
      String instance,
      Store store,
      IntVar[] vars,
      Function<IntVar[], List<int[]>> solver,
      Supplier<String> rerun,
      Random random,
      boolean boundDecisions) {
    List<int[]> solutions = solver.apply(vars);
    for (int step = 0; step < (boundDecisions ? 8 : 6); step++) {
      boolean consistent = store.consistency();
      if (solutions.isEmpty()) {
        // propagation does not have to detect every failure
        return;
      }
      String state = instance + " step " + step;
      assertThat(consistent).as(state).isTrue();
      for (int[] solution : solutions) {
        for (int i = 0; i < vars.length; i++) {
          assertThat(vars[i].domain.contains(solution[i]))
              .as(state + " keeps solution " + Arrays.toString(solution))
              .isTrue();
        }
      }
      String propagated = domainsOf(vars);
      assertThat(rerun.get()).as(state + " re-run").isEqualTo(propagated);

      IntVar v = vars[random.nextInt(vars.length)];
      if (v.singleton()) {
        continue;
      }
      store.setLevel(store.level + 1);
      int value = valuesOf(v)[random.nextInt(v.getSize())];
      if (boundDecisions) {
        decideOnBound(store, v, value, random);
      } else if (random.nextBoolean()) {
        v.domain.inValue(store.level, v, value);
      } else {
        v.domain.inComplement(store.level, v, value);
      }
      solutions = solver.apply(vars);
    }
  }

  @Test
  void countWithCounterInTheListReachesFixpoint() {
    // magicseq: count(4, [x0, x1, x2, x3], x3). Narrowing the counter x3 to {0..3} removed the
    // value 4 from x3, which is also in the list, so the maximal count dropped to 2 but the
    // constraint was not run again for its own change.
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 1);
    IntVar x1 = new IntVar(store, "x1");
    x1.addDom(1, 2);
    x1.addDom(4, 4);
    IntVar x2 = new IntVar(store, "x2", 0, 4);
    IntVar x3 = new IntVar(store, "x3", 0, 4);

    store.impose(new Count(new IntVar[] {x0, x1, x2, x3}, x3, 4));

    assertThat(store.consistency()).isTrue();
    assertThat(x3.dom().toString()).isEqualTo("{0..2}");
  }

  @Test
  void countAppliesCountedCaseAfterNarrowingCounter() {
    // Narrowing counter {0, 5..9} to [0, 3] makes it 0, so value 1 must be removed from the list
    // in the same call.
    Store store = new Store();
    IntVar[] list = {
      new IntVar(store, "y0", 0, 1), new IntVar(store, "y1", 0, 1), new IntVar(store, "y2", 0, 1)
    };
    IntVar counter = new IntVar(store, "c");
    counter.addDom(0, 0);
    counter.addDom(5, 9);

    store.impose(new Count(list, counter, 1));

    assertThat(store.consistency()).isTrue();
    assertThat(counter.singleton(0)).isTrue();
    for (IntVar y : list) {
      assertThat(y.singleton(0)).as("%s", y).isTrue();
    }
  }

  @Test
  void countVarRemovesValuesWhoseCountCannotMatchTheCounter() {
    // Only x1 can equal the value, and the counter is 1, so the value must be x1's value 0. The
    // value variable kept 2, which no variable can take.
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 1);
    IntVar x1 = new IntVar(store, "x1", 0, 0);
    IntVar counter = new IntVar(store, "c", 1, 1);
    IntVar value = new IntVar(store, "y", 0, 0);
    value.addDom(2, 2);

    store.impose(new CountVar(new IntVar[] {x0, x1}, counter, value));

    assertThat(store.consistency()).isTrue();
    assertThat(value.singleton(0)).isTrue();
  }

  @Test
  void countVarRemovesListValuesThatNoValueSupports() {
    // Two variables must equal the value. With x1 = 1 the value 1 occurs three times and the value
    // 0 once, so x1 = 1 has no support.
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 1);
    IntVar x1 = new IntVar(store, "x1", 0, 1);
    IntVar x2 = new IntVar(store, "x2", 2, 2);
    IntVar x3 = new IntVar(store, "x3", 1, 1);
    IntVar x4 = new IntVar(store, "x4", 0, 0);
    IntVar counter = new IntVar(store, "c", 2, 2);
    IntVar value = new IntVar(store, "y", 0, 2);

    store.impose(new CountVar(new IntVar[] {x0, x1, x2, x3, x4}, counter, value));

    assertThat(store.consistency()).isTrue();
    assertThat(x1.singleton(0)).isTrue();
    assertThat(value.dom()).hasToString("{0..1}");
  }

  @Test
  void countVarNarrowsEveryVariableToTheValueItFixes() {
    // Both variables must equal the value. Narrowing the value by x1 leaves only 0, after x0 was
    // already narrowed by the value domain, and x0 must still become 0.
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 2);
    IntVar x1 = new IntVar(store, "x1", 0, 1);
    IntVar counter = new IntVar(store, "c", 2, 2);
    IntVar value = new IntVar(store, "y", 0, 0);
    value.addDom(2, 2);

    store.impose(new CountVar(new IntVar[] {x0, x1}, counter, value));

    assertThat(store.consistency()).isTrue();
    assertThat(x0.singleton(0)).isTrue();
    assertThat(x1.singleton(0)).isTrue();
    assertThat(value.singleton(0)).isTrue();
  }

  /**
   * x mod y = y has no solution, the remainder being below the divisor in absolute value, but the
   * bounds of y and z, read as two variables, moved one value per pass: over ±5·10^8 the
   * consistency did not end.
   */
  @Test
  void modOfItselfFailsAtOnce() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -500_000_000, 500_000_000);
    IntVar y = new IntVar(store, "y", -500_000_000, 500_000_000);
    store.impose(new XmodYeqZ(x, y, y));
    assertThat(assertTimeoutPreemptively(Duration.ofSeconds(5), store::consistency)).isFalse();

    store = new Store();
    x = new IntVar(store, "x", 7, 7);
    y = new IntVar(store, "y", -3, 3);
    store.impose(new XmodYeqZ(x, y, y));
    assertThat(store.consistency()).isFalse();
  }

  /**
   * A list position that holds the value variable itself always equals it, but it counted only once
   * the value was fixed: count([x, y, z], x, k) with k != 1 kept k = 0 and the search took it first
   * and enumerated y and z (a time-out over ±5·10^8). The counter is at least the number of such
   * positions, and when it allows no more, a fixed list variable is not the value. Every solution
   * of small models is kept (counted against the brute force).
   */
  @Test
  void countVarCountsTheValueInTheList() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -500_000_000, 500_000_000);
    IntVar y = new IntVar(store, "y", -500_000_000, 500_000_000);
    IntVar z = new IntVar(store, "z", -500_000_000, 500_000_000);
    IntVar k = new IntVar(store, "k", 0, 3);
    store.impose(new CountVar(new IntVar[] {x, y, x, z}, k, x));
    assertThat(store.consistency()).isTrue();
    assertThat(k.min()).isEqualTo(2);

    store = new Store();
    x = new IntVar(store, "x", 0, 4);
    y = new IntVar(store, "y", 3, 3);
    k = new IntVar(store, "k", 0, 1);
    store.impose(new CountVar(new IntVar[] {x, y}, k, x));
    assertThat(store.consistency()).isTrue();
    assertThat(k.singleton(1)).isTrue();
    assertThat(x.domain.contains(3)).isFalse();

    for (int[] shape : new int[][] {{0, 1, 0}, {0, 1, 2, 0}, {1, 0, 2}, {0, 0, 1}}) {
      store = new Store();
      IntVar[] v = new IntVar[3];
      for (int i = 0; i < 3; i++) {
        v[i] = new IntVar(store, "v" + i, 0, 2);
      }
      IntVar c = new IntVar(store, "c", 0, shape.length);
      IntVar[] list = Arrays.stream(shape).mapToObj(i -> v[i]).toArray(IntVar[]::new);
      store.impose(new CountVar(list, c, v[0]));
      // each assignment of v0, v1, v2 has one count, within 0..length
      long expected = 27;
      IntVar[] all = {v[0], v[1], v[2], c};
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      search.setPrintInfo(false);
      search.labeling(store, new SimpleSelect<>(all, null, new IndomainMin<>()));
      assertThat((long) search.getSolutionListener().solutionsNo())
          .as(Arrays.toString(shape))
          .isEqualTo(expected);
    }
  }

  @Test
  void countKeepsSupportsAndReachesFixpoint() {
    Random random = new Random(17);
    for (int run = 0; run < 2000; run++) {
      Store store = new Store();
      int n = 2 + random.nextInt(3);
      IntVar[] list = new IntVar[n];
      for (int i = 0; i < n; i++) {
        list[i] = randomSubsetVar(store, "x" + i, 0, 4, random);
      }
      boolean aliased = random.nextBoolean();
      IntVar counter =
          aliased ? list[random.nextInt(n)] : randomSubsetVar(store, "c", 0, 4, random);
      int value = random.nextInt(5);
      IntVar[] vars =
          aliased
              ? list
              : Stream.concat(Arrays.stream(list), Stream.of(counter)).toArray(IntVar[]::new);
      int counterIndex = Arrays.asList(vars).indexOf(counter);
      String instance =
          "run " + run + " count(" + value + ", list, " + counter.id() + ") " + domainsOf(vars);
      Count count = new Count(list, counter, value);
      store.impose(count);
      checkSupportsAndFixpointAlongRandomWalk(
          instance,
          store,
          vars,
          vs ->
              bruteForce(
                  vs,
                  a -> IntStream.range(0, n).filter(i -> a[i] == value).count() == a[counterIndex]),
          () -> rerunAtNewLevel(store, count, vars),
          random);
    }
  }

  @Test
  void channelReifWithSharedBooleanReachesFixpoint() {
    // self_referential_quiz: the same b is used for q = 1 and q = 4. Value 4 is not in q, so b
    // becomes 0, but the item for value 1 had already been visited and q kept the value 1.
    Store store = new Store();
    IntVar q = new IntVar(store, "q");
    q.addDom(1, 3);
    q.addDom(5, 5);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar b2 = new IntVar(store, "b2", 0, 1);
    IntVar b3 = new IntVar(store, "b3", 0, 1);

    store.impose(new ChannelReif(q, new IntVar[] {b2, b3, b, b}, new int[] {2, 3, 1, 4}));

    assertThat(store.consistency()).isTrue();
    assertThat(b.singleton(0)).isTrue();
    assertThat(q.dom().toString()).isEqualTo("{2..3, 5}");
  }

  @Test
  void globalCardinalityOverMoreThan64ValuesKeepsSupportsAndReachesFixpoint() {
    // 90 counted values plus the uncounted ones: the bit sets of the value lists span two words
    Random random = new Random(23);
    int[] values = IntStream.range(0, 90).toArray();
    for (int run = 0; run < 300; run++) {
      Store store = new Store();
      IntVar[] x = new IntVar[4];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i);
        for (int k = 0; k < 4; k++) {
          int v = random.nextInt(100);
          x[i].addDom(v, v);
        }
      }
      int[] low = new int[values.length];
      int[] up = new int[values.length];
      for (int a = 0; a < values.length; a++) {
        up[a] = random.nextInt(4) == 0 ? 0 : 1 + random.nextInt(2);
      }
      String instance = "run " + run + " up " + Arrays.toString(up) + " " + domainsOf(x);
      GlobalCardinality gcc = new GlobalCardinality(x, values, low, up);
      store.impose(gcc);
      checkSupportsAndFixpointAlongRandomWalk(
          instance,
          store,
          x,
          vs ->
              bruteForce(
                  vs,
                  t -> {
                    int[] count = new int[100];
                    for (int v : t) {
                      count[v]++;
                    }
                    for (int a = 0; a < values.length; a++) {
                      if (count[a] > up[a]) {
                        return false;
                      }
                    }
                    return true;
                  }),
          () -> rerunAtNewLevel(store, gcc, x),
          random);
    }
  }

  @Test
  void channelReifKeepsSupportsAndReachesFixpoint() {
    Random random = new Random(19);
    for (int run = 0; run < 2000; run++) {
      Store store = new Store();
      IntVar x = randomSubsetVar(store, "x", 0, 5, random);
      int k = 2 + random.nextInt(3);
      IntVar[] pool = new IntVar[1 + random.nextInt(k)];
      for (int i = 0; i < pool.length; i++) {
        pool[i] = new IntVar(store, "b" + i, 0, 1);
      }
      List<Integer> candidates = new ArrayList<>(List.of(0, 1, 2, 3, 4, 5));
      java.util.Collections.shuffle(candidates, random);
      int[] values = new int[k];
      int[] bIndex = new int[k];
      IntVar[] bs = new IntVar[k];
      for (int i = 0; i < k; i++) {
        values[i] = candidates.get(i);
        bIndex[i] = random.nextInt(pool.length);
        bs[i] = pool[bIndex[i]];
      }
      IntVar[] vars = Stream.concat(Stream.of(x), Arrays.stream(pool)).toArray(IntVar[]::new);
      String instance =
          "run "
              + run
              + " values "
              + Arrays.toString(values)
              + " b "
              + Arrays.toString(bIndex)
              + " "
              + domainsOf(vars);
      ChannelReif channel = new ChannelReif(x, bs, values);
      store.impose(channel);
      checkSupportsAndFixpointAlongRandomWalk(
          instance,
          store,
          vars,
          vs ->
              bruteForce(
                  vs,
                  a ->
                      IntStream.range(0, k)
                          .allMatch(i -> (a[1 + bIndex[i]] == 1) == (a[0] == values[i]))),
          () -> rerunAtNewLevel(store, channel, vars),
          random);
    }
  }

  @Test
  void channelImplyWakesForXAfterManyZeroFlagsThatNeedNoWake() {
    // b = 0 never prunes for ChannelImply, so the flag changes are recorded without a wake-up;
    // once more of them were recorded than there are items, a change of x must still wake it
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar b0 = new IntVar(store, "b0", 0, 1);
    IntVar b1 = new IntVar(store, "b1", 0, 1);
    store.impose(new ChannelImply(x, new IntVar[] {b0, b1}, new int[] {0, 1}));
    assertThat(store.consistency()).isTrue();
    for (int round = 0; round < 3; round++) {
      store.setLevel(1);
      b0.domain.in(1, b0, 0, 0);
      assertThat(store.consistency()).isTrue();
      store.removeLevel(1);
      store.setLevel(0);
    }
    store.setLevel(1);
    x.domain.in(1, x, 2, 5);
    assertThat(store.consistency()).isTrue();
    assertThat(b0.singleton(0)).isTrue();
    assertThat(b1.singleton(0)).isTrue();
  }

  @Test
  void channelReifFollowsOnlyTheChangedFlagsAcrossBacktracks() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar[] b = new IntVar[6];
    for (int i = 0; i < 6; i++) {
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    store.impose(new ChannelReif(x, b, new int[] {0, 1, 2, 3, 4, 5}));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    b[2].domain.in(1, b[2], 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(x.domain.contains(2)).isFalse();
    store.setLevel(2);
    b[4].domain.in(2, b[4], 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(x.singleton(4)).isTrue();
    for (int i = 0; i < 6; i++) {
      assertThat(b[i].singleton(i == 4 ? 1 : 0)).as("b%d", i).isTrue();
    }
    store.removeLevel(2);
    store.setLevel(1);
    assertThat(x.domain.contains(4)).isTrue();
    store.setLevel(2);
    b[5].domain.in(2, b[5], 0, 0);
    b[0].domain.in(2, b[0], 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(x.domain.toString()).isEqualTo("{1, 3..4}");
  }

  @Test
  void reachableWithAnOpenRootRemovesNodesNoRootValueReaches() {
    // undirected, root in {0..2, 4}: once node 4 is out, node 3 (only a self-loop) is reached from
    // no root value, but it stayed selectable since no node was selected yet
    Store store = new Store();
    IntVar[] ns = graphBooleans(store, "n", 5);
    IntVar[] es = graphBooleans(store, "e", 5);
    IntVar root = new IntVar(store, "r", 0, 2);
    root.addDom(4, 4);
    store.impose(
        new org.jacop.constraints.graph.Reachable(
            new int[] {3, 0, 1, 1, 4}, new int[] {3, 4, 4, 2, 2}, root, ns, es, false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    ns[4].domain.in(1, ns[4], 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(ns[3].singleton(0)).isTrue();
    assertThat(root.dom().toString()).isEqualTo("{0..2}");
  }

  @Test
  void reachableWithAnOpenRootSelectsWhatEveryRootValueGoesThrough() {
    // undirected, root in {1..3}, node 0 selected: its edges both lead to node 1, so node 1 is on
    // the way to every root value
    Store store = new Store();
    IntVar[] ns = graphBooleans(store, "n", 4);
    IntVar[] es = graphBooleans(store, "e", 5);
    IntVar root = new IntVar(store, "r", 1, 3);
    store.impose(
        new org.jacop.constraints.graph.Reachable(
            new int[] {1, 3, 1, 1, 2}, new int[] {0, 1, 1, 0, 1}, root, ns, es, false));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    ns[0].domain.in(1, ns[0], 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(ns[1].singleton(1)).isTrue();

    // directed, root in {2, 3}: node 0 is selected and its only possible incoming edge is 3 -> 0
    store = new Store();
    ns = graphBooleans(store, "n", 4);
    es = graphBooleans(store, "e", 6);
    root = new IntVar(store, "r", 2, 3);
    store.impose(
        new org.jacop.constraints.graph.Reachable(
            new int[] {1, 0, 3, 3, 2, 2}, new int[] {3, 3, 2, 0, 3, 0}, root, ns, es, true));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    es[5].domain.in(1, es[5], 0, 0);
    ns[0].domain.in(1, ns[0], 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(es[3].singleton(1)).isTrue();
  }

  @Test
  void forestRejectsACompleteAssignmentWithACycle() {
    // a triangle of selected edges; the redundant forest accepted it
    Store store = new Store();
    IntVar[] ns = graphBooleans(store, "n", 3);
    IntVar[] es = graphBooleans(store, "e", 3);
    store.impose(
        new org.jacop.constraints.graph.Forest(ns, es, new int[] {0, 1, 2}, new int[] {1, 2, 0}));
    assertThat(store.consistency()).isTrue();
    for (IntVar v : Stream.concat(Arrays.stream(ns), Arrays.stream(es)).toList()) {
      v.domain.in(store.level, v, 1, 1);
    }
    assertThat(store.consistency()).isFalse();
  }

  private static IntVar[] graphBooleans(Store store, String prefix, int n) {
    IntVar[] vs = new IntVar[n];
    for (int i = 0; i < n; i++) {
      vs[i] = new IntVar(store, prefix + i, 0, 1);
    }
    return vs;
  }

  @Test
  void amongReRunAfterLowerBorderReachesNDoesNotFail() {
    // hakank_among_global: once the lower border reaches n the remaining variables are pruned
    // out of the set and moved behind the new upper border; they are still in the variable queue.
    // A variable at position ub (outside the half-open range [lb, ub)) was not skipped and was
    // moved out a second time, so a re-run failed (or threw ArrayIndexOutOfBoundsException).
    Store store = new Store();
    IntVar[] list = {
      new IntVar(store, "a0", 0, 3),
      new IntVar(store, "a1", 0, 3),
      new IntVar(store, "a2", 0, 3),
      new IntVar(store, "a3", 0, 3)
    };
    IntVar n = new IntVar(store, "n", 2, 2);
    Among among = new Among(list, new IntervalDomain(1, 3), n);
    store.impose(among);
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    list[0].domain.inValue(store.level, list[0], 1);
    list[1].domain.inValue(store.level, list[1], 2);
    assertThat(store.consistency()).isTrue();
    assertThat(list[2].singleton(0)).isTrue();
    assertThat(list[3].singleton(0)).isTrue();

    String propagated = domainsOf(list) + " " + n.dom();
    store.setLevel(store.level + 1);
    among.consistency(store);
    assertThat(domainsOf(list) + " " + n.dom()).isEqualTo(propagated);
  }

  @Test
  void amongKeepsSupportsAndReachesFixpoint() {
    Random random = new Random(23);
    for (int run = 0; run < 2000; run++) {
      Store store = new Store();
      int size = 2 + random.nextInt(3);
      IntVar[] list = new IntVar[size];
      for (int i = 0; i < size; i++) {
        list[i] = randomSubsetVar(store, "x" + i, 0, 4, random);
      }
      int low = random.nextInt(4);
      int high = low + random.nextInt(3);
      IntVar n = randomSubsetVar(store, "n", 0, size, random);
      IntVar[] vars = Stream.concat(Arrays.stream(list), Stream.of(n)).toArray(IntVar[]::new);
      String instance = "run " + run + " kset " + low + ".." + high + " " + domainsOf(vars);
      Among among = new Among(list, new IntervalDomain(low, high), n);
      store.impose(among);
      checkSupportsAndFixpointAlongRandomWalk(
          instance,
          store,
          vars,
          vs ->
              bruteForce(
                  vs,
                  a ->
                      IntStream.range(0, size).filter(i -> a[i] >= low && a[i] <= high).count()
                          == a[size]),
          () -> rerunAtNewLevel(store, among, vars),
          random);
    }
  }

  @Test
  void alldiffBoundsReasoningOnHolesReachesFixpoint() {
    // latin-squares-fd2/07: after x32 = 1 the Hall interval {5..7} lowers x30.max to 4, which lands
    // on the hole and makes x30 = 2. Neither the new bound nor the new singleton was propagated,
    // so x29 kept 2 and x31 kept 2 and 3.
    Store store = new Store();
    IntVar x28 = new IntVar(store, "x28", 6, 6);
    IntVar x31 = new IntVar(store, "x31", 2, 4);
    IntVar x29 = new IntVar(store, "x29", 1, 3);
    IntVar x30 = new IntVar(store, "x30");
    x30.addDom(2, 2);
    x30.addDom(5, 5);
    x30.addDom(7, 7);
    IntVar x32 = new IntVar(store, "x32");
    x32.addDom(1, 1);
    x32.addDom(4, 4);
    IntVar x34 = new IntVar(store, "x34");
    x34.addDom(1, 1);
    x34.addDom(5, 5);
    x34.addDom(7, 7);
    IntVar x33 = new IntVar(store, "x33");
    x33.addDom(5, 5);
    x33.addDom(7, 7);
    store.impose(new Alldiff(new IntVar[] {x28, x31, x29, x30, x32, x34, x33}));
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    x32.domain.inValue(store.level, x32, 1);

    assertThat(store.consistency()).isTrue();
    assertThat(x30.singleton(2)).as("x30 = %s", x30.dom()).isTrue();
    assertThat(x29.singleton(3)).as("x29 = %s", x29.dom()).isTrue();
    assertThat(x31.singleton(4)).as("x31 = %s", x31.dom()).isTrue();
  }

  @Test
  void alldiffKeepsSupportsAndReachesFixpoint() {
    Random random = new Random(29);
    for (int run = 0; run < 2000; run++) {
      Store store = new Store();
      int n = 3 + random.nextInt(3);
      IntVar[] vars = new IntVar[n];
      for (int i = 0; i < n; i++) {
        vars[i] = randomSubsetVar(store, "x" + i, 0, n, random);
      }
      String instance = "run " + run + " " + domainsOf(vars);
      Alldiff alldiff = new Alldiff(vars);
      store.impose(alldiff);
      checkSupportsAndFixpointAlongRandomWalk(
          instance,
          store,
          vars,
          vs -> bruteForce(vs, a -> Arrays.stream(a).distinct().count() == a.length),
          () -> rerunAtNewLevel(store, alldiff, vars),
          random);
    }
  }

  private static String knapsackOnCopies(int[] profits, int[] weights, IntVar[] vars) {
    Store copyStore = new Store();
    IntVar[] copies = new IntVar[vars.length];
    for (int i = 0; i < vars.length; i++) {
      copies[i] = new IntVar(copyStore, vars[i].id());
      copies[i].addDom(vars[i].dom());
    }
    int n = profits.length;
    copyStore.impose(
        new Knapsack(profits, weights, Arrays.copyOf(copies, n), copies[n], copies[n + 1])
            .dynamicProgramming(false));
    return copyStore.consistency() ? domainsOf(copies) : "FAIL";
  }

  private static List<int[]> knapsackSolutions(int[] profits, int[] weights, IntVar[] vars) {
    int n = profits.length;
    List<int[]> solutions = new ArrayList<>();
    for (int[] q : bruteForce(Arrays.copyOf(vars, n), a -> true)) {
      int capacity = 0;
      int profit = 0;
      for (int i = 0; i < n; i++) {
        capacity += weights[i] * q[i];
        profit += profits[i] * q[i];
      }
      if (vars[n].domain.contains(capacity) && vars[n + 1].domain.contains(profit)) {
        int[] solution = Arrays.copyOf(q, n + 2);
        solution[n] = capacity;
        solution[n + 1] = profit;
        solutions.add(solution);
      }
    }
    return solutions;
  }

  @Test
  void knapsackReachesFixpoint() {
    // Raising the minimal profit made the mandatory part raise the used capacity, which allows a
    // stronger capacity bound, but the pass was not repeated and the store does not re-run the
    // constraint for its own changes.
    int[] weights = {15, 11, 10, 15, 11, 11, 14, 6};
    int[] profits = {18, 20, 25, 9, 10, 19, 24, 22};
    Store store = new Store();
    IntVar[] vars = new IntVar[weights.length + 2];
    for (int i = 0; i < weights.length; i++) {
      vars[i] = new IntVar(store, "q" + i, 0, i == 4 ? 3 : 1);
    }
    vars[weights.length] = new IntVar(store, "capacity", 0, 115);
    vars[weights.length + 1] = new IntVar(store, "profit", 0, 167);
    IntVar profit = vars[weights.length + 1];
    store.impose(
        new Knapsack(
                profits, weights, Arrays.copyOf(vars, weights.length), vars[weights.length], profit)
            .dynamicProgramming(false));
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    profit.domain.inMin(store.level, profit, 162);

    assertThat(store.consistency()).isTrue();
    assertThat(knapsackOnCopies(profits, weights, vars)).isEqualTo(domainsOf(vars));
  }

  @Test
  void knapsackKeepsSupportsAndReachesFixpoint() {
    Random random = new Random(31);
    for (int run = 0; run < 2000; run++) {
      Store store = new Store();
      int n = 2 + random.nextInt(5);
      int[] weights = new int[n];
      int[] profits = new int[n];
      IntVar[] vars = new IntVar[n + 2];
      int weightSum = 0;
      int profitSum = 0;
      for (int i = 0; i < n; i++) {
        weights[i] = 1 + random.nextInt(12);
        profits[i] = 1 + random.nextInt(20);
        int max = random.nextBoolean() ? 1 : 1 + random.nextInt(3);
        vars[i] = new IntVar(store, "q" + i, 0, max);
        weightSum += weights[i] * max;
        profitSum += profits[i] * max;
      }
      vars[n] = new IntVar(store, "capacity", 0, weightSum);
      vars[n + 1] = new IntVar(store, "profit", 0, profitSum);
      String instance =
          "run "
              + run
              + " weights "
              + Arrays.toString(weights)
              + " profits "
              + Arrays.toString(profits)
              + " "
              + domainsOf(vars);
      store.impose(
          new Knapsack(profits, weights, Arrays.copyOf(vars, n), vars[n], vars[n + 1])
              .dynamicProgramming(false));
      checkSupportsAndFixpointAlongRandomWalk(
          instance,
          store,
          vars,
          vs -> knapsackSolutions(profits, weights, vs),
          () -> knapsackOnCopies(profits, weights, vars),
          random);
    }
  }

  /**
   * Imposes Knapsack on quantities in lo..hi, capacity in capacityMin..capacityMax and profit in
   * profitMin..profitMax, and checks that propagation keeps every solution.
   */
  private static void assertKnapsackKeepsAllSolutions(
      int[] weights,
      int[] profits,
      int[] lo,
      int[] hi,
      int capacityMin,
      int capacityMax,
      int profitMin,
      int profitMax) {
    int n = weights.length;
    Store store = new Store();
    IntVar[] vars = new IntVar[n + 2];
    for (int i = 0; i < n; i++) {
      vars[i] = new IntVar(store, "q" + i, lo[i], hi[i]);
    }
    vars[n] = new IntVar(store, "capacity", capacityMin, capacityMax);
    vars[n + 1] = new IntVar(store, "profit", profitMin, profitMax);
    List<int[]> solutions = knapsackSolutions(profits, weights, vars);
    assertThat(solutions).isNotEmpty();
    store.impose(new Knapsack(profits, weights, Arrays.copyOf(vars, n), vars[n], vars[n + 1]));
    assertThat(store.consistency()).as(domainsOf(vars)).isTrue();
    for (int[] solution : solutions) {
      for (int i = 0; i < vars.length; i++) {
        assertThat(vars[i].domain.contains(solution[i]))
            .as(domainsOf(vars) + " keeps solution " + Arrays.toString(solution))
            .isTrue();
      }
    }
  }

  @Test
  void knapsackDpKeepsSolutionsWhenAVariableIsRepeated() {
    // A quantity which is also the capacity, the profit or another quantity changed during a pass:
    // the supports of the next quantities were read with its new minimum from tables built with the
    // old one, and solutions were lost (run 192: quantities x0, x1 with weights 0, 1, capacity x2
    // and profit x1).
    Random random = new Random(20261116);
    for (int run = 0; run < 3000; run++) {
      Store store = new Store();
      int n = 1 + random.nextInt(3);
      int[] weights = new int[n];
      int[] profits = new int[n];
      for (int i = 0; i < n; i++) {
        weights[i] = random.nextInt(4);
        profits[i] = random.nextInt(4);
      }
      IntVar[] distinct = new IntVar[n + 2];
      IntVar[] positions = new IntVar[n + 2];
      int count = 0;
      for (int k = 0; k < n + 2; k++) {
        if (count > 0 && random.nextInt(3) == 0) {
          positions[k] = distinct[random.nextInt(count)];
        } else {
          IntVar v = new IntVar(store, "x" + count);
          for (int value = 0; value <= 10; value++) {
            if (random.nextInt(k < n ? 2 : 3) == 0) {
              v.addDom(value, value);
            }
          }
          if (v.getSize() == 0) {
            int low = random.nextInt(3);
            v.addDom(low, low + 1);
          }
          distinct[count++] = v;
          positions[k] = v;
        }
      }
      IntVar[] vars = Arrays.copyOf(distinct, count);
      long expected =
          bruteForce(
                  vars,
                  t -> {
                    long weight = 0;
                    long profit = 0;
                    for (int i = 0; i < n; i++) {
                      int q = t[indexIn(vars, positions[i])];
                      weight += (long) q * weights[i];
                      profit += (long) q * profits[i];
                    }
                    return weight == t[indexIn(vars, positions[n])]
                        && profit == t[indexIn(vars, positions[n + 1])];
                  })
              .size();
      String instance =
          "run "
              + run
              + " weights "
              + Arrays.toString(weights)
              + " profits "
              + Arrays.toString(profits)
              + " scope "
              + Arrays.toString(positions);
      store.impose(
          new KnapsackDP(
              profits, weights, Arrays.copyOf(positions, n), positions[n], positions[n + 1]));
      int found = store.consistency() ? countSolutions(store, vars, random) : 0;
      assertThat(found).as(instance).isEqualTo(expected);
    }
  }

  private static int indexIn(IntVar[] vars, IntVar v) {
    for (int i = 0; i < vars.length; i++) {
      if (vars[i] == v) {
        return i;
      }
    }
    throw new IllegalArgumentException(v.id());
  }

  @Test
  void knapsackKeepsSolutionsWithEquallyEfficientItems() {
    // The search for the weight replaceable by less efficient items stopped at a leaf reached by
    // descending the tree without checking its neighbor, and divided by a zero efficiency loss when
    // the next item was as efficient. Item 0 was wrongly made mandatory.
    int[] ones = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
    assertKnapsackKeepsAllSolutions(
        new int[] {3, 2, 2, 1, 3, 1, 3, 3, 2, 1},
        new int[] {6, 2, 4, 2, 6, 2, 6, 3, 2, 2},
        new int[10],
        ones,
        11,
        11,
        22,
        36);
    // An already fixed item between two equally efficient items hid the second one.
    assertKnapsackKeepsAllSolutions(
        new int[] {3, 2, 5, 5, 1, 1, 1},
        new int[] {6, 2, 5, 10, 2, 2, 2},
        new int[] {0, 1, 0, 0, 0, 0, 0},
        new int[] {1, 1, 1, 1, 1, 0, 1},
        0,
        7,
        12,
        26);
    // The constraint failed although x8 = x9 = x10 = 1 plus any other item is a solution.
    assertKnapsackKeepsAllSolutions(
        new int[] {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
        new int[] {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1},
        new int[] {0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0},
        new int[] {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
        2,
        5,
        6,
        7);
  }

  @Test
  void knapsackHandlesLargeQuantitiesWithoutOverflow() {
    // Sums of weights and profits were kept in int and overflowed, so the constraint failed.
    Store store = new Store();
    IntVar[] q = {
      new IntVar(store, "q0", 0, IntDomain.MAX_INT), new IntVar(store, "q1", 0, IntDomain.MAX_INT)
    };
    IntVar capacity = new IntVar(store, "capacity", 0, 100);
    IntVar profit = new IntVar(store, "profit", 0, IntDomain.MAX_INT);
    store.impose(new Knapsack(new int[] {3, 4}, new int[] {5, 7}, q, capacity, profit));
    assertThat(store.consistency()).isTrue();
    assertThat(q[0].max()).isEqualTo(20);
    assertThat(q[1].max()).isEqualTo(14);

    store = new Store();
    q = new IntVar[3];
    for (int i = 0; i < q.length; i++) {
      q[i] = new IntVar(store, "q" + i, 100, 100);
    }
    capacity = new IntVar(store, "capacity", 0, 500_000_000);
    profit = new IntVar(store, "profit", 0, 500_000_000);
    int[] large = {1_000_000, 1_000_000, 1_000_000};
    store.impose(new Knapsack(large, large, q, capacity, profit));
    assertThat(store.consistency()).isTrue();
    assertThat(capacity.value()).isEqualTo(300_000_000);
    assertThat(profit.value()).isEqualTo(300_000_000);
  }

  @Test
  void knapsackMinimalCapacityAndProfitJumpToTheirFixpoint() {
    // The minimal capacity is raised to the least weight of the minimal profit (the most efficient
    // item first) and the minimal profit to the least profit of the minimal capacity (the least
    // efficient item first). With efficiencies (2^29 - 1) / 2^29 and (2^29 - 3) / 2^29 each
    // rounding up gained one unit, so the two rules raised both minimums by one per pass, about
    // 1.8 * 10^8 passes, and the FlatZinc model ran out of memory. Both minimums now jump to the
    // least fixpoint of the two rules, which has to be exact: the rules stop at the first profit
    // whose rounding
    // reaches an integer weight, and a bound past it may remove a solution. The random instances
    // compare solution counts with a brute force.
    assertTimeoutPreemptively(
        Duration.ofSeconds(20),
        () -> {
          int big = 1 << 29;
          int[] weights0 = {big, big};
          int[] profits0 = {big - 1, big - 3};
          int[] low0 = {1, -2};
          assertThat(countKnapsackSolutions(weights0, profits0, low0, 1, 0))
              .isEqualTo(knapsackBruteForce(weights0, profits0, low0, 1))
              .isEqualTo(2);
          Random random = new Random(20261225);
          for (int run = 0; run < 300; run++) {
            int n = 2 + random.nextInt(2);
            int base = (1 << (26 + random.nextInt(4))) + random.nextInt(1000);
            int[] weights = new int[n];
            int[] profits = new int[n];
            int[] low = new int[n];
            for (int i = 0; i < n; i++) {
              weights[i] = base + random.nextInt(4);
              profits[i] = base - random.nextInt(4);
              low[i] = random.nextInt(7) - 3;
            }
            String instance =
                "run "
                    + run
                    + " weights "
                    + Arrays.toString(weights)
                    + " profits "
                    + Arrays.toString(profits)
                    + " low "
                    + Arrays.toString(low);
            int width = random.nextInt(4);
            long expected = knapsackBruteForce(weights, profits, low, width);
            long found = countKnapsackSolutions(weights, profits, low, width, run);
            assertThat(found).as(instance).isEqualTo(expected);
          }
        });
  }

  /**
   * An equality whose free weights have a gcd that does not divide b minus its fixed terms has no
   * solution, but bounds propagation rounded the bounds by a unit per round towards each other: 2 *
   * x - 2 * y = 1 over -10^9..10^9 took about 2 * 10^9 rounds, and so did the profit row of a
   * knapsack decomposition with the profit fixed to a value the gcd of the profits does not divide.
   * After a few rounds the equality now checks the gcd. Random rows with common factors compare
   * their solution counts with a brute force.
   */
  @Test
  void linearIntEqualityFailsWhenTheGcdOfItsFreeWeightsDoesNotDivideTheRest() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(20),
        () -> {
          Store store = new Store();
          IntVar x = new IntVar(store, "x", -1_000_000_000, 1_000_000_000);
          IntVar y = new IntVar(store, "y", -1_000_000_000, 1_000_000_000);
          store.impose(new LinearInt(new IntVar[] {x, y}, new int[] {2, -2}, "==", 1));
          assertThat(store.consistency()).isFalse();

          // the profit row of a knapsack decomposition, with the profits' gcd 3 and the profit 1
          store = new Store();
          IntVar[] q = {
            new IntVar(store, "q0", 0, 300_000_000),
            new IntVar(store, "q1", 0, 300_000_000),
            new IntVar(store, "z", 1, 1)
          };
          store.impose(new LinearInt(q, new int[] {9, 12, 1}, "==", 2));
          assertThat(store.consistency()).isFalse();

          Random random = new Random(20261225);
          for (int run = 0; run < 300; run++) {
            int n = 2 + random.nextInt(3);
            int g = 1 + random.nextInt(4);
            IntVar[] v = new IntVar[n];
            int[] a = new int[n];
            store = new Store();
            for (int i = 0; i < n; i++) {
              int low = random.nextInt(9) - 4;
              v[i] = new IntVar(store, "v" + i, low, low + random.nextInt(5));
              a[i] = (random.nextInt(7) - 3) * (i == 0 && random.nextBoolean() ? 1 : g);
              a[i] = a[i] == 0 ? g : a[i];
            }
            int b = random.nextInt(21) - 10;
            long expected =
                bruteForce(
                        v,
                        t -> {
                          long sum = 0;
                          for (int i = 0; i < t.length; i++) {
                            sum += (long) a[i] * t[i];
                          }
                          return sum == b;
                        })
                    .size();
            store.impose(new LinearInt(v, a, "==", b));
            long found = store.consistency() ? countSolutions(store, v, random) : 0;
            assertThat(found)
                .as("run " + run + " " + Arrays.toString(a) + " = " + b)
                .isEqualTo(expected);
          }
        });
  }

  /**
   * The profits 9 and 12 of the two quantities that are not fixed have the gcd 3, so the profit
   * minus the profit of the minimal quantities is a multiple of 3. A profit fixed to another value
   * has no solution, but the item bounds (the most profit of an item, its least weight) crept by
   * one per pass across the domains of about 5 * 10^8 values, 20 s for KNear seed 41. Knapsack now
   * rounds the capacity and the profit to the gcd once a call takes several passes. Random
   * instances whose weights and profits share factors compare the solution counts with a brute
   * force.
   */
  @Test
  void knapsackRoundsTheCapacityAndTheProfitToTheGcdOfTheItems() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          for (int profit = 25725925; profit <= 25725930; profit++) {
            Store store = new Store();
            IntVar[] q = {
              new IntVar(store, "x0", 4, 392739522),
              new IntVar(store, "x1", -534727077, 2143837),
              new IntVar(store, "x2", -3, -3)
            };
            IntVar capacity = new IntVar(store, "C", 4268984, 536870909);
            IntVar p = new IntVar(store, "P", profit, profit);
            store.impose(
                new Knapsack(new int[] {9, 12, 5}, new int[] {10, 2, 851}, q, capacity, p));
            // 9 * 4 + 12 * (-534727077) + 5 * (-3) = -6416724903 is 0 modulo 3, so only profits
            // divisible by 3 have solutions
            boolean consistent = store.consistency();
            if (profit % 3 != 0) {
              assertThat(consistent).as("profit " + profit).isFalse();
            }
          }

          Random random = new Random(20261225);
          for (int run = 0; run < 300; run++) {
            int n = 2 + random.nextInt(2);
            int g = 2 + random.nextInt(3);
            int[] weights = new int[n];
            int[] profits = new int[n];
            IntVar[] vars = new IntVar[n + 2];
            Store store = new Store();
            for (int i = 0; i < n; i++) {
              weights[i] = g * (1 + random.nextInt(5));
              profits[i] = (1 + random.nextInt(5)) * (random.nextBoolean() ? g : 1);
              int low = random.nextInt(7) - 3;
              vars[i] = new IntVar(store, "q" + i, low, low + random.nextInt(4));
            }
            vars[n] = new IntVar(store, "C", -40 + random.nextInt(40), random.nextInt(40));
            vars[n + 1] = new IntVar(store, "P", -40 + random.nextInt(40), random.nextInt(40));
            long expected =
                bruteForce(
                        Arrays.copyOf(vars, n),
                        t -> {
                          long c = 0;
                          long pr = 0;
                          for (int i = 0; i < n; i++) {
                            c += (long) weights[i] * t[i];
                            pr += (long) profits[i] * t[i];
                          }
                          return vars[n].domain.contains((int) c)
                              && vars[n + 1].domain.contains((int) pr);
                        })
                    .size();
            store.impose(
                new Knapsack(profits, weights, Arrays.copyOf(vars, n), vars[n], vars[n + 1]));
            long found = store.consistency() ? countSolutions(store, vars, random) : 0;
            assertThat(found)
                .as("run " + run + " " + Arrays.toString(weights) + " " + Arrays.toString(profits))
                .isEqualTo(expected);
          }
        });
  }

  /**
   * A knapsack and a row over both of its sums, here an objective profit - capacity with a bound,
   * narrowed each other in turns: the relaxation's profit of the maximal capacity is about the
   * capacity plus 7, the row wants the profit 9 above the capacity, so each turn lowered the
   * maximal capacity by 2 (and raised its minimum by 1), about 3 * 10^7 turns, and the FlatZinc
   * model ran out of memory under LCG. KnapsackRowBounds cuts the polygon of the relaxation by the
   * rows and fails at once. Random instances with items of nearly equal efficiency compare the
   * solution counts with a brute force, with and without the knapsack and the rows, and every
   * solution must survive KnapsackRowBounds alone when some of its variables are fixed.
   */
  @Test
  void knapsackRowBoundsCutTheRelaxationByTheRowsOverBothSums() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(20),
        () -> {
          int[] weights = {134217823, 134217820, 134217822, 134217821};
          int[] profits = {134217820, 134217819, 134217819, 134217819};
          Store store = new Store();
          IntVar[] q = {
            new IntVar(store, "x0", -3, 2),
            new IntVar(store, "x1", -1, 0),
            new IntVar(store, "x2", -1, 0),
            new IntVar(store, "x3", 1, 2)
          };
          q[3].addDom(4, 6);
          IntVar w = new IntVar(store, "w", -322357812, -220443694);
          IntVar p = new IntVar(store, "p", -536870910, 406080000);
          IntVar objective = new IntVar(store, "obj", 9, 536870909);
          store.impose(new Knapsack(profits, weights, q, w, p));
          store.impose(new LinearInt(new IntVar[] {w, p}, new int[] {-1, 1}, "<=", 18));
          store.impose(
              new LinearInt(new IntVar[] {w, p, objective}, new int[] {-1, 1, -1}, "==", 0));
          store.impose(
              new KnapsackRowBounds(
                  profits,
                  weights,
                  q,
                  w,
                  p,
                  new KnapsackRowBounds.Row[] {
                    new KnapsackRowBounds.Row(-1, 1, new IntVar[0], new int[0], false, 18),
                    new KnapsackRowBounds.Row(
                        -1, 1, new IntVar[] {objective}, new int[] {-1}, true, 0)
                  }));
          assertThat(store.consistency()).isFalse();

          Random random = new Random(20261225);
          for (int run = 0; run < 400; run++) {
            checkKnapsackRowBounds(random, run);
          }
        });
  }

  private static void checkKnapsackRowBounds(Random random, int run) {
    int n = 1 + random.nextInt(3);
    int base = (1 << (10 + random.nextInt(16))) + random.nextInt(100);
    boolean near = random.nextBoolean();
    int[] weights = new int[n];
    int[] profits = new int[n];
    int[] low = new int[n + 1];
    int[] width = new int[n + 1];
    for (int i = 0; i < n; i++) {
      weights[i] = near ? base + random.nextInt(7) : 1 + random.nextInt(20);
      profits[i] = near ? base + random.nextInt(7) : 1 + random.nextInt(20);
    }
    for (int i = 0; i <= n; i++) {
      low[i] = random.nextInt(7) - 3;
      width[i] = random.nextInt(4);
    }
    // rows capacityCoefficient * w + profitCoefficient * p + otherCoefficient * o (<= or =) rhs
    int rowCount = 1 + random.nextInt(2);
    int[][] rows = new int[rowCount][];
    for (int k = 0; k < rowCount; k++) {
      int a = random.nextBoolean() ? 1 : -1;
      int b = random.nextBoolean() ? -a : random.nextInt(5) - 2;
      rows[k] =
          new int[] {
            a, b == 0 ? 1 : b, random.nextInt(5) - 2, random.nextInt(3), random.nextInt(41) - 20
          };
    }
    long[] sums = knapsackRowSums(weights, profits, low, width);
    long wLow = sums[0] + (sums[1] - sums[0]) / 4 - random.nextInt(3);
    long wHigh = sums[1] - (sums[1] - sums[0]) / 4 + random.nextInt(3);
    long pLow = sums[2] + (sums[3] - sums[2]) / 4 - random.nextInt(3);
    long pHigh = sums[3] - (sums[3] - sums[2]) / 4 + random.nextInt(3);
    List<int[]> solutions = new ArrayList<>();
    int[] value = low.clone();
    while (true) {
      long cw = 0;
      long cp = 0;
      for (int i = 0; i < n; i++) {
        cw += (long) weights[i] * value[i];
        cp += (long) profits[i] * value[i];
      }
      if (cw >= wLow
          && cw <= wHigh
          && cp >= pLow
          && cp <= pHigh
          && knapsackRowsHold(rows, cw, cp, value[n])) {
        int[] solution = Arrays.copyOf(value, n + 3);
        solution[n + 1] = (int) cw;
        solution[n + 2] = (int) cp;
        solutions.add(solution);
      }
      int i = 0;
      while (i <= n && value[i] == low[i] + width[i]) {
        value[i] = low[i];
        i++;
      }
      if (i > n) {
        break;
      }
      value[i]++;
    }
    String instance =
        "run "
            + run
            + " weights "
            + Arrays.toString(weights)
            + " profits "
            + Arrays.toString(profits)
            + " low "
            + Arrays.toString(low)
            + " width "
            + Arrays.toString(width)
            + " rows "
            + Arrays.deepToString(rows)
            + " w "
            + wLow
            + ".."
            + wHigh
            + " p "
            + pLow
            + ".."
            + pHigh;
    for (int mode = 0; mode < 2; mode++) {
      Store store = new Store();
      IntVar[] vars = new IntVar[n + 3];
      for (int i = 0; i <= n; i++) {
        vars[i] = new IntVar(store, "v" + i, low[i], low[i] + width[i]);
      }
      IntVar w = new IntVar(store, "w", (int) wLow, (int) wHigh);
      IntVar p = new IntVar(store, "p", (int) pLow, (int) pHigh);
      vars[n + 1] = w;
      vars[n + 2] = p;
      IntVar[] q = Arrays.copyOf(vars, n);
      KnapsackRowBounds.Row[] cut = new KnapsackRowBounds.Row[rowCount];
      for (int k = 0; k < rowCount; k++) {
        int[] r = rows[k];
        cut[k] =
            new KnapsackRowBounds.Row(
                r[0], r[1], new IntVar[] {vars[n]}, new int[] {r[2]}, r[3] == 0, r[4]);
        if (mode == 0) {
          store.impose(
              new LinearInt(
                  new IntVar[] {w, p, vars[n]},
                  new int[] {r[0], r[1], r[2]},
                  r[3] == 0 ? "==" : "<=",
                  r[4]));
        }
      }
      if (mode == 0) {
        store.impose(new Knapsack(profits, weights, q, w, p));
      }
      store.impose(new KnapsackRowBounds(profits, weights, q, w, p, cut));
      if (mode == 0) {
        long found = store.consistency() ? countSolutions(store, vars, random) : 0;
        assertThat(found).as(instance).isEqualTo(solutions.size());
      } else {
        for (int[] solution : solutions) {
          assertThat(survivesPartly(store, vars, solution, random)).as(instance).isTrue();
        }
      }
    }
  }

  // the least and the largest capacity and profit of the quantities
  private static long[] knapsackRowSums(int[] weights, int[] profits, int[] low, int[] width) {
    long[] sums = new long[4];
    for (int i = 0; i < weights.length; i++) {
      sums[0] += (long) weights[i] * low[i];
      sums[1] += (long) weights[i] * (low[i] + width[i]);
      sums[2] += (long) profits[i] * low[i];
      sums[3] += (long) profits[i] * (low[i] + width[i]);
    }
    return sums;
  }

  private static boolean knapsackRowsHold(int[][] rows, long w, long p, int other) {
    for (int[] r : rows) {
      long sum = r[0] * w + r[1] * p + (long) r[2] * other;
      if (r[3] == 0 ? sum != r[4] : sum > r[4]) {
        return false;
      }
    }
    return true;
  }

  // fixes a random part of the solution (all of it once in four) and propagates
  private static boolean survivesPartly(Store store, IntVar[] vars, int[] solution, Random random) {
    boolean all = random.nextInt(4) == 0;
    store.setLevel(store.level + 1);
    try {
      for (int v = 0; v < vars.length; v++) {
        if (all || random.nextBoolean()) {
          vars[v].domain.in(store.level, vars[v], solution[v], solution[v]);
        }
      }
      return store.consistency();
    } catch (FailException e) {
      return false;
    } finally {
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
    }
  }

  // the capacity and the profit range over -536870910..536870909, so their minimums start far below
  // the weight and the profit that the quantities reach
  private static final int CREEP_LOW = -536870910;
  private static final int CREEP_HIGH = 536870909;

  /**
   * Counts the solutions of Knapsack with quantities in low[i]..low[i] + width and the capacity and
   * the profit in CREEP_LOW..CREEP_HIGH, labelled in a random order of values from the seed.
   */
  private static long countKnapsackSolutions(
      int[] weights, int[] profits, int[] low, int width, int seed) {
    int n = weights.length;
    Store store = new Store();
    IntVar[] vars = new IntVar[n + 2];
    for (int i = 0; i < n; i++) {
      vars[i] = new IntVar(store, "q" + i, low[i], low[i] + width);
    }
    vars[n] = new IntVar(store, "capacity", CREEP_LOW, CREEP_HIGH);
    vars[n + 1] = new IntVar(store, "profit", CREEP_LOW, CREEP_HIGH);
    store.impose(new Knapsack(profits, weights, Arrays.copyOf(vars, n), vars[n], vars[n + 1]));
    if (!store.consistency()) {
      return 0;
    }
    return countSolutions(store, vars, new Random(seed));
  }

  private static long knapsackBruteForce(int[] weights, int[] profits, int[] low, int width) {
    int n = weights.length;
    long count = 0;
    int[] q = low.clone();
    while (true) {
      long weight = 0;
      long profit = 0;
      for (int i = 0; i < n; i++) {
        weight += (long) weights[i] * q[i];
        profit += (long) profits[i] * q[i];
      }
      if (weight >= CREEP_LOW
          && weight <= CREEP_HIGH
          && profit >= CREEP_LOW
          && profit <= CREEP_HIGH) {
        count++;
      }
      int i = 0;
      while (i < n && q[i] == low[i] + width) {
        q[i] = low[i];
        i++;
      }
      if (i == n) {
        return count;
      }
      q[i]++;
    }
  }

  // Knapsack slices each quantity at its minimum, so with x2 from about -5 * 10^8 the relaxation's
  // profit was about 2^31 while the profit slack was 66.67; the safety margin was relative to the
  // slack alone, the replaceable weight 50 came out as 49.99999 and was rounded down, and x2 = -30
  // (x1 = 40, w = -10, p = 0) was lost: the FlatZinc minimum of x2 came out as -29
  @Test
  void knapsackKeepsSolutionsOfQuantitiesFromAFarNegativeMinimum() {
    Random random = new Random(20261225);
    for (int run = 0; run < 200; run++) {
      int low =
          switch (run) {
            case 0 -> IntDomain.MIN_INT;
            case 1 -> IntDomain.MIN_INT + 1;
            default -> -1 - random.nextInt(-IntDomain.MIN_INT);
          };
      boolean dynamicProgramming = run % 2 == 1;
      Store store = new Store();
      IntVar w = new IntVar(store, "w", -40, 40);
      IntVar p = new IntVar(store, "p", 0, 9);
      IntVar x1 = new IntVar(store, "x1", -40, 40);
      IntVar x2 = new IntVar(store, "x2", low, 100);
      store.impose(
          Knapsack.builder()
              .profits(new int[] {3, 4})
              .weights(new int[] {2, 3})
              .quantity(new IntVar[] {x1, x2})
              .knapsackCapacity(w)
              .knapsackProfit(p)
              .build()
              .dynamicProgramming(dynamicProgramming));
      // 3 * x2 = w - 2 * x1 puts x2 within -40..40, so the brute force needs no larger box
      int expected = 0;
      for (int a = -40; a <= 40; a++) {
        for (int b = Math.max(low, -40); b <= 40; b++) {
          int weight = 2 * a + 3 * b;
          int profit = 3 * a + 4 * b;
          if (weight >= -40 && weight <= 40 && profit >= 0 && profit <= 9) {
            expected++;
          }
        }
      }
      String instance = "x2 from " + low + (dynamicProgramming ? " with" : " without") + " DP";
      assertThat(store.consistency()).as(instance).isTrue();
      assertThat(x2.min()).as(instance).isEqualTo(-30);
      assertThat(countAllSolutions(store, new IntVar[] {x1, x2})).as(instance).isEqualTo(expected);
    }
  }

  // The tree multiplied a weight of about 5 * 10^13 by a profit of about 7 * 10^5 in long before
  // dividing in floating point; the product passed 2^63, wrapped around, and Knapsack failed at the
  // root although x0 = -5, x1 = -10 (w = -3607435, p = -9209595) is a solution
  @Test
  void knapsackKeepsSolutionsWhoseWeightTimesProfitPassesALong() {
    int[] weights = {334883, 193302};
    int[] profits = {701511, 570204};
    for (int k : new int[] {0, 100_000, 3_000_000}) {
      for (boolean dynamicProgramming : new boolean[] {false, true}) {
        Store store = new Store();
        IntVar x0 = new IntVar(store, "x0", IntDomain.MIN_INT, -4);
        IntVar x1 = new IntVar(store, "x1", IntDomain.MIN_INT, 367_700_014);
        IntVar w = new IntVar(store, "w", -3_607_435 - k, -3_607_434);
        IntVar p = new IntVar(store, "p", -9_209_596, -9_209_595 + k);
        store.impose(
            Knapsack.builder()
                .profits(profits)
                .weights(weights)
                .quantity(new IntVar[] {x0, x1})
                .knapsackCapacity(w)
                .knapsackProfit(p)
                .build()
                .dynamicProgramming(dynamicProgramming));
        // by Cramer's rule |x0| <= (|w| * 570204 + |p| * 193302) / 55350488070 < 200
        int expected = knapsackSolutionsOfTwoItems(weights, profits, -200, -4, w, p);
        String instance = "k = " + k + (dynamicProgramming ? " with" : " without") + " DP";
        assertThat(expected).as(instance).isPositive();
        assertThat(store.consistency()).as(instance).isTrue();
        assertThat(countAllSolutions(store, new IntVar[] {x0, x1}))
            .as(instance)
            .isEqualTo(expected);
      }
    }
  }

  // the solutions of w = weights * x, p = profits * x with x0 in from..to and x1 free
  private static int knapsackSolutionsOfTwoItems(
      int[] weights, int[] profits, long from, long to, IntVar w, IntVar p) {
    int solutions = 0;
    for (long a = from; a <= to; a++) {
      long low = Math.ceilDiv(w.min() - weights[0] * a, weights[1]);
      long high = Math.floorDiv(w.max() - weights[0] * a, weights[1]);
      for (long b = low; b <= high; b++) {
        long profit = profits[0] * a + profits[1] * b;
        if (profit >= p.min() && profit <= p.max()) {
          solutions++;
        }
      }
    }
    return solutions;
  }

  // The sums of the tree are longs: weights or profits times quantities whose sum could pass 2^63
  // are rejected (FlatZinc then posts the linear sums), one below the limit is accepted
  @Test
  void knapsackRejectsWeightsTimesQuantitiesBeyondALong() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, IntDomain.MIN_INT, IntDomain.MAX_INT);
    }
    IntVar w = new IntVar(store, "w", IntDomain.MIN_INT, IntDomain.MAX_INT);
    IntVar p = new IntVar(store, "p", IntDomain.MIN_INT, IntDomain.MAX_INT);
    int big = 1 << 30;
    assertThatThrownBy(
            () -> new Knapsack(new int[] {1, 1, 1, 1}, new int[] {big, big, big, big}, x, w, p))
        .isInstanceOf(IllegalArgumentException.class);
    Knapsack accepted = new Knapsack(new int[] {1, 1, 1, 1}, new int[] {big, 1, 1, 1}, x, w, p);
    store.impose(accepted);
    assertThat(store.consistency()).isTrue();
  }

  @Test
  void knapsackUpdatesItemsChangedAfterBacktrack() {
    // The position up to which the changed items of a level were applied to the tree was shared
    // by all levels. After backtracking from a level with more changes, items changed again at the
    // lower level were skipped, so the tree kept their old minimal quantities.
    // Sixteen items, so that a few changes are applied incrementally instead of by recomputing.
    Store store = new Store();
    IntVar[] q = new IntVar[16];
    int[] weights = new int[q.length];
    int[] profits = new int[q.length];
    for (int i = 0; i < q.length; i++) {
      q[i] = new IntVar(store, "q" + i, 0, 2);
      weights[i] = i + 1;
      profits[i] = q.length - i;
    }
    IntVar capacity = new IntVar(store, "capacity", 0, 1000);
    IntVar profit = new IntVar(store, "profit", 0, 1000);
    store.impose(new Knapsack(profits, weights, q, capacity, profit));
    assertThat(store.consistency()).isTrue();

    store.setLevel(1);
    q[0].domain.in(store.level, q[0], 1, 2);
    assertThat(store.consistency()).isTrue();

    store.setLevel(2);
    for (int i = 1; i < 4; i++) {
      q[i].domain.in(store.level, q[i], 1, 2);
    }
    assertThat(store.consistency()).isTrue();
    store.removeLevel(2);
    store.setLevel(1);

    q[1].domain.in(store.level, q[1], 2, 2);
    q[2].domain.in(store.level, q[2], 2, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(capacity.min()).isEqualTo(1 + 2 * 2 + 2 * 3);
    assertThat(profit.min()).isEqualTo(16 + 2 * 15 + 2 * 14);
  }

  @Test
  void knapsackSortsManyEquallyEfficientItems() {
    // The item comparator returned 1 for two items with the same weight and profit in both
    // directions, so sorting 32 or more items threw "Comparison method violates its general
    // contract".
    int[] profits = {
      3, 2, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1
    };
    int[] weights = new int[profits.length];
    Arrays.fill(weights, 1);
    Store store = new Store();
    IntVar[] q = new IntVar[profits.length];
    for (int i = 0; i < q.length; i++) {
      q[i] = new IntVar(store, "q" + i, 0, 1);
    }
    IntVar capacity = new IntVar(store, "capacity", 0, 22);
    IntVar profit = new IntVar(store, "profit", 0, 43);
    store.impose(new Knapsack(profits, weights, q, capacity, profit));
    assertThat(store.consistency()).isTrue();
    // The 22 most profitable items give 2 * 3 + 7 * 2 + 13 * 1 = 33.
    assertThat(profit.max()).isEqualTo(33);
  }

  /**
   * The maximal profit of the linear relaxation (Dantzig bound) when item skip is left out, the
   * other quantities lie in their bounds and the weight is at most capacity; minus infinity if the
   * minimal quantities exceed the capacity.
   */
  private static double knapsackRelaxation(
      int[] weights, int[] profits, IntVar[] vars, int skip, double capacity) {
    double profit = 0;
    List<Integer> order = new ArrayList<>();
    for (int i = 0; i < weights.length; i++) {
      if (i != skip) {
        capacity -= (double) vars[i].min() * weights[i];
        profit += (double) vars[i].min() * profits[i];
        order.add(i);
      }
    }
    if (capacity < -1e-9) {
      return Double.NEGATIVE_INFINITY;
    }
    order.sort(
        (a, b) -> Long.compare((long) profits[b] * weights[a], (long) profits[a] * weights[b]));
    for (int i : order) {
      double take = Math.min(vars[i].max() - vars[i].min(), capacity / weights[i]);
      profit += take * profits[i];
      capacity -= take * weights[i];
    }
    return profit;
  }

  @Test
  void knapsackReachesRelaxationConsistencyAndDominatesLinearDecomposition() {
    // Every bound of a quantity must have a support in the linear relaxation (capacity at most its
    // maximum, profit at least its minimum), as in Fahle and Sellmann or Katriel et al., including
    // the critical item. The pruning must also include what the two linear equalities give.
    Random random = new Random(7);
    for (int run = 0; run < 3000; run++) {
      int n = 1 + random.nextInt(8);
      int[] weights = new int[n];
      int[] profits = new int[n];
      Store store = new Store();
      IntVar[] vars = new IntVar[n + 2];
      int weightSum = 0;
      int profitSum = 0;
      for (int i = 0; i < n; i++) {
        weights[i] = 1 + random.nextInt(10);
        profits[i] = random.nextBoolean() ? weights[i] : 1 + random.nextInt(10);
        int min = random.nextInt(4) == 0 ? 1 : 0;
        int max = min + random.nextInt(3);
        vars[i] = new IntVar(store, "q" + i, min, max);
        weightSum += weights[i] * max;
        profitSum += profits[i] * max;
      }
      int capacityMin = random.nextInt(weightSum / 3 + 1);
      int capacityMax = Math.max(capacityMin, random.nextInt(weightSum + 1));
      int profitMin = random.nextInt(profitSum + 1);
      vars[n] = new IntVar(store, "capacity", capacityMin, capacityMax);
      vars[n + 1] =
          new IntVar(store, "profit", profitMin, profitMin + random.nextInt(profitSum + 2));
      String instance =
          "run "
              + run
              + " weights "
              + Arrays.toString(weights)
              + " profits "
              + Arrays.toString(profits)
              + " "
              + domainsOf(vars);
      store.impose(
          new Knapsack(profits, weights, Arrays.copyOf(vars, n), vars[n], vars[n + 1])
              .dynamicProgramming(false));
      if (!store.consistency()) {
        continue;
      }
      String state = instance + " -> " + domainsOf(vars);
      for (int i = 0; i < n; i++) {
        for (int bound : new int[] {vars[i].min(), vars[i].max()}) {
          double best =
              (double) bound * profits[i]
                  + knapsackRelaxation(
                      weights, profits, vars, i, vars[n].max() - (double) bound * weights[i]);
          assertThat(best)
              .as(state + " q" + i + " = " + bound)
              .isGreaterThan(vars[n + 1].min() - 1e-6);
        }
      }
      Store linearStore = new Store();
      IntVar[] copies = new IntVar[n + 2];
      for (int i = 0; i < copies.length; i++) {
        copies[i] = new IntVar(linearStore, vars[i].id(), vars[i].dom().cloneLight());
      }
      IntVar[] weighted = Arrays.copyOf(copies, n + 1);
      int[] coefficients = Arrays.copyOf(weights, n + 1);
      coefficients[n] = -1;
      linearStore.impose(new LinearInt(weighted, coefficients, "==", 0));
      weighted = weighted.clone();
      weighted[n] = copies[n + 1];
      coefficients = Arrays.copyOf(profits, n + 1);
      coefficients[n] = -1;
      linearStore.impose(new LinearInt(weighted, coefficients, "==", 0));
      assertThat(linearStore.consistency()).as(state).isTrue();
      assertThat(domainsOf(copies)).as(state).isEqualTo(domainsOf(vars));
    }
  }

  @Test
  void knapsackDpReachesDomainConsistency() {
    // With a maximal profit that does not restrict, the dynamic program keeps exactly the values of
    // the quantities and of the capacity that belong to a solution, and the exact profit bounds.
    Random random = new Random(11);
    for (int run = 0; run < 1500; run++) {
      int n = 1 + random.nextInt(6);
      int[] weights = new int[n];
      int[] profits = new int[n];
      Store store = new Store();
      IntVar[] vars = new IntVar[n + 2];
      int weightSum = 0;
      int profitSum = 0;
      for (int i = 0; i < n; i++) {
        weights[i] = 1 + random.nextInt(8);
        profits[i] = random.nextInt(9);
        vars[i] = randomSubsetVar(store, "q" + i, random.nextInt(2), 3, random);
        weightSum += weights[i] * vars[i].max();
        profitSum += profits[i] * vars[i].max();
      }
      vars[n] = randomSubsetVar(store, "capacity", 0, weightSum, random);
      vars[n + 1] = new IntVar(store, "profit", random.nextInt(profitSum + 1), profitSum);
      String instance =
          "run "
              + run
              + " weights "
              + Arrays.toString(weights)
              + " profits "
              + Arrays.toString(profits)
              + " "
              + domainsOf(vars);
      List<int[]> solutions = knapsackSolutions(profits, weights, vars);
      store.impose(
          new KnapsackDP(profits, weights, Arrays.copyOf(vars, n), vars[n], vars[n + 1])
              .adaptive(false));
      boolean consistent = store.consistency();
      assertThat(consistent).as(instance).isEqualTo(!solutions.isEmpty());
      if (!consistent) {
        continue;
      }
      for (int i = 0; i <= n; i++) {
        int k = i;
        int[] supported = solutions.stream().mapToInt(a -> a[k]).distinct().sorted().toArray();
        assertThat(valuesOf(vars[i]))
            .as(instance + " " + domainsOf(vars))
            .containsExactly(supported);
      }
      int profitMin = solutions.stream().mapToInt(a -> a[n + 1]).min().getAsInt();
      int profitMax = solutions.stream().mapToInt(a -> a[n + 1]).max().getAsInt();
      assertThat(vars[n + 1].max()).as(instance).isEqualTo(profitMax);
      assertThat(vars[n + 1].min()).as(instance).isLessThanOrEqualTo(profitMin);
    }
  }

  @Test
  void knapsackDpKeepsSupportsAndReachesFixpoint() {
    Random random = new Random(13);
    for (int run = 0; run < 1500; run++) {
      Store store = new Store();
      int n = 2 + random.nextInt(4);
      int[] weights = new int[n];
      int[] profits = new int[n];
      IntVar[] vars = new IntVar[n + 2];
      int weightSum = 0;
      int profitSum = 0;
      for (int i = 0; i < n; i++) {
        weights[i] = random.nextInt(10);
        profits[i] = random.nextInt(12);
        vars[i] = randomSubsetVar(store, "q" + i, 0, 1 + random.nextInt(3), random);
        weightSum += weights[i] * vars[i].max();
        profitSum += profits[i] * vars[i].max();
      }
      vars[n] = randomSubsetVar(store, "capacity", 0, weightSum, random);
      vars[n + 1] = randomSubsetVar(store, "profit", 0, profitSum, random);
      String instance =
          "run "
              + run
              + " weights "
              + Arrays.toString(weights)
              + " profits "
              + Arrays.toString(profits)
              + " "
              + domainsOf(vars);
      store.impose(
          new KnapsackDP(profits, weights, Arrays.copyOf(vars, n), vars[n], vars[n + 1])
              .adaptive(false));
      checkSupportsAndFixpointAlongRandomWalk(
          instance,
          store,
          vars,
          vs -> knapsackSolutions(profits, weights, vs),
          () -> {
            Store copyStore = new Store();
            IntVar[] copies = new IntVar[vars.length];
            for (int i = 0; i < vars.length; i++) {
              copies[i] = new IntVar(copyStore, vars[i].id());
              copies[i].addDom(vars[i].dom());
            }
            copyStore.impose(
                new KnapsackDP(profits, weights, Arrays.copyOf(copies, n), copies[n], copies[n + 1])
                    .adaptive(false));
            return copyStore.consistency() ? domainsOf(copies) : "FAIL";
          },
          random);
    }
  }

  @Test
  void knapsackDpAdaptiveFindsAllSolutions() {
    // The adaptive mode skips calls, so it is checked through search: alone and inside Knapsack it
    // must find exactly the solutions of the brute force.
    Random random = new Random(17);
    for (int run = 0; run < 300; run++) {
      int n = 2 + random.nextInt(5);
      int[] weights = new int[n];
      int[] profits = new int[n];
      int[] maxima = new int[n];
      int weightSum = 0;
      int profitSum = 0;
      for (int i = 0; i < n; i++) {
        weights[i] = random.nextInt(8);
        profits[i] = random.nextInt(9);
        maxima[i] = 1 + random.nextInt(2);
        weightSum += weights[i] * maxima[i];
        profitSum += profits[i] * maxima[i];
      }
      int capacityMin = random.nextInt(weightSum / 2 + 1);
      int profitMin = random.nextInt(profitSum / 2 + 1);
      long expected = -1;
      for (boolean withKnapsack : new boolean[] {false, true}) {
        Store store = new Store();
        IntVar[] vars = new IntVar[n + 2];
        for (int i = 0; i < n; i++) {
          vars[i] = new IntVar(store, "q" + i, 0, maxima[i]);
        }
        vars[n] = new IntVar(store, "capacity", capacityMin, weightSum);
        vars[n + 1] = new IntVar(store, "profit", profitMin, profitSum);
        if (expected < 0) {
          expected = knapsackSolutions(profits, weights, vars).size();
        }
        IntVar[] q = Arrays.copyOf(vars, n);
        if (withKnapsack
            && Arrays.stream(weights).allMatch(w -> w > 0)
            && Arrays.stream(profits).allMatch(p -> p > 0)) {
          store.impose(new Knapsack(profits, weights, q, vars[n], vars[n + 1]));
        } else {
          store.impose(new KnapsackDP(profits, weights, q, vars[n], vars[n + 1]));
        }
        long found = 0;
        if (store.consistency()) {
          DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
          search.getSolutionListener().searchAll(true);
          search.getSolutionListener().recordSolutions(false);
          search.setPrintInfo(false);
          search.labeling(store, new SimpleSelect<>(vars, null, new IndomainMin<>()));
          found = search.getSolutionListener().solutionsNo();
        }
        assertThat(found)
            .as(
                "run %d weights %s profits %s",
                run, Arrays.toString(weights), Arrays.toString(profits))
            .isEqualTo(expected);
      }
    }
  }

  @Test
  void knapsackDpSkipsAboveLimit() {
    Store store = new Store();
    IntVar[] q = {new IntVar(store, "q0", 0, 10), new IntVar(store, "q1", 0, 10)};
    IntVar capacity = new IntVar(store, "capacity", 0, 1000);
    IntVar profit = new IntVar(store, "profit", 0, 1000);
    store.impose(new KnapsackDP(new int[] {3, 5}, new int[] {7, 11}, q, capacity, profit, 10));
    assertThat(store.consistency()).isTrue();
    assertThat(capacity.max()).isEqualTo(1000);
    assertThat(q[0].max()).isEqualTo(10);
  }

  private static IntVar randomSubsetVar(Store store, String name, int min, int max, Random random) {
    IntVar v = new IntVar(store, name);
    for (int i = min; i <= max; i++) {
      if (random.nextInt(3) > 0) {
        v.addDom(i, i);
      }
    }
    if (v.domain.isEmpty()) {
      v.addDom(min, min);
    }
    return v;
  }

  private static int[] valuesOf(IntVar v) {
    int[] values = new int[v.getSize()];
    int i = 0;
    for (ValueEnumeration e = v.domain.valueEnumeration(); e.hasMoreElements(); ) {
      values[i++] = e.nextElement();
    }
    return values;
  }

  @Test
  void testExtensionalConflictVA() {

    Store store = new Store();

    int xLength = 2;
    int xSize = 2;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);

    int[][] tuples = new int[][] {{0, 0}, {1, 1}};
    ExtensionalConflictVa extensionalConflictVA = new ExtensionalConflictVa(x, tuples);

    store.impose(extensionalConflictVA);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(xSize * xSize - 2);
  }

  @Test
  void testIfThenBool() {

    Store store = new Store();

    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar b = new IntVar(store, "b", 0, 1);

    IfThenBool ifThenBool = new IfThenBool(x, y, b);

    store.impose(ifThenBool);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, new IntVar[] {x, y, b});

    assertThat(noOfSolutions).isEqualTo(4);
  }

  @Test
  void testXor() {

    Store store = new Store();

    IntVar x = new IntVar(store, "x", 0, 4);
    IntVar y = new IntVar(store, "y", 1, 2);
    IntVar b = new IntVar(store, "b", 0, 1);

    PrimitiveConstraint c = new XeqY(x, y);
    Xor xor = new Xor(c, b);

    store.impose(xor);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, new IntVar[] {x, y, b});

    assertThat(noOfSolutions).isEqualTo(10);
  }

  @Test
  void testXexpYeqZ() {

    Store store = new Store();

    IntVar x = new IntVar(store, "x", 0, 4);
    IntVar y = new IntVar(store, "y", 1, 2);
    IntVar z = new IntVar(store, "z", 0, 16);

    XexpYeqZ xexpYeqZ = new XexpYeqZ(x, y, z);

    store.impose(xexpYeqZ);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, new IntVar[] {x, y, z});

    assertThat(noOfSolutions).isEqualTo(10);
  }

  @Test
  void testXmulYeqC() {

    Store store = new Store();

    int xLength = 2;
    int xSize = 3;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);

    XmulCeqZ xmulCeqZ = new XmulCeqZ(x[0], 2, x[1]);

    store.impose(xmulCeqZ);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(2);
  }

  @Test
  void testAlldiff() {

    Store store = new Store();

    int xLength = 2;
    int xSize = xLength * 2 + 2;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);

    Alldiff alldiff = new Alldiff(x);

    store.impose(alldiff);

    store.print();
    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(30);
  }

  @Test
  void testXgtCwithHelperSimpleConstraintsToAvoidNoConstraintBeingActiveSmall() {

    Store store = new Store();

    int xLength = 2;
    int xSize = xLength * 2 + 2;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);

    Arrays.stream(x).forEach(i -> store.impose(new XgtC(i, i.min() + xSize / 2)));
    store.impose(new Alldiff(x));

    store.print();

    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(2);
  }

  @Test
  void testXgtCwithHelperSimpleConstraintsToAvoidNoConstraintBeingActive() {

    Store store = new Store();

    int xLength = 4;
    int xSize = xLength * 2 + 2;
    IntVar[] x = getIntVars(store, "x", xLength, xSize);

    Arrays.stream(x).forEach(i -> store.impose(new XgtC(i, i.min() + xSize / 2)));
    store.impose(new Alldiff(x));

    store.print();

    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(24);
  }

  @Test
  void testArgMin() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 6;

    IntVar[] x = getShiftedIntVars(store, "x", xLength, xSize + 1);
    IntVar index = new IntVar(store, "index", 0, xLength);
    ArgMin argMin = new ArgMin(x, index, -1);

    store.impose(argMin);

    int noOfSolutions = noOfAllSolutions(store, x, new IntVar[] {index});

    assertThat(noOfSolutions).isEqualTo(2401);
  }

  @Test
  // BUG, problem with using BoundDomain, SmallDenseDomain and asserts, need to investigate.
  // The same problem and fixed applied for ArgMin. Keep this for investigation of the buggy
  // scenario.
  void testArgMax() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 6;

    IntVar[] x = getShiftedIntVars(store, "x", xLength, xSize + 1);
    IntVar index = new IntVar(store, "index", 0, xLength);
    ArgMax argMax = new ArgMax(x, index, -1);

    store.impose(argMax);

    int noOfSolutions = noOfAllSolutions(store, x, new IntVar[] {index});

    assertThat(noOfSolutions).isEqualTo(2401);
  }

  @Test
  void argMaxAndArgMinBoundPositionsMissingFromTheIndex() {
    // a position the index no longer holds cannot be the first extremum, so it is bounded by the
    // index positions around it; before, only the positions before the smallest index were
    // bounded tighter than the others (x1 kept 4 below, 0 in the second store)
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 3);
    IntVar x1 = new IntVar(store, "x1", 0, 0);
    x1.addDom(3, 4);
    IntVar x2 = new IntVar(store, "x2", 1, 4);
    IntVar index = new IntVar(store, "index", 0, 0);
    index.addDom(2, 2);
    store.impose(new ArgMax(new IntVar[] {x0, x1, x2}, index, -1));
    assertThat(store.consistency()).isTrue();
    assertThat(x1.max()).isEqualTo(3);

    Store other = new Store();
    IntVar y0 = new IntVar(other, "y0", 1, 3);
    IntVar y1 = new IntVar(other, "y1", 0, 2);
    IntVar y2 = new IntVar(other, "y2", 0, 2);
    y2.addDom(4, 4);
    IntVar position = new IntVar(other, "position", 0, 0);
    position.addDom(2, 2);
    other.impose(new ArgMin(new IntVar[] {y0, y1, y2}, position, -1));
    assertThat(other.consistency()).isTrue();
    assertThat(y1.min()).isEqualTo(1);

    // the same for ArgMaxMonotone, with x2 read through a doubling table
    Store third = new Store();
    IntVar z0 = new IntVar(third, "z0", 0, 3);
    IntVar z1 = new IntVar(third, "z1", 0, 0);
    z1.addDom(3, 8);
    IntVar z2 = new IntVar(third, "z2", 1, 2);
    IntVar at = new IntVar(third, "at", 0, 0);
    at.addDom(2, 2);
    third.impose(
        new ArgMaxMonotone(
            new IntVar[] {z0, z1, z2},
            new int[][] {null, null, {2, 4}},
            new int[] {0, 0, 1},
            at,
            -1));
    assertThat(third.consistency()).isTrue();
    assertThat(z1.max()).isEqualTo(3);
  }

  @Test
  void argMinMaxSatisfiedRespectsFirstIndexTieBreak() {
    // satisfied() accepted an index whose value ties with an earlier element, and ArgMax read the
    // value of a non-singleton index.
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x1", 3, 3), new IntVar(store, "x2", 3, 3)};
    IntVar second = new IntVar(store, "second", 2, 2);
    IntVar first = new IntVar(store, "first", 1, 1);
    IntVar any = new IntVar(store, "any", 1, 2);

    assertThat(new ArgMax(x, second).satisfied()).isFalse();
    assertThat(new ArgMin(x, second).satisfied()).isFalse();
    assertThat(new ArgMax(x, first).satisfied()).isTrue();
    assertThat(new ArgMin(x, first).satisfied()).isTrue();
    assertThat(new ArgMax(x, any).satisfied()).isFalse();
    assertThat(new ArgMin(x, any).satisfied()).isFalse();
  }

  @Test
  void argMinMaxIndexKeepsOnlyPositionsThatCanHoldTheFirstExtremum() {
    // Positions 4..6 (offset 3). Position 6 holds the first maximum only if x2 < x3 = 1, and the
    // first minimum only if x2 > x3 = 2; the index used to be pruned only against the largest lower
    // (smallest upper) bound, which keeps it.
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x1", 0, 2), new IntVar(store, "x2", 1, 2), new IntVar(store, "x3", 1, 1)
    };
    IntVar maxIndex = new IntVar(store, "maxIndex", 4, 6);
    store.impose(new ArgMax(x, maxIndex, 3));
    assertThat(store.consistency()).isTrue();
    assertThat(maxIndex.dom().toString()).isEqualTo("{4..5}");

    store = new Store();
    IntVar[] y = {
      new IntVar(store, "y1", 1, 3), new IntVar(store, "y2", 1, 2), new IntVar(store, "y3", 2, 2)
    };
    IntVar minIndex = new IntVar(store, "minIndex", 4, 6);
    store.impose(new ArgMin(y, minIndex, 3));
    assertThat(store.consistency()).isTrue();
    assertThat(minIndex.dom().toString()).isEqualTo("{4..5}");
  }

  @Test
  void argMinMaxIndexIsDomainConsistentAtFixpoint() {
    // Without repeated variables, every index value left after propagation must be the first
    // extremum of some tuple of the current domains, and every removed one must have none.
    Random random = new Random(43);
    for (int instance = 0; instance < 4000; instance++) {
      boolean max = random.nextBoolean();
      int n = 1 + random.nextInt(4);
      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i, randomDomain(random, -2, 4));
      }
      IntVar index = new IntVar(store, "index", randomDomain(random, 0, n + 1));
      IntDomain before = index.dom().cloneLight();
      BitSet supportedBefore = firstExtremumPositions(x, max);
      store.impose(max ? new ArgMax(x, index) : new ArgMin(x, index));
      boolean consistent = store.consistency();

      String context = (max ? "ArgMax " : "ArgMin ") + Arrays.toString(x) + " index " + before;
      BitSet supported = consistent ? firstExtremumPositions(x, max) : supportedBefore;
      for (ValueEnumeration e = before.valueEnumeration(); e.hasMoreElements(); ) {
        int v = e.nextElement();
        assertThat(consistent && index.dom().contains(v))
            .as(context + " value " + v)
            .isEqualTo(supported.get(v));
      }
    }
  }

  /** Returns the 1-based positions that are the first maximum (minimum) of some tuple of x. */
  private static BitSet firstExtremumPositions(IntVar[] x, boolean max) {
    int n = x.length;
    int[][] values = new int[n][];
    for (int i = 0; i < n; i++) {
      values[i] = x[i].dom().toIntArray();
    }
    BitSet positions = new BitSet();
    int[] position = new int[n];
    do {
      int best = 0;
      for (int i = 1; i < n; i++) {
        int v = values[i][position[i]];
        int b = values[best][position[best]];
        if (max ? v > b : v < b) {
          best = i;
        }
      }
      positions.set(best + 1);
    } while (nextTuple(position, values));
    return positions;
  }

  private static IntDomain randomDomain(Random random, int min, int max) {
    IntervalDomain domain = new IntervalDomain();
    for (int v = min; v <= max; v++) {
      if (random.nextInt(3) > 0) {
        domain.unionAdapt(v, v);
      }
    }
    if (domain.isEmpty()) {
      int v = min + random.nextInt(max - min + 1);
      domain.unionAdapt(v, v);
    }
    return domain;
  }

  private static boolean nextTuple(int[] position, int[][] values) {
    for (int i = 0; i < position.length; i++) {
      if (++position[i] < values[i].length) {
        return true;
      }
      position[i] = 0;
    }
    return false;
  }

  @Test
  void testSum() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 2;

    IntVar[] x = getShiftedIntVars(store, "x", xLength, xSize + 1);
    IntVar sum = new IntVar(store, "sum", 0, xLength * xSize);

    SumInt sumConstraint = new SumInt(x, "==", sum);

    store.impose(sumConstraint);

    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(15);
  }

  @Test
  void testLinear() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 2;

    IntVar[] x = getShiftedIntVars(store, "x", xLength, xSize + 1);

    LinearInt linear = new LinearInt(x, new int[] {2, 1, 3, 1}, ">=", 5);

    store.impose(linear);

    int noOfSolutions = noOfAllSolutions(store, x);

    assertThat(noOfSolutions).isEqualTo(81);
  }

  @Test
  void testIfThenElse() {

    Store store = new Store();

    int size = 3;

    IntVar x = new IntVar(store, "x", 0, size);
    IntVar y = new IntVar(store, "y", 0, size);
    IntVar z = new IntVar(store, "z", 0, size);

    PrimitiveConstraint ifCond = new XeqY(x, y);
    PrimitiveConstraint thenCond = new XneqY(y, z);
    PrimitiveConstraint elseCond = new XeqY(y, z);

    IfThenElse ifThenElse = new IfThenElse(ifCond, thenCond, elseCond);

    store.impose(ifThenElse);

    int noOfSolutions = noOfAllSolutions(store, new IntVar[] {x, y, z});

    assertThat(noOfSolutions).isEqualTo(24);
  }

  @Test
  void testElementIntegerFast() {

    Store store = new Store();

    int size = 3;
    int length = 1000;

    IntVar x = new IntVar(store, "x", 0, length);
    IntVar z = new IntVar(store, "z", 0, length);

    int[] values = IntStream.iterate(1, i -> i + 1).map(i -> i / size).limit(length).toArray();

    ElementIntegerFast ifThenElse = new ElementIntegerFast(x, values, z);

    store.impose(ifThenElse);

    int noOfSolutions = noOfAllSolutions(store, new IntVar[] {x, z});

    assertThat(noOfSolutions).isEqualTo(length);
  }

  @Test
  void elementVariableRemovesEveryPositionOfRepeatedVariable() {
    // A variable repeated on the list kept its first position when it became disjoint from the
    // value, so the index could still select it.
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 3);
    IntVar value = new IntVar(store, "value", 1, 2);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar z = new IntVar(store, "z", 2, 2);
    store.impose(new ElementVariable(index, new IntVar[] {y, y, z}, value));
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    y.domain.in(store.level, y, 0, 0);

    assertThat(store.consistency()).isTrue();
    assertThat(index.singleton(3)).isTrue();
  }

  @Test
  void elementVariableStaysAttachedToIndexOnTheList() {
    // The index is also on the list, at a position it cannot take. Removing that position
    // detached the index from the constraint, which then ignored the index being fixed.
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 1);
    index.addDom(3, 3);
    IntVar value = new IntVar(store, "value", 5, 6);
    IntVar a = new IntVar(store, "a", 5, 6);
    IntVar b = new IntVar(store, "b", 5, 7);
    store.impose(new ElementVariable(index, new IntVar[] {a, index, b}, value));
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    index.domain.in(store.level, index, 3, 3);

    assertThat(store.consistency()).isTrue();
    assertThat(b.max()).isEqualTo(6);
  }

  @Test
  void elementIntegerWithoutDuplicateCheck() {
    // The constructor option checkDuplicates = false left the duplicate structures null, so the
    // first consistency call threw a NullPointerException.
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 4);
    IntVar value = new IntVar(store, "value", 0, 9);
    store.impose(new ElementInteger(index, new int[] {3, 1, 3, 7}, value, 0, false));
    assertThat(store.consistency()).isTrue();
    assertThat(value.dom().toString()).isEqualTo("{1, 3, 7}");

    int noOfSolutions = noOfAllSolutions(store, new IntVar[] {index, value});
    assertThat(noOfSolutions).isEqualTo(4);
  }

  @Test
  void elementIntegerWithTheSameVariableAsIndexAndValue() {
    // x = list[x] with x in 1..3: pruning the value side to {2, 3} and then the index side to
    // {3} changed the shared variable after each step, and the constraint stopped at x = 3
    // although list[3] = 2. Only positions that hold their own index are solutions.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 3);
    store.impose(new ElementInteger(x, new int[] {3, -1, 2, 1}, x, 0));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    x = new IntVar(store, "x", -1, 6);
    store.impose(new ElementInteger(x, new int[] {0, 5, 2, 3, 1}, x, -1));
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().toString()).isEqualTo("{0, 2..3}");
    assertThat(noOfAllSolutions(store, new IntVar[] {x})).isEqualTo(3);
  }

  @Test
  void elementIntegerIsDomainConsistentForLargeIndex() {
    // With 100 or more index values the value domain was only pruned to the bounds of the
    // supported values, here 3..360 instead of the multiples of 3.
    Store store = new Store();
    int[] list = IntStream.rangeClosed(1, 120).map(i -> 3 * i).toArray();
    IntVar index = new IntVar(store, "index", 1, 120);
    IntVar value = new IntVar(store, "value", 0, 400);
    store.impose(new ElementInteger(index, list, value, 0));
    assertThat(store.consistency()).isTrue();
    assertThat(value.getSize()).isEqualTo(120);
    assertThat(value.domain.contains(4)).isFalse();

    store.setLevel(store.level + 1);
    index.domain.inComplement(store.level, index, 60);
    assertThat(store.consistency()).isTrue();
    assertThat(value.domain.contains(180)).isFalse();
    assertThat(value.getSize()).isEqualTo(119);

    // Values repeated more than ten times are grouped as duplicates.
    store = new Store();
    int[] repeated = IntStream.range(0, 150).map(i -> i % 2 == 0 ? 0 : 10).toArray();
    index = new IntVar(store, "index", 1, 150);
    value = new IntVar(store, "value", 0, 20);
    store.impose(new ElementInteger(index, repeated, value, 0));
    assertThat(store.consistency()).isTrue();
    assertThat(value.dom().toString()).isEqualTo("{0, 10}");
  }

  @Test
  void elementIntegerWithLargeIndexMatchesBruteForce() {
    // Long lists against the supports computed directly, at every node of random dives.
    Random random = new Random(7);
    for (int instance = 0; instance < 200; instance++) {
      Store store = new Store();
      int length = 100 + random.nextInt(150);
      int spread = 1 + random.nextInt(400);
      int[] list = new int[length];
      for (int i = 0; i < length; i++) {
        list[i] = random.nextInt(spread) - spread / 3;
      }
      int offset = random.nextInt(3) - 1;
      IntVar index = new IntVar(store, "index", offset - 2, length + offset + 2);
      IntVar value = new IntVar(store, "value", -spread, spread);
      store.impose(new ElementInteger(index, list, value, offset, random.nextBoolean()));

      for (int step = 0; step < 30; step++) {
        store.setLevel(store.level + 1);
        IntVar x = random.nextBoolean() ? index : value;
        int v = x.min() + random.nextInt(x.max() - x.min() + 1);
        try {
          if (random.nextInt(4) == 0) {
            x.domain.in(
                store.level,
                x,
                random.nextBoolean() ? x.min() : v,
                random.nextBoolean() ? v : x.max());
          } else if (x.domain.contains(v) && !x.singleton()) {
            x.domain.inComplement(store.level, x, v);
          }
        } catch (FailException _) {
          break;
        }
        if (!store.consistency()) {
          break;
        }
        IntervalDomain expectedValue = new IntervalDomain();
        IntervalDomain expectedIndex = new IntervalDomain();
        for (int i = 1 + offset; i <= length + offset; i++) {
          int val = list[i - 1 - offset];
          if (index.domain.contains(i) && value.domain.contains(val)) {
            expectedIndex.unionAdapt(i);
            expectedValue.unionAdapt(val);
          }
        }
        assertThat(value.dom().eq(expectedValue))
            .as("value %s, expected %s", value.dom(), expectedValue)
            .isTrue();
        assertThat(index.dom().eq(expectedIndex))
            .as("index %s, expected %s", index.dom(), expectedIndex)
            .isTrue();
      }
    }
  }

  @Test
  void elementVariableLooksForSupportsWithinIndex() {
    // A value that lost its support was given a new support at a position the index can no
    // longer take, so it stayed in the value domain.
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 3);
    IntVar value = new IntVar(store, "value", 1, 3);
    IntVar a = new IntVar(store, "a", 1, 3);
    IntVar b = new IntVar(store, "b", 1, 3);
    IntVar c = new IntVar(store, "c", 1, 1);
    c.addDom(3, 3);
    store.impose(new ElementVariable(index, new IntVar[] {a, b, c}, value));
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    index.domain.inComplement(store.level, index, 1);
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 3, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(value.domain.contains(2)).isFalse();
  }

  @Test
  void elementBoolRejectsNonBooleanList() {
    // Positions holding a value other than 0 or 1 were never removed from the index, so with
    // list [2, 0] and value in 0..1 the solution index = 1, value = 0 was accepted.
    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 2);
    IntVar value = new IntVar(store, "value", 0, 1);
    assertThatThrownBy(() -> new ElementBool(index, new int[] {2, 0}, value, 0))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testEqBool() {

    Store store = new Store();

    int xLength = 4;

    IntVar[] x = getIntVars(store, "x", xLength, 2);
    IntVar n = new IntVar(store, "sum", 0, 1);
    EqBool eqBool = new EqBool(x, n);

    store.impose(eqBool);

    int noOfSolutions = noOfAllSolutions(store, x, new IntVar[] {n});

    assertThat(noOfSolutions).isEqualTo(16);
  }

  @Test
  void testLex() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 2;

    IntVar[] x1 = getShiftedIntVars(store, "a", xLength, xSize + 1);
    IntVar[] x2 = getIntVars(store, "b", xLength + xSize, xLength);

    Lex lex = new Lex(new IntVar[][] {x1, x2}, true);

    store.imposeDecomposition(lex);

    int noOfSolutions = noOfAllSolutions(store, x1, x2);

    assertThat(noOfSolutions).isEqualTo(188640);
  }

  @Test
  void testAllDifferentListsSolutionCount() {
    Store store = new Store();
    IntVar[][] x = new IntVar[4][2];
    for (int i = 0; i < 4; i++) {
      for (int j = 0; j < 2; j++) {
        x[i][j] = new IntVar(store, "x" + i + "_" + j, 0, 2);
      }
    }
    store.impose(new AllDifferentLists(x));

    // 4 different pairs out of the 9, in order: 9 * 8 * 7 * 6
    assertThat(noOfAllSolutions(store, x)).isEqualTo(3024);
  }

  /**
   * AllDifferentLists keeps the solutions of its pairwise decomposition (a disjunction of
   * disequalities for each pair of rows), on random rows with holes and repeated variables.
   */
  @Test
  void testAllDifferentListsMatchesDecomposition() {
    for (long seed = 0; seed < 120; seed++) {
      int[] counts = new int[2];
      for (int k = 0; k < 2; k++) {
        Random rnd = new Random(seed);
        Store store = new Store();
        int m = 2 + rnd.nextInt(3);
        int n = 1 + rnd.nextInt(3);
        IntVar[] pool = new IntVar[m * n];
        for (int q = 0; q < pool.length; q++) {
          pool[q] = new IntVar(store, "v" + q, 0, 1 + rnd.nextInt(2));
          if (rnd.nextInt(4) == 0) {
            pool[q].domain.subtractAdapt(rnd.nextInt(2));
            pool[q].refreshBounds();
          }
        }
        IntVar[][] x = new IntVar[m][n];
        for (int i = 0; i < m; i++) {
          for (int j = 0; j < n; j++) {
            x[i][j] = rnd.nextInt(5) == 0 ? pool[rnd.nextInt(pool.length)] : pool[i * n + j];
          }
        }
        // odd seeds: excepted tuples, which two rows may share
        int[][] except = new int[seed % 2 == 0 ? 0 : 1 + rnd.nextInt(2)][n];
        for (int[] t : except) {
          for (int j = 0; j < n; j++) {
            t[j] = rnd.nextInt(3);
          }
        }
        if (k == 0) {
          store.impose(new AllDifferentLists(x, except));
        } else {
          for (int i = 0; i < m; i++) {
            for (int r = i + 1; r < m; r++) {
              PrimitiveConstraint[] ne = new PrimitiveConstraint[n + except.length];
              for (int j = 0; j < n; j++) {
                ne[j] = new XneqY(x[i][j], x[r][j]);
              }
              for (int e = 0; e < except.length; e++) {
                PrimitiveConstraint[] eq = new PrimitiveConstraint[n];
                for (int j = 0; j < n; j++) {
                  eq[j] = new XeqC(x[i][j], except[e][j]);
                }
                ne[n + e] = new And(eq);
              }
              store.impose(new Or(ne));
            }
          }
        }
        counts[k] = store.consistency() ? noOfAllSolutions(store, pool) : 0;
      }
      assertThat(counts[0]).as("seed %d", seed).isEqualTo(counts[1]);
    }
  }

  @Test
  void testLexChainSolutionCount() {

    for (boolean strict : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar[][] x = new IntVar[4][3];
      for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 3; j++) {
          x[i][j] = new IntVar(store, "x" + i + "_" + j, 0, 2);
        }
      }
      store.impose(new LexChain(x, strict));

      // chains of 4 of the 27 tuples: C(27, 4) strictly increasing, C(30, 4) non-decreasing
      assertThat(noOfAllSolutions(store, x)).isEqualTo(strict ? 17550 : 27405);
    }
  }

  @Test
  void testLexChainPrunesWhatPairwiseLexMisses() {

    // x0 < x1 < x2: x0 = (2, _) leaves only (2, 2) for x1 and nothing above it for x2. Each pair
    // alone is domain consistent, so pairwise LexOrder prunes nothing here.
    Store store = new Store();
    IntVar[] x0 = {new IntVar(store, "a0", 0, 0), new IntVar(store, "a1", 1, 2)};
    x0[0].addDom(2, 2);
    IntVar[] x1 = {new IntVar(store, "b0", 0, 2), new IntVar(store, "b1", 0, 2)};
    IntVar[] x2 = {new IntVar(store, "c0", 0, 2), new IntVar(store, "c1", 0, 2)};

    store.impose(new LexChain(new IntVar[][] {x0, x1, x2}, true));

    assertThat(store.consistency()).isTrue();
    assertThat(x0[0].singleton(0)).isTrue();
    assertThat(x0[1].dom().toString()).isEqualTo("{1..2}");
    assertThat(x1[0].dom().toString()).isEqualTo("{0..2}");
    assertThat(x2[0].dom().toString()).isEqualTo("{1..2}");
    assertThat(x2[1].dom().toString()).isEqualTo("{0..2}");
  }

  @Test
  void testLexChainRejectsVectorsOfDifferentLengths() {

    Store store = new Store();
    IntVar[] a = {new IntVar(store, "a", 0, 1)};
    IntVar[] b = {new IntVar(store, "b0", 0, 1), new IntVar(store, "b1", 0, 1)};

    assertThatThrownBy(() -> new LexChain(new IntVar[][] {a, b}, false))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testGCC() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 2;

    IntVar[] x = getShiftedIntVars(store, "x", xLength, xSize + 1);

    IntVar[] counters = getIntVars(store, "counters", xLength + xSize, xLength);

    GCC gcc = new GCC(x, counters);

    store.impose(gcc);

    int noOfSolutions = noOfAllSolutions(store, x, counters);

    assertThat(noOfSolutions).isEqualTo(81);
  }

  // A counter whose domain is all negative had its bounds taken as the capacity of its value, and
  // the matching then found no variable to move out of that value (an IllegalStateException under
  // jacop.asserts.enabled, a corrupt matching without it) instead of failing.
  @Test
  void gccFailsOnACounterWithANegativeDomain() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    IntVar[] counters = {new IntVar(store, "c0", 0, 2), new IntVar(store, "c1", -2, -1)};
    store.impose(new GCC(x, counters));

    assertThat(store.consistency()).isFalse();
  }

  @Test
  void gccKeepsTheSolutionsWhenCountersHaveNegativeMinimums() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    IntVar[] counters = {new IntVar(store, "c0", -1, 2), new IntVar(store, "c1", -2, 2)};
    store.impose(new GCC(x, counters));

    assertThat(noOfAllSolutions(store, x, counters)).isEqualTo(4);
  }

  @Test
  void testAmongVar() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 3;
    int nMax = 3;

    IntVar[] x = getShiftedIntVars(store, "x", xLength, xSize);

    IntVar[] y = getIntVars(store, "y", xLength + xSize, xSize);

    IntVar n = new IntVar(store, "n", 0, nMax);
    AmongVar amongVar = new AmongVar(x, y, n);

    store.impose(amongVar);

    int noOfSolutions = noOfAllSolutions(store, x, y, new IntVar[] {n});

    assertThat(noOfSolutions).isEqualTo(177147);
  }

  @Test
  void testDisjoint() {

    Store store = new Store();

    int noOfRectangles = 4;
    int xSize = 2;
    int ySize = 2;
    int durationSize = 3;

    IntVar[] origin1 = getShiftedIntVars(store, "OX", noOfRectangles, xSize);
    IntVar[] origin2 = getIntVars(store, "OY", noOfRectangles, ySize);

    IntVar[] length1 = getShiftedIntVars(store, "DX", noOfRectangles, durationSize);
    IntVar[] length2 = getIntVars(store, "DY", noOfRectangles, durationSize);

    Disjoint diff = new Disjoint(origin1, origin2, length1, length2);

    store.impose(diff);

    int noOfSolutions = noOfAllSolutions(store, origin1, origin2, length1, length2);

    assertThat(noOfSolutions).isEqualTo(699189);
  }

  @Test
  void testDiff2() {

    Store store = new Store();

    int noOfRectangles = 4;
    int xSize = 2;
    int ySize = 2;
    int durationSize = 3;

    IntVar[] origin1 = getShiftedIntVars(store, "OX", noOfRectangles, xSize);
    IntVar[] origin2 = getIntVars(store, "OY", noOfRectangles, ySize);

    IntVar[] length1 = getShiftedIntVars(store, "DX", noOfRectangles, durationSize);
    IntVar[] length2 = getIntVars(store, "DY", noOfRectangles, durationSize);

    Diff2 diff2 = new Diff2(origin1, origin2, length1, length2);

    store.impose(diff2);

    int noOfSolutions = noOfAllSolutions(store, origin1, origin2, length1, length2);

    assertThat(noOfSolutions).isEqualTo(791208);
  }

  @Test
  void testDisjointConditional() {

    Store store = new Store();

    int noOfRectangles = 3;
    int xSize = 2;
    int ySize = 2;
    int durationSize = 3;

    IntVar[] origin1 = getShiftedIntVars(store, "OX", noOfRectangles, xSize);
    IntVar[] origin2 = getIntVars(store, "OY", noOfRectangles, ySize);

    IntVar[] length1 = getShiftedIntVars(store, "DX", noOfRectangles, durationSize);
    IntVar[] length2 = getIntVars(store, "DY", noOfRectangles, durationSize);

    List<List<Integer>> conditionalPairs = new ArrayList<>();
    conditionalPairs.add(new ArrayList<>(Arrays.asList(new Integer[] {1, 3})));
    conditionalPairs.add(new ArrayList<>(Arrays.asList(new Integer[] {2, 3})));

    IntVar[] exceptionCondition = getIntVars(store, "condition", 2, 2);

    DisjointConditional disjointConditional =
        new DisjointConditional(
            origin1,
            origin2,
            length1,
            length2,
            conditionalPairs,
            Arrays.asList(exceptionCondition));

    store.impose(disjointConditional);

    int noOfSolutions =
        noOfAllSolutions(store, origin1, origin2, length1, length2, exceptionCondition);

    assertThat(noOfSolutions).isEqualTo(141141);
  }

  @Test
  void allEqualNegatedKeepsCallerArrayOrder() {
    // not all_equal(x) moved fixed variables to the front of the array it was given, so the
    // caller's array (in FlatZinc the output array) was reordered during search
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 1, 3),
      new IntVar(store, "x1", 1, 3),
      new IntVar(store, "x2", 1, 3),
      new IntVar(store, "x3", 1, 1)
    };
    IntVar[] original = x.clone();
    store.impose(new Reified(new AllEqual(x), new IntVar(store, "b", 0, 0)));

    assertThat(noOfAllSolutions(store, x)).isEqualTo(26);
    assertThat(x).containsExactly(original);
  }

  @Test
  void allEqualNegatedOnOneVariableFails() {
    // a single variable is always all equal, so its negation has no solution
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    store.impose(new Not(new AllEqual(new IntVar[] {x})));

    assertThat(store.consistency()).isFalse();
  }

  @Test
  void allEqualReifiedFalseWithoutCommonValue() {
    // the domains intersect pairwise but have no common value, so b must be 0
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 1, 1), new IntVar(store, "x1", 2, 3), new IntVar(store, "x2", 1, 2)
    };
    x[0].addDom(3, 3);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new AllEqual(x), b));

    assertThat(store.consistency()).isTrue();
    assertThat(b.dom().toString()).isEqualTo("0");
  }

  @Test
  void increasingWithRepeatedVariableReachesFixpoint() {
    // [x, y, x] increasing means x = y; strictly decreasing [x, x] has no solution
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 2, 5);
    store.impose(new Increasing(new IntVar[] {x, y, x}));
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().toString()).isEqualTo("{2..3}");
    assertThat(y.dom().toString()).isEqualTo("{2..3}");

    Store store2 = new Store();
    IntVar z = new IntVar(store2, "z", 0, 2);
    store2.impose(new Decreasing(new IntVar[] {z, z}, true));
    assertThat(store2.consistency()).isFalse();
  }

  @Test
  void increasingSumBoundsUseOrderAndSumTogether() {
    // the sum and the order posted apart prune nothing here
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 10);
    }
    store.impose(new IncreasingSum(x, new IntVar(store, "s", 6, 6)));
    assertThat(store.consistency()).isTrue();
    assertThat(x[0].dom().toString()).isEqualTo("{0..2}");
    assertThat(x[1].dom().toString()).isEqualTo("{0..3}");
    assertThat(x[2].dom().toString()).isEqualTo("{2..6}");

    // strictly increasing: the solutions are (0, 1, 5), (0, 2, 4) and (1, 2, 3)
    Store store2 = new Store();
    IntVar[] y = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      y[i] = new IntVar(store2, "y" + i, 0, 10);
    }
    IntVar t = new IntVar(store2, "t", 0, 6);
    store2.impose(new IncreasingSum(y, t, true));
    assertThat(store2.consistency()).isTrue();
    assertThat(t.dom().toString()).isEqualTo("{3..6}");
    t.domain.in(store2.level, t, 6, 6);
    assertThat(store2.consistency()).isTrue();
    assertThat(y[0].dom().toString()).isEqualTo("{0..1}");
    assertThat(y[1].dom().toString()).isEqualTo("{1..2}");
    assertThat(y[2].dom().toString()).isEqualTo("{3..5}");
  }

  @Test
  void increasingNValueUsesOrderAndCountTogether() {
    // Increasing and Values posted apart prune nothing here: two distinct values ending at 2
    // need x0 = 1
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 1, 2), new IntVar(store, "x1", 1, 2), new IntVar(store, "x2", 2, 2)
    };
    IntVar count = new IntVar(store, "count", 2, 2);
    store.impose(new IncreasingNValue(x, count));
    assertThat(store.consistency()).isTrue();
    assertThat(x[0].dom().toString()).isEqualTo("1");
    assertThat(x[1].dom().toString()).isEqualTo("{1..2}");

    // the counts reachable through the holes: [1], [3, 4], [2, 3, 4] give 2 or 3 values
    Store store2 = new Store();
    IntVar[] y = {
      new IntVar(store2, "y0", 1, 1), new IntVar(store2, "y1", 3, 4), new IntVar(store2, "y2", 2, 4)
    };
    IntVar c = new IntVar(store2, "c", 0, 5);
    store2.impose(new IncreasingNValue(y, c));
    assertThat(store2.consistency()).isTrue();
    assertThat(c.dom().toString()).isEqualTo("{2..3}");
    c.domain.in(store2.level, c, 3, 3);
    assertThat(store2.consistency()).isTrue();
    assertThat(y[1].dom().toString()).isEqualTo("3");
    assertThat(y[2].dom().toString()).isEqualTo("4");
  }

  @Test
  void increasingNValueWithCountInsideX() {
    // x = [c, y1, y2, y3] with c also the count; the pruning of c as the count was not seen again
    // at x[0], so propagation fixed x = [1, 4, 4, 4] with one distinct value counted as 1
    Store store = new Store();
    IntVar c = new IntVar(store, "c", -1, 5);
    c.domain.inComplement(store.level, c, 2);
    IntVar y1 = new IntVar(store, "y1", 2, 4);
    IntVar y2 = new IntVar(store, "y2", -1, 4);
    y2.domain.in(store.level, y2, new IntervalDomain(-1, -1).union(2).union(4));
    IntVar y3 = new IntVar(store, "y3", -1, 4);
    store.impose(new IncreasingNValue(new IntVar[] {c, y1, y2, y3}, c));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void disjointConditionalProfileCountsOverlappingPairOnce() {
    // rectangles 3 and 4 may overlap when c1 = 0; the profile built for rectangle 2 lost track
    // of which rectangles a profile segment holds and counted both, removing y2 = 0
    Store store = new Store();
    IntVar[][] r = {
      {new IntVar(store, "x1", 0, 2), new IntVar(store, 1, 1), one(store), one(store)},
      {new IntVar(store, 1, 1), new IntVar(store, "y2", 0, 2), oneTwo(store), oneTwo(store)},
      {new IntVar(store, 2, 2), new IntVar(store, 0, 0), one(store), oneTwo(store)},
      {new IntVar(store, 2, 2), new IntVar(store, 0, 0), one(store), new IntVar(store, 2, 2)}
    };
    IntVar[] c = {new IntVar(store, "c0", 0, 1), new IntVar(store, "c1", 0, 1)};
    List<List<Integer>> pairs = List.of(List.of(1, 2), List.of(3, 4));
    store.impose(new DisjointConditional(r, pairs, Arrays.asList(c)));

    IntVar[] all =
        Stream.concat(Arrays.stream(r).flatMap(Arrays::stream), Arrays.stream(c))
            .toArray(IntVar[]::new);
    int expected =
        bruteForce(
                all,
                a -> {
                  for (int i = 0; i < 4; i++) {
                    for (int j = i + 1; j < 4; j++) {
                      int p = pairs.indexOf(List.of(i + 1, j + 1));
                      boolean apart =
                          a[4 * i] + a[4 * i + 2] <= a[4 * j]
                              || a[4 * j] + a[4 * j + 2] <= a[4 * i]
                              || a[4 * i + 1] + a[4 * i + 3] <= a[4 * j + 1]
                              || a[4 * j + 1] + a[4 * j + 3] <= a[4 * i + 1];
                      if (!apart && (p < 0 || a[16 + p] == 1)) {
                        return false;
                      }
                    }
                  }
                  return true;
                })
            .size();

    // label the variables on the path to the lost solution first
    IntVar[] labeled =
        Stream.concat(Stream.of(r[1][3], c[0], r[2][3], c[1], r[0][0]), Arrays.stream(all))
            .distinct()
            .toArray(IntVar[]::new);
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.labeling(store, new SimpleSelect<>(labeled, null, new IndomainMin<>()));

    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(expected);
  }

  private static IntVar one(Store store) {
    return new IntVar(store, 1, 1);
  }

  private static IntVar oneTwo(Store store) {
    return new IntVar(store, 1, 2);
  }

  @Test
  void testValues() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 7;

    IntVar[] x = getIntVars(store, "x", xLength, xSize);
    IntVar n = new IntVar(store, "sum", 0, 1);
    Values values = new Values(x, n);

    store.impose(values);

    int noOfSolutions = noOfAllSolutions(store, x, new IntVar[] {n});

    assertThat(noOfSolutions).isEqualTo(xSize);
  }

  @Test
  void testValues2() {

    Store store = new Store();

    int xLength = 4;
    int xSize = 4;

    IntVar[] x = getIntVars(store, "x", xLength, xSize);
    IntVar n = new IntVar(store, "sum", 1, 2);
    Values values = new Values(x, n);

    store.impose(values);

    int noOfSolutions = noOfAllSolutions(store, x, new IntVar[] {n});

    assertThat(noOfSolutions).isEqualTo(88);
  }

  // the differences are imposed after the last root call of Values, which no root change wakes
  // again; the graph is read at its first call below the root, so 3 values do not fit in 2
  @Test
  void testValuesReadsDifferencesImposedAfterItsLastRootCall() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 5);
    }
    IntVar count = new IntVar(store, "count", 2, 2);
    store.impose(new Values(x, count));
    assertThat(store.consistency()).isTrue();
    store.impose(new XneqY(x[0], x[1]));
    store.impose(new XneqY(x[1], x[2]));
    store.impose(new XneqY(x[0], x[2]));
    assertThat(store.consistency()).isTrue();

    store.setLevel(1);
    x[0].domain.in(store.level, x[0], 1, 4);

    assertThat(store.consistency()).isFalse();
  }

  // x0, x1 and x2 differ pairwise (a clique of the difference graph), so there are at least 3
  // values although all the intervals overlap
  @Test
  void testValuesCountsCliqueOfDifferences() {
    Store store = new Store();
    IntVar[] x = getIntVars(store, "x", 4, 5);
    IntVar count = new IntVar(store, "count", 0, 5);
    store.impose(new XneqY(x[0], x[1]));
    store.impose(new XneqY(x[1], x[2]));
    store.impose(new XneqY(x[0], x[2]));
    store.impose(new Values(x, count));

    assertThat(store.consistency()).isTrue();

    assertThat(count.min()).isEqualTo(3);
  }

  // with at most 3 values the clique x0, x1, x2 takes all of them; x3 differs from x0 and x1, so it
  // takes the value of x2 (Fages and Lapegue)
  @Test
  void testValuesRestrictsVariableOutsideCliqueToItsNonNeighbours() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 2);
    IntVar x1 = new IntVar(store, "x1", 3, 4);
    IntVar x2 = new IntVar(store, "x2", 5, 6);
    IntVar x3 = new IntVar(store, "x3", 1, 6);
    IntVar count = new IntVar(store, "count", 0, 3);
    store.impose(new XneqY(x0, x1));
    store.impose(new XneqY(x1, x2));
    store.impose(new XneqY(x0, x2));
    store.impose(new XneqY(x3, x0));
    store.impose(new XneqY(x3, x1));
    store.impose(new Values(new IntVar[] {x0, x1, x2, x3}, count));

    assertThat(store.consistency()).isTrue();

    assertThat(x3.dom().toString()).isEqualTo("{5..6}");
  }

  // with at most 2 values, x2 must share a value with x0 (1..2) or with x1 (4..5)
  @Test
  void testValuesPrunesValuesNeedingTooManyValues() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 2);
    IntVar x1 = new IntVar(store, "x1", 4, 5);
    IntVar x2 = new IntVar(store, "x2", 1, 5);
    IntVar count = new IntVar(store, "count", 0, 2);
    store.impose(new Values(new IntVar[] {x0, x1, x2}, count));

    assertThat(store.consistency()).isTrue();

    assertThat(count.dom().toString()).isEqualTo("2");
    assertThat(x2.dom().toString()).isEqualTo("{1..2, 4..5}");
  }

  // with at least 3 values, x0 and x1 take 1 and 2, so x2 must take 3
  @Test
  void testValuesPrunesValuesGivingTooFewValues() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 2);
    IntVar x1 = new IntVar(store, "x1", 1, 2);
    IntVar x2 = new IntVar(store, "x2", 1, 3);
    IntVar x3 = new IntVar(store, "x3", 1, 3);
    IntVar count = new IntVar(store, "count", 3, 4);
    store.impose(new Values(new IntVar[] {x0, x1, x2, x3}, count));

    assertThat(store.consistency()).isTrue();

    assertThat(count.dom().toString()).isEqualTo("3");
    assertThat(x2.dom().toString()).isEqualTo("{1..3}");

    x3.domain.in(store.level, x3, 1, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(x2.dom().toString()).isEqualTo("3");
  }

  // Values switches between dense value arrays and a hash map when a variable keeps a far value;
  // the singleton pruning must use the values of the current path after each switch
  @Test
  void testValuesWithFarValueMatchesBruteForce() {
    int far = 1_000_000;
    int[][] domains = {{0, 1, 2}, {0, 1, 2}, {0, 1, 2}, {0, 1, 2, far}};
    for (int countMin = 1; countMin <= 4; countMin++) {
      for (int countMax = countMin; countMax <= 4; countMax++) {
        int expected = 0;
        for (int a : domains[0]) {
          for (int b : domains[1]) {
            for (int c : domains[2]) {
              for (int d : domains[3]) {
                long different = IntStream.of(a, b, c, d).distinct().count();
                if (countMin <= different && different <= countMax) {
                  expected++;
                }
              }
            }
          }
        }

        Store store = new Store();
        IntVar[] x = new IntVar[domains.length];
        for (int i = 0; i < x.length; i++) {
          x[i] = new IntVar(store, "x" + i);
          for (int v : domains[i]) {
            x[i].addDom(v, v);
          }
        }
        IntVar count = new IntVar(store, "count", countMin, countMax);
        store.impose(new Values(x, count));

        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);
        search.getSolutionListener().searchAll(true);
        search.getSolutionListener().recordSolutions(false);
        boolean found = search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));

        assertThat(found ? search.getSolutionListener().solutionsNo() : 0)
            .as("count in %d..%d", countMin, countMax)
            .isEqualTo(expected);
      }
    }
  }

  // Regression test for https://github.com/radsz/jacop/issues/78
  @Test
  void testNoGoodViolatedOverSingletons() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x1", 1, 1), new IntVar(store, "x2", 2, 2)};

    store.impose(new NoGood(x, new int[] {1, 2}));

    assertThat(store.consistency()).isFalse();
  }

  // Regression test for https://github.com/radsz/jacop/issues/78
  @Test
  void testNoGoodSatisfiedOverSingletons() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x1", 1, 1), new IntVar(store, "x2", 3, 3)};

    store.impose(new NoGood(x, new int[] {1, 2}));

    assertThat(store.consistency()).isTrue();
  }

  // Regression test for https://github.com/radsz/jacop/issues/78
  @Test
  void testNoGoodWithSingletonsAndOneFreeVariable() {

    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x1", 1, 1), new IntVar(store, "x2", 1, 3), new IntVar(store, "x3", 2, 2)
    };

    store.impose(new NoGood(x, new int[] {1, 2, 2}));

    assertThat(store.consistency()).isTrue();
    assertThat(x[1].dom().contains(2)).isFalse();
    assertThat(noOfAllSolutions(store, x)).isEqualTo(2);
  }

  // Regression test for https://github.com/radsz/jacop/issues/64
  @Test
  void testGeostFailsWhenGroundedStartPlusDurationDiffersFromEnd() {

    // object 1 is grounded in time with start 0, duration 1 and end 3, which is inconsistent.
    Store store = new Store();
    IntVar[] vars = geostTimeModel(store, new IntVar(store, "duration1", 1, 1));

    assertThat(noOfAllSolutions(store, vars)).isZero();
  }

  // Regression test for https://github.com/radsz/jacop/issues/64
  @Test
  void testGeostEnforcesPositiveDuration() {

    // object 1 must have start 0 + duration 3 = end 3; duration 0 is not allowed.
    Store store = new Store();
    IntVar[] vars = geostTimeModel(store, new IntVar(store, "duration1", 0, 3));

    // object 0 (x in 0..2, start 1, duration 1..2) overlaps object 1 (x 0, time 0..3)
    // in time, so it must not overlap it in space: x0 in 2..2, duration0 in 1..2.
    assertThat(noOfAllSolutions(store, vars)).isEqualTo(2);
  }

  /**
   * Two objects of length 2 in one dimension plus time. Object 0: x in 0..2, start 1, duration in
   * 1..2, end in 0..4. Object 1: x 0, start 0, the given duration, end 3.
   */
  private IntVar[] geostTimeModel(Store store, IntVar duration1) {

    List<Shape> shapes =
        List.of(
            new Shape(0, new int[] {0}, new int[] {2}), new Shape(1, new int[] {0}, new int[] {2}));

    IntVar x0 = new IntVar(store, "x0", 0, 2);
    IntVar start0 = new IntVar(store, "start0", 1, 1);
    IntVar duration0 = new IntVar(store, "duration0", 1, 2);
    IntVar end0 = new IntVar(store, "end0", 0, 4);
    IntVar x1 = new IntVar(store, "x1", 0, 0);
    IntVar start1 = new IntVar(store, "start1", 0, 0);
    IntVar end1 = new IntVar(store, "end1", 3, 3);

    List<GeostObject> objects =
        List.of(
            new GeostObject(
                0, new IntVar[] {x0}, new IntVar(store, "shape0", 0, 0), start0, duration0, end0),
            new GeostObject(
                1, new IntVar[] {x1}, new IntVar(store, "shape1", 1, 1), start1, duration1, end1));
    List<ExternalConstraint> constraints = List.of(new NonOverlapping(objects, new int[] {0, 1}));

    store.impose(new Geost(objects, constraints, shapes));

    return new IntVar[] {x0, start0, duration0, end0, x1, start1, duration1, end1};
  }

  @Test
  void geostKeepsInterleavedShapesApartAtNegativeCoordinates() {
    // Shape = cells x and x + 2. With object 0 at x0 the cells x0 + 1 and x0 + 3 are free, so
    // object 1 fits at x0 + 1. The frame of the fixed object was rounded with % 4, which is
    // negative for negative coordinates, and covered the hole whenever x0 <= -1.
    for (int x0 = -6; x0 <= 3; x0++) {
      Store store = new Store();
      List<Dbox> cells =
          List.of(new Dbox(new int[] {0}, new int[] {1}), new Dbox(new int[] {2}, new int[] {1}));
      List<Shape> shapes = List.of(new Shape(0, new int[] {0}, new int[] {1}), new Shape(1, cells));
      IntVar[] x = {new IntVar(store, "x0", x0, x0), new IntVar(store, "x1", x0 - 3, x0 + 3)};
      List<GeostObject> objects = new ArrayList<>();
      for (int i = 0; i < 2; i++) {
        objects.add(
            new GeostObject(
                i,
                new IntVar[] {x[i]},
                new IntVar(store, 1, 1),
                new IntVar(store, 0, 0),
                new IntVar(store, 1, 1),
                new IntVar(store, 1, 1)));
      }
      store.impose(
          new Geost(objects, List.of(new NonOverlapping(objects, new int[] {0, 1})), shapes));

      assertThat(store.consistency()).as("x0 = %d", x0).isTrue();
      // x1 = x0 - 3, x0 - 1, x0 + 1, x0 + 3 interleave or touch; x0 +- 2 and x0 overlap
      assertThat(noOfAllSolutions(store, x)).as("x0 = %d", x0).isEqualTo(4);
    }
  }

  @Test
  void searchOverNoVariablesFindsTheEmptySolution() {
    // A search over no variables (all of them removed by presolve, for example) reported no
    // solution with InputOrderSelect and threw with SimpleSelect, SplitSelect and RandomSelect.
    for (int kind = 0; kind < 4; kind++) {
      for (boolean feasible : new boolean[] {true, false}) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", 1, 2);
        store.impose(new XneqC(x, 1));
        if (!feasible) {
          store.impose(new XneqC(x, 2));
        }
        IntVar[] none = new IntVar[0];
        SelectChoicePoint<IntVar> select =
            switch (kind) {
              case 0 -> new SimpleSelect<>(none, null, new IndomainMin<>());
              case 1 -> new InputOrderSelect<>(store, none, new IndomainMin<>());
              case 2 -> new RandomSelect<>(none, new IndomainMin<>());
              default -> new SplitSelect<>(none, null, new IndomainMin<>());
            };
        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);

        assertThat(search.labeling(store, select)).as("select %d", kind).isEqualTo(feasible);
        assertThat(search.getSolutionListener().solutionsNo())
            .as("select %d", kind)
            .isEqualTo(feasible ? 1 : 0);
      }
    }
  }

  @Test
  void geostCopyMadeDuringSearchKeepsTheInitialDomains() {
    // Lazy clause generation replays the explanations of Geost on a copy over the initial domains,
    // made the first time an explanation is needed. The copy turned the variables fixed at that
    // time
    // into constants, so it failed where Geost does not and gave wrong reasons (a wrong optimum on
    // hakank_geost_test).
    Store store = new Store();
    List<Shape> shapes = List.of(new Shape(0, new int[] {0}, new int[] {2}));
    IntVar[] x = {new IntVar(store, "x0", 0, 3), new IntVar(store, "x1", 0, 3)};
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < 2; i++) {
      objects.add(
          new GeostObject(
              i,
              new IntVar[] {x[i]},
              new IntVar(store, 0, 0),
              new IntVar(store, 0, 0),
              new IntVar(store, 1, 1),
              new IntVar(store, 1, 1)));
    }
    Geost geost =
        new Geost(objects, List.of(new NonOverlapping(objects, new int[] {0, 1})), shapes);
    store.impose(geost);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x[0].domain.in(store.level, x[0], 0, 0);
    assertThat(store.consistency()).isTrue();

    Store target = new Store();
    IntVar[] y = {new IntVar(target, "y0", 0, 3), new IntVar(target, "y1", 0, 3)};
    Map<Var, Var> copies = Map.of(x[0], y[0], x[1], y[1]);
    target.impose(
        geost.copy(
            new VarMap() {
              @Override
              public Store target() {
                return target;
              }

              @Override
              @SuppressWarnings("unchecked")
              public <V extends Var> V get(V v) {
                return (V) copies.get(v);
              }
            }));

    // the pairs at distance 2 or more
    assertThat(noOfAllSolutions(target, y)).isEqualTo(6);
  }

  @Test
  void geostNonOverlappingWithoutTimeKeepsObjectsApart() {
    // Two unit squares, object 0 at (0, 0), object 1 at (x1, 0) with x1 in 0..1. NonOverlapping
    // over the spatial dimensions only (no time dimension, 2) must forbid x1 = 0, and so must
    // NonOverlapping over dimension 0 only. The filter of useful internal constraints overflowed
    // on the unbounded time extent and dropped the obstacle, which accepted x1 = 0.
    for (int[] dims : new int[][] {{0, 1}, {0}, {0, 1, 2}}) {
      Store store = new Store();
      List<Shape> shapes = List.of(new Shape(0, new int[] {0, 0}, new int[] {1, 1}));
      IntVar x1 = new IntVar(store, "x1", 0, 1);
      IntVar[][] coords = {
        {new IntVar(store, 0, 0), new IntVar(store, 0, 0)}, {x1, new IntVar(store, 0, 0)}
      };
      List<GeostObject> objects = new ArrayList<>();
      for (int i = 0; i < 2; i++) {
        objects.add(
            new GeostObject(
                i,
                coords[i],
                new IntVar(store, 0, 0),
                new IntVar(store, 0, 0),
                new IntVar(store, 1, 1),
                new IntVar(store, 1, 1)));
      }
      store.impose(new Geost(objects, List.of(new NonOverlapping(objects, dims)), shapes));

      assertThat(noOfAllSolutions(store, new IntVar[] {x1}))
          .as("dims %s", Arrays.toString(dims))
          .isEqualTo(1);
    }
  }

  @Test
  void geostPrunesWithObjectsFreeInDimensionNotSelected() {
    // NonOverlapping over dimension 0 only: object 0 occupies x = 0 whatever its y, so object 1
    // (x1 in 0..1) must move to x1 = 1. The frame of object 0 also required a compulsory part in
    // the dimension that is not selected (y in 0..5), found none and pruned nothing.
    Store store = new Store();
    List<Shape> shapes = List.of(new Shape(0, new int[] {0, 0}, new int[] {1, 1}));
    IntVar x1 = new IntVar(store, "x1", 0, 1);
    IntVar[][] coords = {
      {new IntVar(store, 0, 0), new IntVar(store, 0, 5)}, {x1, new IntVar(store, 0, 0)}
    };
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < 2; i++) {
      objects.add(
          new GeostObject(
              i,
              coords[i],
              new IntVar(store, 0, 0),
              new IntVar(store, 0, 0),
              new IntVar(store, 1, 1),
              new IntVar(store, 1, 1)));
    }
    store.impose(new Geost(objects, List.of(new NonOverlapping(objects, new int[] {0})), shapes));

    assertThat(store.consistency()).isTrue();
    assertThat(x1.min()).isEqualTo(1);
  }

  // Regression test for https://github.com/radsz/jacop/issues/46
  @Test
  void testAmongVarWithGroundedX() {

    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 0, 2),
      new IntVar(store, "x1", 0, 0),
      new IntVar(store, "x2", 0, 2),
      new IntVar(store, "x3", 2, 2)
    };
    IntVar[] y = {new IntVar(store, "y0", 0, 0), new IntVar(store, "y1", 1, 2)};
    IntVar n = new IntVar(store, "n", 1, 2);

    store.impose(new AmongVar(x, y, n));

    assertThat(noOfAllSolutions(store, x, y, new IntVar[] {n})).isEqualTo(6);
  }

  // Compares AmongVar with a brute-force count on random small instances; it found that
  // grounded Y could be skipped after being reordered (https://github.com/radsz/jacop/issues/46).
  @Test
  void testAmongVarAgainstBruteForce() {

    Random random = new Random(46);
    for (int trial = 0; trial < 300; trial++) {
      int[][] xDomains = randomDomains(random, 1 + random.nextInt(4));
      int[][] yDomains = randomDomains(random, 1 + random.nextInt(4));
      int nMin = random.nextInt(2);
      int nMax = nMin + random.nextInt(xDomains.length + 1);

      Store store = new Store();
      IntVar[] x = new IntVar[xDomains.length];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, xDomains[i][0], xDomains[i][1]);
      }
      IntVar[] y = new IntVar[yDomains.length];
      for (int i = 0; i < y.length; i++) {
        y[i] = new IntVar(store, "y" + i, yDomains[i][0], yDomains[i][1]);
      }
      IntVar n = new IntVar(store, "n", nMin, nMax);

      store.impose(new AmongVar(x, y, n));

      assertThat(noOfAllSolutions(store, x, y, new IntVar[] {n}))
          .as(
              "AmongVar x=%s y=%s n=%d..%d",
              Arrays.deepToString(xDomains), Arrays.deepToString(yDomains), nMin, nMax)
          .isEqualTo(amongVarBruteForce(xDomains, yDomains, nMin, nMax));
    }
  }

  private static int[][] randomDomains(Random random, int size) {
    int[][] domains = new int[size][];
    for (int i = 0; i < size; i++) {
      int min = random.nextInt(3);
      domains[i] = new int[] {min, random.nextBoolean() ? min : min + random.nextInt(4)};
    }
    return domains;
  }

  private static int amongVarBruteForce(int[][] xDomains, int[][] yDomains, int nMin, int nMax) {
    int[][] domains =
        Stream.concat(Arrays.stream(xDomains), Arrays.stream(yDomains)).toArray(int[][]::new);
    return amongVarBruteForce(domains, xDomains.length, new int[domains.length], 0, nMin, nMax);
  }

  private static int amongVarBruteForce(
      int[][] domains, int xLength, int[] values, int index, int nMin, int nMax) {
    if (index == domains.length) {
      Set<Integer> yValues = new HashSet<>();
      for (int i = xLength; i < values.length; i++) {
        yValues.add(values[i]);
      }
      long count = IntStream.range(0, xLength).filter(i -> yValues.contains(values[i])).count();
      return count >= nMin && count <= nMax ? 1 : 0;
    }
    int solutions = 0;
    for (int v = domains[index][0]; v <= domains[index][1]; v++) {
      values[index] = v;
      solutions += amongVarBruteForce(domains, xLength, values, index + 1, nMin, nMax);
    }
    return solutions;
  }

  // Regression test for https://github.com/radsz/jacop/issues/71
  @Test
  void testNetworkFlowCostMissingSolutions() {

    Store store = new Store();
    IntVar a = new IntVar(store, "A", 0, 0);
    a.addDom(2, 2);
    IntVar b = new IntVar(store, "B", 0, 0);
    b.addDom(4, 4);
    IntVar c = new IntVar(store, "C", 0, 4);
    IntVar h = new IntVar(store, "H", 0, 0);
    h.addDom(4, 4);
    IntVar cost = new IntVar(store, "J", 0, 60);

    int[][] arcs = {
      {0, 1}, {0, 2}, {0, 3}, {1, 0}, {1, 2}, {1, 3}, {2, 0}, {2, 1}, {2, 3}, {3, 0}, {3, 1}, {3, 2}
    };
    int[] weights = {1, 2, 2, 2, 1, 2, 2, 1, 2, 0, 0, 1};
    IntVar[] flows = {
      new IntVar(store, 2, 2),
      new IntVar(store, 4, 4),
      a,
      new IntVar(store, 0, 0),
      new IntVar(store, 4, 4),
      new IntVar(store, 4, 4),
      c,
      new IntVar(store, 3, 3),
      h,
      b,
      new IntVar(store, 2, 2),
      new IntVar(store, 4, 4)
    };
    int[] balance = {4, 1, -5, 0};

    NetworkBuilder net = new NetworkBuilder();
    Node[] nodes = new Node[balance.length];
    for (int i = 0; i < balance.length; i++) {
      nodes[i] = net.addNode("n" + i, balance[i]);
    }
    for (int i = 0; i < arcs.length; i++) {
      // weights are variables as in the FlatZinc interface
      net.addArc(
          nodes[arcs[i][0]],
          nodes[arcs[i][1]],
          new IntVar(store, weights[i], weights[i]),
          flows[i]);
    }
    net.setCostVariable(cost);
    store.impose(net.build());

    // (J, A, B, C, H) = (41, 2, 0, 4, 0) and (41, 2, 4, 0, 4); J is labelled first as in the issue
    assertThat(noOfAllSolutions(store, new IntVar[] {cost, a, b, c, h})).isEqualTo(2);
  }

  // Regression test for https://github.com/radsz/jacop/issues/71: when the lower bound of the cost
  // variable is above the optimal flow cost, values of valid solutions were pruned.
  @Test
  void testSoftAlldifferentWithCostAboveOptimum() {

    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 0, 0), new IntVar(store, "x1", 0, 1), new IntVar(store, "x2", 0, 0)
    };
    IntVar cost = new IntVar(store, "cost", 2, 2);

    store.imposeDecomposition(new SoftAlldifferent(x, cost, ViolationMeasure.VARIABLE_BASED));

    assertThat(noOfAllSolutions(store, x, new IntVar[] {cost})).isEqualTo(1);
  }

  // Compares network flow with a brute-force count on random small networks.
  @Test
  void testNetworkFlowAgainstBruteForce() {

    Random random = new Random(71);
    for (int trial = 0; trial < 300; trial++) {
      int nodeCount = 2 + random.nextInt(3);
      int arcCount = 1 + random.nextInt(5);
      int[][] arcs = new int[arcCount][2];
      int[] weights = new int[arcCount];
      int[][] flowDomains = new int[arcCount][2];
      int[] balance = new int[nodeCount];
      for (int i = 0; i < arcCount; i++) {
        arcs[i][0] = random.nextInt(nodeCount);
        arcs[i][1] = (arcs[i][0] + 1 + random.nextInt(nodeCount - 1)) % nodeCount;
        weights[i] = random.nextInt(4);
        int min = random.nextInt(2);
        flowDomains[i] = new int[] {min, min + random.nextInt(3)};
        // balances come from a random flow so that most networks are feasible
        int flow = min + random.nextInt(flowDomains[i][1] - min + 1);
        balance[arcs[i][0]] += flow;
        balance[arcs[i][1]] -= flow;
      }
      int costMin = random.nextInt(6);
      int costMax = costMin + random.nextInt(10);

      Store store = new Store();
      NetworkBuilder net = new NetworkBuilder();
      Node[] nodes = new Node[nodeCount];
      for (int i = 0; i < nodeCount; i++) {
        nodes[i] = net.addNode("n" + i, balance[i]);
      }
      IntVar[] flows = new IntVar[arcCount];
      for (int i = 0; i < arcCount; i++) {
        flows[i] = new IntVar(store, "f" + i, flowDomains[i][0], flowDomains[i][1]);
        net.addArc(nodes[arcs[i][0]], nodes[arcs[i][1]], weights[i], flows[i]);
      }
      IntVar cost = new IntVar(store, "cost", costMin, costMax);
      net.setCostVariable(cost);
      store.impose(net.build());

      assertThat(noOfAllSolutions(store, flows, new IntVar[] {cost}))
          .as(
              "network arcs=%s weights=%s flows=%s balance=%s cost=%d..%d",
              Arrays.deepToString(arcs),
              Arrays.toString(weights),
              Arrays.deepToString(flowDomains),
              Arrays.toString(balance),
              costMin,
              costMax)
          .isEqualTo(
              networkFlowBruteForce(
                  arcs, weights, flowDomains, balance, costMin, costMax, new int[arcCount], 0));
    }
  }

  // Deciding residual arcs of any capacity by shortest paths (org.jacop.netflow.generalArcs) and
  // probing the others by successive shortest paths (org.jacop.netflow.shortestPaths) must prune
  // exactly what the probe of each arc by pivots of the network simplex prunes: random dives over
  // random networks with
  // parallel arcs, capacities up to 9 and a tight cost bound, compared domain by domain.
  // an implication of a constraint that forwards no variable events kept an empty LinkedHashMap of
  // its own: 105 MB over the 623,000 implications of XCSP 2022 RoomMate-sr0700
  @Test
  void queueForwardWithoutForwardingKeepsNoMapOfItsOwn() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 9);
    IntVar y = new IntVar(store, "y", 0, 9);
    QueueForward<PrimitiveConstraint> none =
        new QueueForward<>(new XlteqC(x, 4), List.<Var>of(x, y));
    assertThat(none.isEmpty()).isTrue();
    assertThat(none.forwardMap).isNotInstanceOf(java.util.LinkedHashMap.class).isEmpty();
    PrimitiveConstraint and = new And(new XlteqC(x, 4), new XlteqC(y, 3));
    QueueForward<PrimitiveConstraint> forwarding = new QueueForward<>(and, List.<Var>of(x, y));
    assertThat(forwarding.isEmpty()).isFalse();
    assertThat(forwarding.forwardMap).containsOnlyKeys(x, y);
  }

  @Test
  void testNetworkFlowShortestPathDecisionsMatchProbes() {
    assertNetworkFlowSettingsAgree(
        new Random(1215),
        300,
        3,
        5,
        new String[] {"org.jacop.netflow.generalArcs", "org.jacop.netflow.shortestPaths"},
        new String[][] {{"false", "false"}, {"true", "true"}});
  }

  // Block search pricing (the default) and Dantzig pricing reach different optimal bases; the
  // pruning, decided by the costs of residual paths, must be the same. Networks of up to 60 arcs,
  // so that a scan stops after a block of 16.
  @Test
  void testNetworkFlowBlockSearchPricingMatchesDantzig() {
    assertNetworkFlowSettingsAgree(
        new Random(1118),
        300,
        6,
        15,
        new String[] {"org.jacop.netflow.pricing"},
        new String[][] {{"dantzig"}, {"block"}});
  }

  // random dives over random networks with parallel arcs, capacities up to 9 and a tight cost
  // bound, imposed once under each setting of the given properties and compared domain by domain
  private static void assertNetworkFlowSettingsAgree(
      Random random,
      int trials,
      int minNodes,
      int extraNodes,
      String[] properties,
      String[][] settings) {
    for (int trial = 0; trial < trials; trial++) {
      int nodeCount = minNodes + random.nextInt(extraNodes);
      int arcCount = nodeCount + random.nextInt(2 * nodeCount);
      int[][] arcs = new int[arcCount][2];
      int[] weights = new int[arcCount];
      int[][] flowDomains = new int[arcCount][2];
      int[] balance = new int[nodeCount];
      long flowCost = 0;
      for (int i = 0; i < arcCount; i++) {
        arcs[i][0] = random.nextInt(nodeCount);
        arcs[i][1] = (arcs[i][0] + 1 + random.nextInt(nodeCount - 1)) % nodeCount;
        weights[i] = random.nextInt(6);
        int min = random.nextInt(3) == 0 ? random.nextInt(2) : 0;
        flowDomains[i] = new int[] {min, min + random.nextInt(10)};
        int flow = min + random.nextInt(flowDomains[i][1] - min + 1);
        balance[arcs[i][0]] += flow;
        balance[arcs[i][1]] -= flow;
        flowCost += (long) weights[i] * flow;
      }
      int costMax = (int) (flowCost * (50 + random.nextInt(60)) / 100);
      Store[] stores = new Store[2];
      IntVar[][] vars = new IntVar[2][];
      String[] previous = new String[properties.length];
      for (int p = 0; p < properties.length; p++) {
        previous[p] = System.getProperty(properties[p]);
      }
      try {
        for (int s = 0; s < 2; s++) {
          for (int p = 0; p < properties.length; p++) {
            System.setProperty(properties[p], settings[s][p]);
          }
          stores[s] = new Store();
          NetworkBuilder net = new NetworkBuilder();
          Node[] nodes = new Node[nodeCount];
          for (int i = 0; i < nodeCount; i++) {
            nodes[i] = net.addNode("n" + i, balance[i]);
          }
          vars[s] = new IntVar[arcCount + 1];
          for (int i = 0; i < arcCount; i++) {
            vars[s][i] = new IntVar(stores[s], "f" + i, flowDomains[i][0], flowDomains[i][1]);
            net.addArc(nodes[arcs[i][0]], nodes[arcs[i][1]], weights[i], vars[s][i]);
          }
          vars[s][arcCount] = new IntVar(stores[s], "cost", 0, costMax);
          net.setCostVariable(vars[s][arcCount]);
          stores[s].impose(net.build());
        }
      } finally {
        for (int p = 0; p < properties.length; p++) {
          if (previous[p] == null) {
            System.clearProperty(properties[p]);
          } else {
            System.setProperty(properties[p], previous[p]);
          }
        }
      }
      String network =
          "arcs="
              + Arrays.deepToString(arcs)
              + " weights="
              + Arrays.toString(weights)
              + " flows="
              + Arrays.deepToString(flowDomains)
              + " balance="
              + Arrays.toString(balance)
              + " cost<="
              + costMax;
      boolean ok0 = stores[0].consistency();
      boolean ok1 = stores[1].consistency();
      assertThat(ok1).as(network).isEqualTo(ok0);
      for (int step = 0; ok0 && step < 12; step++) {
        for (int i = 0; i <= arcCount; i++) {
          assertThat(vars[1][i].dom())
              .as("%s step %d var %d", network, step, i)
              .hasToString(vars[0][i].dom().toString());
        }
        int i = random.nextInt(arcCount + 1);
        if (vars[0][i].singleton()) {
          continue;
        }
        int v = vars[0][i].min() + random.nextInt(vars[0][i].max() - vars[0][i].min());
        boolean upper = random.nextBoolean();
        for (int s = 0; s < 2; s++) {
          stores[s].setLevel(stores[s].level + 1);
          if (upper) {
            vars[s][i].domain.inMax(stores[s].level, vars[s][i], v);
          } else {
            vars[s][i].domain.inMin(stores[s].level, vars[s][i], v + 1);
          }
        }
        ok0 = stores[0].consistency();
        ok1 = stores[1].consistency();
        assertThat(ok1).as("%s step %d", network, step).isEqualTo(ok0);
      }
    }
  }

  private static int networkFlowBruteForce(
      int[][] arcs,
      int[] weights,
      int[][] flowDomains,
      int[] balance,
      int costMin,
      int costMax,
      int[] flows,
      int index) {
    if (index == flows.length) {
      int[] actual = new int[balance.length];
      int cost = 0;
      for (int i = 0; i < flows.length; i++) {
        actual[arcs[i][0]] += flows[i];
        actual[arcs[i][1]] -= flows[i];
        cost += weights[i] * flows[i];
      }
      return Arrays.equals(actual, balance) && cost >= costMin && cost <= costMax ? 1 : 0;
    }
    int solutions = 0;
    for (int f = flowDomains[index][0]; f <= flowDomains[index][1]; f++) {
      flows[index] = f;
      solutions +=
          networkFlowBruteForce(
              arcs, weights, flowDomains, balance, costMin, costMax, flows, index + 1);
    }
    return solutions;
  }

  // The cost of a flow was summed with an early exit once it passed the cost bound, which is wrong
  // when later arcs have negative costs: a feasible flow was taken as too expensive.
  @Test
  void testNetworkFlowWithNegativeCosts() {

    Store store = new Store();
    IntVar f0 = new IntVar(store, "f0", 1, 3);
    IntVar f1 = new IntVar(store, "f1", 1, 3);
    IntVar cost = new IntVar(store, "cost", -4, 6);

    NetworkBuilder net = new NetworkBuilder();
    Node n0 = net.addNode("n0", 0);
    Node n1 = net.addNode("n1", 0);
    net.addArc(n0, n1, -1, f0);
    net.addArc(n1, n0, 3, f1);
    net.setCostVariable(cost);
    store.impose(net.build());

    // f0 = f1 = f and cost = 2 * f; f1 is labelled first, so the flow 3 is tried first
    assertThat(noOfAllSolutions(store, new IntVar[] {f1, f0, cost})).isEqualTo(3);
  }

  // Compares network flow with a brute-force count on random small networks with negative costs,
  // negative flows and loops (arcs from a node to itself).
  @Test
  void testNetworkFlowWithNegativeValuesAndLoopsAgainstBruteForce() {

    Random random = new Random(1185);
    for (int trial = 0; trial < 300; trial++) {
      int nodeCount = 2 + random.nextInt(3);
      int arcCount = 1 + random.nextInt(5);
      int[][] arcs = new int[arcCount][2];
      int[] weights = new int[arcCount];
      int[][] flowDomains = new int[arcCount][2];
      int[] balance = new int[nodeCount];
      for (int i = 0; i < arcCount; i++) {
        arcs[i][0] = random.nextInt(nodeCount);
        arcs[i][1] =
            random.nextInt(5) == 0
                ? arcs[i][0]
                : (arcs[i][0] + 1 + random.nextInt(nodeCount - 1)) % nodeCount;
        weights[i] = random.nextInt(7) - 3;
        int min = random.nextInt(5) - 2;
        flowDomains[i] = new int[] {min, min + random.nextInt(4)};
        // balances come from a random flow so that most networks are feasible
        int flow = min + random.nextInt(flowDomains[i][1] - min + 1);
        balance[arcs[i][0]] += flow;
        balance[arcs[i][1]] -= flow;
      }
      int costMin = random.nextInt(14) - 6;
      int costMax = costMin + random.nextInt(12);

      Store store = new Store();
      NetworkBuilder net = new NetworkBuilder();
      Node[] nodes = new Node[nodeCount];
      for (int i = 0; i < nodeCount; i++) {
        nodes[i] = net.addNode("n" + i, balance[i]);
      }
      IntVar[] flows = new IntVar[arcCount];
      for (int i = 0; i < arcCount; i++) {
        flows[i] = new IntVar(store, "f" + i, flowDomains[i][0], flowDomains[i][1]);
        net.addArc(nodes[arcs[i][0]], nodes[arcs[i][1]], weights[i], flows[i]);
      }
      IntVar cost = new IntVar(store, "cost", costMin, costMax);
      net.setCostVariable(cost);
      store.impose(net.build());

      assertThat(noOfAllSolutions(store, flows, new IntVar[] {cost}))
          .as(
              "network arcs=%s weights=%s flows=%s balance=%s cost=%d..%d",
              Arrays.deepToString(arcs),
              Arrays.toString(weights),
              Arrays.deepToString(flowDomains),
              Arrays.toString(balance),
              costMin,
              costMax)
          .isEqualTo(
              networkFlowBruteForce(
                  arcs, weights, flowDomains, balance, costMin, costMax, new int[arcCount], 0));
    }
  }

  @Test
  void testNetworkFlowFixesCostWhenFlowsAreFixed() {

    Store store = new Store();
    IntVar f0 = new IntVar(store, "f0", 0, 3);
    IntVar f1 = new IntVar(store, "f1", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 100);

    NetworkBuilder net = new NetworkBuilder();
    Node source = net.addNode("source", 3);
    Node sink = net.addNode("sink", -3);
    net.addArc(source, sink, 1, f0);
    net.addArc(source, sink, 2, f1);
    net.setCostVariable(cost);
    store.impose(net.build());
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    f1.domain.in(store.level, f1, 2, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(f0.value()).isEqualTo(1);
    assertThat(cost.singleton()).isTrue();
    assertThat(cost.value()).isEqualTo(5);
  }

  // A search that assigns its last solution runs consistency again at the level where it started,
  // after its deeper levels marked arcs as modified. The network did not record arcs modified
  // again at that level, so it did not restore them when the level was removed and lost solutions.
  @Test
  void testNetworkFlowRestoresArcsModifiedAgainAtAnEarlierLevel() {

    int[] counts = new int[2];
    for (int run = 0; run < 2; run++) {
      Store store = new Store();
      IntVar[] x = {new IntVar(store, "x0", 0, 3), new IntVar(store, "x1", 0, 3)};
      IntVar hard = new IntVar(store, "hard", 0, 2);
      IntVar soft = new IntVar(store, "soft", 0, 2);
      IntVar cost = new IntVar(store, "cost", 0, 1);
      cost.addDom(3, 4);
      store.imposeDecomposition(
          new SoftGCC(
              x,
              new IntVar[] {hard},
              new int[] {2},
              new IntVar[] {soft},
              cost,
              ViolationMeasure.VALUE_BASED));
      IntVar[] vars = {x[0], x[1], hard, soft, cost};
      if (run == 1) {
        assertThat(store.consistency()).isTrue();
        store.setLevel(store.level + 1);
        x[1].domain.in(store.level, x[1], 3, 3);
        assertThat(noOfAllSolutions(store, vars)).isEqualTo(9);
        store.removeLevel(store.level);
        store.setLevel(store.level - 1);
      }
      counts[run] = noOfAllSolutions(store, vars);
    }
    assertThat(counts[0]).isEqualTo(38);
    assertThat(counts[1]).isEqualTo(counts[0]);
  }

  // Without counted values SoftGCC counts the values in the domains of x when it is created. A
  // ground x can remove one of them, and the counters were then silently paired with other values.
  @Test
  void testSoftGccWithoutCountedValuesRejectsCountersOfRemovedValues() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 0), new IntVar(store, "x1", 2, 2)};
    IntVar[] hard = {
      new IntVar(store, "h0", 1, 1), new IntVar(store, "h1", 0, 0), new IntVar(store, "h2", 1, 1)
    };
    IntVar cost = new IntVar(store, "cost", 0, 4);
    int[] lower = {0, 0, 0};
    int[] upper = {2, 2, 2};

    assertThatThrownBy(() -> new SoftGCC(x, hard, lower, upper, cost, ViolationMeasure.VALUE_BASED))
        .isInstanceOf(IllegalArgumentException.class);

    store.imposeDecomposition(
        new SoftGCC(
            x, hard, new int[] {0, 1, 2}, lower, upper, cost, ViolationMeasure.VALUE_BASED));
    assertThat(noOfAllSolutions(store, x, hard, new IntVar[] {cost})).isEqualTo(1);
    assertThat(cost.value()).isZero();
  }

  // satisfied() compared the rectangles twice in dimension 0, so rectangles side by side in
  // dimension 1 counted as overlapping; satisfied() and notSatisfied() also ignored that rectangles
  // of size 0 may overlap anything unless the constraint is strict.
  @Test
  void testNooverlapSatisfied() {

    Store store = new Store();
    // [0, 2) x [0, 1) and [1, 3) x [1, 2): overlapping in dimension 0 only
    IntVar[][] apart = {rectangle(store, 0, 0, 2, 1), rectangle(store, 1, 1, 2, 1)};
    assertThat(new Nooverlap(apart, true).satisfied()).isTrue();
    assertThat(new Nooverlap(apart, true).notSatisfied()).isFalse();

    // [0, 2) x [0, 2) and a rectangle of width 0 at (1, 1)
    IntVar[][] inside = {rectangle(store, 0, 0, 2, 2), rectangle(store, 1, 1, 0, 1)};
    assertThat(new Nooverlap(inside, false).satisfied()).isTrue();
    assertThat(new Nooverlap(inside, false).notSatisfied()).isFalse();
    assertThat(new Nooverlap(inside, true).satisfied()).isFalse();
    assertThat(new Nooverlap(inside, true).notSatisfied()).isTrue();
  }

  private static IntVar[] rectangle(Store store, int x, int y, int width, int height) {
    return new IntVar[] {
      new IntVar(store, x, x),
      new IntVar(store, y, y),
      new IntVar(store, width, width),
      new IntVar(store, height, height)
    };
  }

  // The cost of an arc with a variable weight is bounded by the smallest weight, which is only a
  // lower bound for flows that are not negative.
  @Test
  void testNetworkFlowRejectsVariableWeightOnNegativeFlow() {

    Store store = new Store();
    NetworkBuilder net = new NetworkBuilder();
    Node n0 = net.addNode("n0", 0);
    Node n1 = net.addNode("n1", 0);
    IntVar weight = new IntVar(store, "w", 1, 2);
    IntVar flow = new IntVar(store, "f", -2, 0);

    assertThatThrownBy(() -> net.addArc(n0, n1, weight, flow))
        .isInstanceOf(IllegalArgumentException.class);
  }

  // A variable whose domain had values that are not counted got the arc for those values once per
  // counted value, and the copies pruned each other, so solutions were lost.
  @Test
  void testSoftGccWithValuesThatAreNotCounted() {

    // x2 has the domain {1, 3}
    int[][] domains = {{0, 3}, {0, 3}, {1, 1}};
    int[] values = {1, 2};
    int[][] hard = {{1, 3}, {0, 3}};
    int[][] soft = {{1, 1}, {2, 3}};

    int[] counts = new int[2];
    for (boolean network : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar[] x = new IntVar[domains.length];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, domains[i][0], domains[i][1]);
      }
      x[2].addDom(3, 3);
      IntVar[] hardCounters = new IntVar[values.length];
      IntVar[] softCounters = new IntVar[values.length];
      for (int i = 0; i < values.length; i++) {
        hardCounters[i] = new IntVar(store, "h" + i, hard[i][0], hard[i][1]);
        softCounters[i] = new IntVar(store, "s" + i, soft[i][0], soft[i][1]);
      }
      IntVar cost = new IntVar(store, "cost", 1, 5);
      SoftGCC softGcc =
          new SoftGCC(x, hardCounters, values, softCounters, cost, ViolationMeasure.VALUE_BASED);
      if (network) {
        store.imposeDecomposition(softGcc);
      } else {
        softGcc.primitiveDecomposition(store).forEach(store::impose);
      }
      counts[network ? 0 : 1] =
          noOfAllSolutions(store, x, hardCounters, softCounters, new IntVar[] {cost});
    }
    assertThat(counts[1]).isPositive();
    assertThat(counts[0]).isEqualTo(counts[1]);
  }

  // The network matched the counters and bounds, given in the order of the counted values, to the
  // value nodes in increasing value order, so unsorted counted values swapped them.
  @Test
  void testSoftGccWithUnsortedCountedValues() {

    Store store = new Store();
    // x = [1, 1]: value 1 occurs twice and value -1 never
    IntVar[] x = {new IntVar(store, "x0", 1, 1), new IntVar(store, "x1", 1, 1)};
    int[] values = {1, -1};
    IntVar[] hardCounters = {new IntVar(store, "h0", 0, 2), new IntVar(store, "h1", 0, 2)};
    IntVar[] softCounters = {new IntVar(store, "s0", 2, 2), new IntVar(store, "s1", 0, 0)};
    IntVar cost = new IntVar(store, "cost", 0, 4);
    store.imposeDecomposition(
        new SoftGCC(x, hardCounters, values, softCounters, cost, ViolationMeasure.VALUE_BASED));

    assertThat(store.consistency()).isTrue();
    assertThat(hardCounters[0].dom().toString()).isEqualTo("2");
    assertThat(hardCounters[1].dom().toString()).isEqualTo("0");
    assertThat(cost.dom().toString()).isEqualTo("0");
  }

  // A value counted twice had one value node in the network but two counters, so solutions were
  // lost.
  @Test
  void testSoftGccWithAValueCountedTwice() {

    Store store = new Store();
    // x = [1, 0, 1]: value 0 occurs once
    IntVar[] x = {
      new IntVar(store, "x0", 1, 1), new IntVar(store, "x1", 0, 0), new IntVar(store, "x2", 1, 1)
    };
    int[] values = {0, 0};
    IntVar[] hardCounters = {new IntVar(store, "h0", 0, 3), new IntVar(store, "h1", 0, 3)};
    IntVar[] softCounters = {new IntVar(store, "s0", 2, 2), new IntVar(store, "s1", 0, 0)};
    IntVar cost = new IntVar(store, "cost", 0, 5);
    store.imposeDecomposition(
        new SoftGCC(x, hardCounters, values, softCounters, cost, ViolationMeasure.VALUE_BASED));

    // both counters count the single 0; the costs are |1 - 2| + |1 - 0|
    assertThat(store.consistency()).isTrue();
    assertThat(hardCounters[0].dom().toString()).isEqualTo("1");
    assertThat(hardCounters[1].dom().toString()).isEqualTo("1");
    assertThat(cost.dom().toString()).isEqualTo("2");
  }

  // The variable-based measure is the smallest number of variables that must change their value so
  // that every count meets its soft bounds; [1, 1, 1] with each of 1 and 2 wanted once needs two
  // changes (one 1 becomes 2, one becomes a value that is not counted), the value-based cost is 3.
  @Test
  void testVariableBasedSoftGccCountsVariablesToChange() {

    for (boolean network : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar[] x = new IntVar[3];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 1, 1);
      }
      IntVar[] hardCounters = {new IntVar(store, "h0", 0, 3), new IntVar(store, "h1", 0, 3)};
      IntVar cost = new IntVar(store, "cost", 0, 9);
      SoftGCC softGcc =
          new SoftGCC(
              x,
              hardCounters,
              new int[] {1, 2},
              new int[] {1, 1},
              new int[] {1, 1},
              cost,
              ViolationMeasure.VARIABLE_BASED);
      if (network) {
        store.imposeDecomposition(softGcc);
      } else {
        softGcc.primitiveDecomposition(store).forEach(store::impose);
      }
      assertThat(store.consistency()).isTrue();
      assertThat(cost.dom().toString()).isEqualTo("2");
    }
  }

  // Soft counters (or soft lower bounds) that sum to more than the number of variables cannot be
  // met by changing variables, so the variable-based measure is undefined and the constraint fails.
  @Test
  void testVariableBasedSoftGccFailsWhenSoftCountersExceedTheVariables() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 0, 2)};
    IntVar[] hardCounters = {new IntVar(store, "h0", 0, 2), new IntVar(store, "h1", 0, 2)};
    IntVar[] softCounters = {new IntVar(store, "s0", 2, 2), new IntVar(store, "s1", 1, 1)};
    IntVar cost = new IntVar(store, "cost", 0, 9);
    store.imposeDecomposition(
        new SoftGCC(
            x,
            hardCounters,
            new int[] {0, 1},
            softCounters,
            cost,
            ViolationMeasure.VARIABLE_BASED));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testVariableBasedSoftGccRejectsAValueCountedTwice() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    IntVar[] counters = {new IntVar(store, "h0", 0, 2), new IntVar(store, "h1", 0, 2)};
    IntVar cost = new IntVar(store, "cost", 0, 4);
    assertThatThrownBy(
            () ->
                new SoftGCC(
                    x,
                    counters,
                    new int[] {0, 0},
                    new int[] {1, 1},
                    new int[] {1, 1},
                    cost,
                    ViolationMeasure.VARIABLE_BASED))
        .isInstanceOf(IllegalArgumentException.class);
  }

  // The network and the primitive decomposition of the variable-based measure find exactly the
  // solutions of its definition, computed by enumerating the counts the changed variables reach.
  @Test
  void testVariableBasedSoftGccMatchesItsDefinition() {

    Random random = new Random(7);
    for (int instance = 0; instance < 60; instance++) {
      int n = 1 + random.nextInt(3);
      int[] values = random.nextBoolean() ? new int[] {1, 0} : new int[] {0, 2};
      int m = values.length;
      boolean softBounds = random.nextBoolean();
      int[][] xDomains = new int[n][];
      for (int i = 0; i < n; i++) {
        xDomains[i] = randomSubset(random, -1, 2);
      }
      int[] softLower = new int[m];
      int[] softUpper = new int[m];
      int[][] softDomains = new int[m][];
      int[][] hardBounds = new int[m][];
      for (int k = 0; k < m; k++) {
        softLower[k] = random.nextInt(n + 1);
        softUpper[k] = softLower[k] + random.nextInt(n + 1 - softLower[k]);
        softDomains[k] = randomSubset(random, 0, n);
        int lo = random.nextInt(n + 1);
        hardBounds[k] = new int[] {lo, lo + random.nextInt(n + 1 - lo)};
      }
      int[] costBounds = {random.nextInt(2), 1 + random.nextInt(n + 1)};

      int expected =
          countVariableBasedSoftGcc(
              xDomains,
              values,
              softBounds,
              softLower,
              softUpper,
              softDomains,
              hardBounds,
              costBounds);

      for (boolean network : new boolean[] {true, false}) {
        Store store = new Store();
        IntVar[] x = new IntVar[n];
        for (int i = 0; i < n; i++) {
          x[i] = new IntVar(store, "x" + i);
          for (int v : xDomains[i]) {
            x[i].addDom(v, v);
          }
        }
        IntVar[] hard = new IntVar[m];
        IntVar[] soft = new IntVar[m];
        for (int k = 0; k < m; k++) {
          hard[k] = new IntVar(store, "h" + k, hardBounds[k][0], hardBounds[k][1]);
          soft[k] = new IntVar(store, "s" + k);
          for (int v : softDomains[k]) {
            soft[k].addDom(v, v);
          }
        }
        IntVar cost = new IntVar(store, "cost", costBounds[0], costBounds[1]);
        SoftGCC softGcc =
            softBounds
                ? new SoftGCC(
                    x, hard, values, softLower, softUpper, cost, ViolationMeasure.VARIABLE_BASED)
                : new SoftGCC(x, hard, values, soft, cost, ViolationMeasure.VARIABLE_BASED);
        if (network) {
          store.imposeDecomposition(softGcc);
        } else {
          softGcc.primitiveDecomposition(store).forEach(store::impose);
        }
        IntVar[] vars = softBounds ? x : concat(x, soft);
        int found =
            store.consistency()
                ? countSolutions(store, concat(vars, concat(hard, new IntVar[] {cost})), random)
                : 0;
        assertThat(found).as("instance %d, network %s", instance, network).isEqualTo(expected);
      }
    }
  }

  private static int[] randomSubset(Random random, int lo, int hi) {
    List<Integer> subset = new ArrayList<>();
    for (int v = lo; v <= hi; v++) {
      if (random.nextInt(3) > 0) {
        subset.add(v);
      }
    }
    if (subset.isEmpty()) {
      subset.add(lo + random.nextInt(hi - lo + 1));
    }
    return subset.stream().mapToInt(Integer::intValue).toArray();
  }

  private static IntVar[] concat(IntVar[] a, IntVar[] b) {
    IntVar[] result = Arrays.copyOf(a, a.length + b.length);
    System.arraycopy(b, 0, result, a.length, b.length);
    return result;
  }

  // Counts the assignments of x (and of the soft counters) whose counts are within the hard bounds
  // and whose variable-based cost exists and is within the cost bounds; the counters and the cost
  // follow from them.
  private static int countVariableBasedSoftGcc(
      int[][] xDomains,
      int[] values,
      boolean softBounds,
      int[] softLower,
      int[] softUpper,
      int[][] softDomains,
      int[][] hardBounds,
      int[] costBounds) {
    int n = xDomains.length;
    int m = values.length;
    int[][] domains = new int[n + (softBounds ? 0 : m)][];
    System.arraycopy(xDomains, 0, domains, 0, n);
    if (!softBounds) {
      System.arraycopy(softDomains, 0, domains, n, m);
    }
    int solutions = 0;
    int[] index = new int[domains.length];
    while (true) {
      int[] counts = new int[m + 1];
      counts[m] = n;
      for (int i = 0; i < n; i++) {
        for (int k = 0; k < m; k++) {
          if (xDomains[i][index[i]] == values[k]) {
            counts[k]++;
            counts[m]--;
          }
        }
      }
      boolean hardOk = true;
      int[] lower = new int[m];
      int[] upper = new int[m];
      for (int k = 0; k < m; k++) {
        hardOk &= counts[k] >= hardBounds[k][0] && counts[k] <= hardBounds[k][1];
        lower[k] = softBounds ? softLower[k] : softDomains[k][index[n + k]];
        upper[k] = softBounds ? softUpper[k] : lower[k];
      }
      int cost = fewestChanges(counts, lower, upper, n, 0, new int[m + 1]);
      if (hardOk && cost >= costBounds[0] && cost <= costBounds[1]) {
        solutions++;
      }
      int i = 0;
      while (i < domains.length && ++index[i] == domains[i].length) {
        index[i++] = 0;
      }
      if (i == domains.length) {
        return solutions;
      }
    }
  }

  // The fewest variables to change so that each counted value reaches a count within its bounds;
  // the last count is of the values that are not counted, which take what is left.
  private static int fewestChanges(int[] counts, int[] lower, int[] upper, int n, int k, int[] t) {
    int m = lower.length;
    if (k == m) {
      int used = 0;
      for (int j = 0; j < m; j++) {
        used += t[j];
      }
      if (used > n) {
        return Integer.MAX_VALUE;
      }
      t[m] = n - used;
      int changes = 0;
      for (int j = 0; j <= m; j++) {
        changes += Math.max(0, counts[j] - t[j]);
      }
      return changes;
    }
    int best = Integer.MAX_VALUE;
    for (int v = lower[k]; v <= upper[k]; v++) {
      t[k] = v;
      best = Math.min(best, fewestChanges(counts, lower, upper, n, k + 1, t));
    }
    return best;
  }

  @Test
  void testComparisonsOverInconsistentDomainsFailWithoutException() {

    Store store = new Store();
    IntVar two = new IntVar(store, "two", 2, 2);
    IntVar small = new IntVar(store, "small", 1, 2);
    store.impose(new XltY(two, small));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    two = new IntVar(store, "two", 2, 2);
    small = new IntVar(store, "small", 1, 2);
    store.impose(new XgtY(small, two));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    two = new IntVar(store, "two", 2, 2);
    IntVar alsoTwo = new IntVar(store, "alsoTwo", 2, 2);
    store.impose(new XneqY(two, alsoTwo));
    assertThat(store.consistency()).isFalse();
  }

  // x <= x and x >= x hold for every x, so their negations have no solution; x < x and x > x never
  // hold, so under Xor with b = 0 (the constraint must hold) there is none either. Pruning one
  // bound at a time on the same variable left the propagator short of its fixpoint, so search
  // accepted a value.
  @Test
  void testComparisonOfAVariableWithItselfHasNoSolutionWhenItMustFail() {

    assertThat(countOnSameVariable(XlteqY::new, (c, b) -> new Not(c), -1)).isZero();
    assertThat(countOnSameVariable(XgteqY::new, (c, b) -> new Not(c), -1)).isZero();
    assertThat(countOnSameVariable(XlteqY::new, Xor::new, 1)).isZero();
    assertThat(countOnSameVariable(XgteqY::new, Xor::new, 1)).isZero();
    assertThat(countOnSameVariable(XltY::new, Xor::new, 0)).isZero();
    assertThat(countOnSameVariable(XgtY::new, Xor::new, 0)).isZero();
    assertThat(countOnSameVariable(XltY::new, (c, b) -> new Not(c), -1)).isEqualTo(6);
    assertThat(countOnSameVariable(XlteqY::new, Xor::new, 0)).isEqualTo(6);
  }

  // x < x, x > x and x != x never hold. impose rejected them with IllegalArgumentException, which
  // also escaped from search when IfThen imposed its then-part once the condition held.
  @Test
  void testComparisonOfAVariableWithItselfThatNeverHoldsFails() {

    List<BiFunction<IntVar, IntVar, PrimitiveConstraint>> never =
        List.of(XltY::new, XgtY::new, XneqY::new);
    for (BiFunction<IntVar, IntVar, PrimitiveConstraint> comparison : never) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 3);
      store.impose(comparison.apply(x, x));
      assertThat(store.consistency()).isFalse();

      store = new Store();
      x = new IntVar(store, "x", 0, 3);
      IntVar b = new IntVar(store, "b", 0, 1);
      store.impose(new IfThen(new XeqC(b, 1), comparison.apply(x, x)));
      // only b = 0 is left, with any x
      assertThat(countSolutions(store, new IntVar[] {b, x}, new Random(1))).isEqualTo(4);
    }
  }

  /**
   * Solutions of wrapper(x op x, b) for x in {-3, -1, 0, 1, 2, 3}, with b fixed to bValue, or b in
   * 0..1 (and not labelled) when bValue is negative.
   */
  private static int countOnSameVariable(
      BiFunction<IntVar, IntVar, PrimitiveConstraint> comparison,
      BiFunction<PrimitiveConstraint, IntVar, Constraint> wrapper,
      int bValue) {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -3, 3);
    x.domain.inComplement(store.level, x, -2);
    IntVar b = bValue < 0 ? new IntVar(store, "b", 0, 1) : new IntVar(store, "b", bValue, bValue);
    store.impose(wrapper.apply(comparison.apply(x, x), b));
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    // smallest value first reaches a node where the propagator itself grounds x
    boolean found =
        search.labeling(store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()));
    return found ? search.getSolutionListener().solutionsNo() : 0;
  }

  // Regression test for https://github.com/radsz/jacop/issues/47 (fails with
  // -Djacop.asserts.enabled=true before the fix).
  @Test
  void testSoftAlldifferentOnInfeasibleStore() {

    Store store = new Store();
    IntVar cost = new IntVar(store, "cost", 0, 2);
    IntVar[] vars = {new IntVar(store, "v_0", 0, 1), new IntVar(store, "v_1", 0, 1)};
    store.impose(new In(cost, new IntervalDomain(0, 0)));
    store.impose(new In(vars[0], new IntervalDomain(0, 0)));
    store.impose(new In(vars[1], new IntervalDomain(0, 0)));

    store.imposeDecomposition(
        new SoftAlldifferent(vars, cost, ViolationMeasure.DECOMPOSITION_BASED));

    assertThat(store.consistency()).isFalse();
  }

  // Regression test for https://github.com/radsz/jacop/issues/47 (fails with
  // -Djacop.asserts.enabled=true before the fix).
  @Test
  void testSoftGccOnInfeasibleStore() {

    Store store = new Store();
    IntVar cost = new IntVar(store, "cost", 0, 2);
    IntVar[] xVars = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    IntVar[] hardCounters = {
      new IntVar(store, "hardCounter0", 0, 2), new IntVar(store, "hardCounter1", 0, 2)
    };
    IntVar[] softCounters = {
      new IntVar(store, "softCounter0", 0, 2), new IntVar(store, "softCounter1", 0, 2)
    };
    store.impose(new In(xVars[0], new IntervalDomain(0, 0)));
    store.impose(new In(xVars[1], new IntervalDomain(0, 0)));
    store.impose(new In(hardCounters[0], new IntervalDomain(2, 2)));
    store.impose(new In(softCounters[0], new IntervalDomain(1, 1)));
    store.impose(new In(softCounters[1], new IntervalDomain(2, 2)));
    store.impose(new In(cost, new IntervalDomain(1, 1)));

    store.imposeDecomposition(
        new SoftGCC(xVars, hardCounters, softCounters, cost, ViolationMeasure.VALUE_BASED));

    assertThat(store.consistency()).isFalse();
  }

  // Regression test for https://github.com/radsz/jacop/issues/30
  @Test
  void testRegularExpressionParser() {

    assertThat(parseRegularExpression("(32.14*)").toString()).isEqualTo("32.(14)*");
    assertThat(parseRegularExpression("1+2.3*").toString()).isEqualTo("(1+2.(3)*)");
    // literals in a sum are kept first and in reverse order
    assertThat(parseRegularExpression("(1+2).3").toString()).isEqualTo("(2+1).3");

    assertThatThrownBy(() -> parseRegularExpression("(.32*)"))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> parseRegularExpression("(32.*)"))
        .isInstanceOf(IllegalArgumentException.class);
    // a missing operator between ")" and "17" used to silently drop the rest of the input
    assertThatThrownBy(() -> parseRegularExpression("(32.14*)17*.23"))
        .isInstanceOf(IllegalArgumentException.class);
  }

  // Regression test for https://github.com/radsz/jacop/issues/30: compares the words accepted by a
  // Regular constraint built from a parsed expression with java.util.regex on random expressions.
  @Test
  void testRegularExpressionAgainstJavaRegex() {

    Random random = new Random(30);
    for (int trial = 0; trial < 300; trial++) {
      String[] expression = randomRegularExpression(random, 1 + random.nextInt(4));
      int length = 1 + random.nextInt(4);

      Fsm fsm = parseRegularExpression(expression[0]).parseToFsm();
      Store store = new Store();
      IntVar[] x = new IntVar[length];
      for (int i = 0; i < length; i++) {
        x[i] = new IntVar(store, "x" + i, 1, 3);
      }
      store.impose(new Regular(fsm, x));

      Pattern pattern = Pattern.compile(expression[1]);
      int expected = 0;
      for (int code = 0; code < Math.pow(3, length); code++) {
        StringBuilder word = new StringBuilder();
        for (int i = 0, c = code; i < length; i++, c /= 3) {
          word.append(1 + c % 3);
        }
        if (pattern.matcher(word).matches()) {
          expected++;
        }
      }

      assertThat(noOfAllSolutions(store, x))
          .as("expression %s, length %d", expression[0], length)
          .isEqualTo(expected);
    }
  }

  private static RegularExpressionParser.Expression parseRegularExpression(String expression) {
    return new RegularExpressionParser(new StringReader(expression)).parse(false);
  }

  /** Returns a random expression over 1..3 in JaCoP syntax and in java.util.regex syntax. */
  private static String[] randomRegularExpression(Random random, int depth) {
    int kind = depth <= 0 ? 0 : random.nextInt(4);
    if (kind == 0) {
      String digit = String.valueOf(1 + random.nextInt(3));
      return new String[] {digit, digit};
    }
    String[] a = randomRegularExpression(random, depth - 1);
    if (kind == 3) {
      return new String[] {"(" + a[0] + ")*", "(?:" + a[1] + ")*"};
    }
    String[] b = randomRegularExpression(random, depth - 1);
    if (kind == 1) {
      return new String[] {"(" + a[0] + "." + b[0] + ")", "(?:" + a[1] + b[1] + ")"};
    }
    return new String[] {"(" + a[0] + "+" + b[0] + ")", "(?:" + a[1] + "|" + b[1] + ")"};
  }

  @Test
  void testCumulativeOptionalAllPresent() {

    // All tasks present, so the optional profile is never used; this only ran into the
    // reflective event accessors that could not read ProfileOptional events.
    assertThat(cumulativeSolutions(true, 3, 4, 1, new int[] {1, 2, 1}, 2, false))
        .isEqualTo(cumulativeBruteForce(3, 4, 1, new int[] {1, 2, 1}, 2, false));
  }

  @Test
  void testCumulativeZeroDurationTaskWithFixedDurations() {

    // With fixed durations and resources the sweep of CumulativePrimary also pruned the start of
    // a task of zero duration, which does not occupy the resource, against the profile.
    Store store = new Store();
    IntVar[] s = {new IntVar(store, 0, 0), new IntVar(store, 0, 1)};
    IntVar[] d = {new IntVar(store, 1, 1), new IntVar(store, 0, 0)};
    IntVar[] r = {new IntVar(store, 1, 1), new IntVar(store, 3, 3)};
    store.impose(new Cumulative(s, d, r, new IntVar(store, 3, 3)));
    assertThat(store.consistency()).isTrue();
    assertThat(s[1].min()).isZero();
  }

  @Test
  void testCumulativeOptionalZeroDurationTask() {

    // An optional task of zero duration was made absent when the profile had no room at its
    // start, although it does not occupy the resource.
    Store store = new Store();
    IntVar[] s = {new IntVar(store, 3, 3), new IntVar(store, 3, 3), new IntVar(store, 1, 1)};
    IntVar[] d = {new IntVar(store, 1, 1), new IntVar(store, 0, 0), new IntVar(store, 2, 2)};
    IntVar[] r = {new IntVar(store, 2, 2), new IntVar(store, 1, 1), new IntVar(store, 2, 2)};
    IntVar[] o = {new IntVar(store, 1, 1), new IntVar(store, 0, 1), new IntVar(store, 1, 1)};
    store.impose(new CumulativeOptional(s, d, r, new IntVar(store, 2, 2), o));
    assertThat(store.consistency()).isTrue();
    assertThat(o[1].max()).isEqualTo(1);
  }

  @Test
  void testCumulativeVariableDurations() {

    // Two tasks that can never overload the resource; edge finding used a capacity map built for
    // the original task order after the tasks had been reordered, and pruned valid starts.
    assertThat(cumulativeSolutions(false, 2, 2, 3, new int[] {2, 1}, 3, false))
        .isEqualTo(cumulativeBruteForce(2, 2, 3, new int[] {2, 1}, 3, false));
    assertThat(cumulativeSolutions(false, 4, 4, 2, new int[] {1, 2, 1, 1}, 2, false))
        .isEqualTo(cumulativeBruteForce(4, 4, 2, new int[] {1, 2, 1, 1}, 2, false));
  }

  @Test
  void testCumulativeResourceOfTaskOutsideProfile() {

    // The third task must run at time 25, where the first two use the whole capacity, so it
    // cannot use the resource. With a resource use of 0 or 6 it is not in the profile, and the
    // sweep only checked its resource use at the dates where the profile changes (24 and 26).
    Store store = new Store();
    IntVar[] s = {new IntVar(store, 24, 24), new IntVar(store, 20, 20), new IntVar(store, 22, 25)};
    IntVar[] d = {new IntVar(store, 2, 2), new IntVar(store, 6, 6), new IntVar(store, 4, 4)};
    IntVar r3 = new IntVar(store, 0, 0);
    r3.addDom(6, 6);
    IntVar[] r = {new IntVar(store, 6, 6), new IntVar(store, 9, 9), r3};
    store.impose(new Cumulative(s, d, r, new IntVar(store, 15, 15)));
    assertThat(store.consistency()).isTrue();
    assertThat(r3.singleton(0)).isTrue();
  }

  @Test
  void testCumulativeOptional() {

    // An optional task that fits right after the profile of the present tasks was made absent.
    assertThat(cumulativeSolutions(true, 2, 2, 1, new int[] {1, 1}, 1, true))
        .isEqualTo(cumulativeBruteForce(2, 2, 1, new int[] {1, 1}, 1, true));
    assertThat(cumulativeSolutions(true, 4, 4, 2, new int[] {1, 2, 1, 1}, 2, true))
        .isEqualTo(cumulativeBruteForce(4, 4, 2, new int[] {1, 2, 1, 1}, 2, true));
  }

  @Test
  void testCumulativeUnaryTaskAboveLimit() {

    // Without the profile only unary edge finding ran, which assumes every task fits in the limit,
    // so a task using more than the limit was accepted.
    Store store = new Store();
    IntVar[] s = {new IntVar(store, 0, 2)};
    IntVar[] d = {new IntVar(store, 1, 1)};
    IntVar[] r = {new IntVar(store, 2, 2)};
    store.impose(new CumulativeUnary(s, d, r, new IntVar(store, 1, 1), false, true));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    s = new IntVar[] {new IntVar(store, 0, 2), new IntVar(store, 0, 2)};
    d = new IntVar[] {new IntVar(store, 0, 1), new IntVar(store, 1, 1)};
    r = new IntVar[] {new IntVar(store, 2, 2), new IntVar(store, 0, 3)};
    store.impose(new CumulativeUnary(s, d, r, new IntVar(store, 1, 1), false, true));
    assertThat(store.consistency()).isTrue();
    assertThat(d[0].max()).isZero();
    assertThat(r[1].max()).isEqualTo(1);
  }

  @Test
  void testCumulativeUnaryOverloadAboveHundredTasks() {

    // With more than 100 tasks CumulativeUnary ran only the profile, so three tasks of duration 2
    // that must all run in [0, 4) were accepted: none has a compulsory part. The unary rules now
    // run for any number of tasks.
    for (boolean profileArgument : new boolean[] {false, true}) {
      Store store = new Store();
      int n = 101;
      IntVar[] s = new IntVar[n];
      IntVar[] d = new IntVar[n];
      IntVar[] r = new IntVar[n];
      for (int i = 0; i < n; i++) {
        s[i] = i < 3 ? new IntVar(store, 0, 2) : new IntVar(store, 100 + i, 100 + i);
        d[i] = new IntVar(store, i < 3 ? 2 : 1, i < 3 ? 2 : 1);
        r[i] = new IntVar(store, 1, 1);
      }
      IntVar limit = new IntVar(store, 1, 1);
      store.impose(
          profileArgument
              ? new CumulativeUnary(s, d, r, limit, true)
              : new CumulativeUnary(s, d, r, limit));
      assertThat(store.consistency()).as("profile argument %s", profileArgument).isFalse();
    }
  }

  @Test
  void testCumulativeUnaryOptionalTaskAboveLimit() {

    // The same as testCumulativeUnaryTaskAboveLimit for optional tasks: a task using more than the
    // limit is absent or has zero duration.
    Store store = new Store();
    IntVar[] s = {new IntVar(store, 0, 2), new IntVar(store, 0, 2)};
    IntVar[] d = {new IntVar(store, 1, 1), new IntVar(store, 0, 1)};
    IntVar[] r = {new IntVar(store, 2, 2), new IntVar(store, 2, 2)};
    IntVar[] o = {new IntVar(store, 0, 1), new IntVar(store, 1, 1)};
    store.impose(new CumulativeUnaryOptional(s, d, r, new IntVar(store, 1, 1), o, false, true));
    assertThat(store.consistency()).isTrue();
    assertThat(o[0].max()).isZero();
    assertThat(d[1].max()).isZero();
  }

  /**
   * Counts the solutions of a cumulative constraint over tasks with starts in 0..horizon-1,
   * durations in 1..maxDuration and the given resource requirements.
   */
  private int cumulativeSolutions(
      boolean optionalConstraint,
      int noOfTasks,
      int horizon,
      int maxDuration,
      int[] resources,
      int limit,
      boolean optionalTasks) {

    Store store = new Store();

    IntVar[] starts = getIntVars(store, "s", noOfTasks, horizon);
    IntVar[] durations = new IntVar[noOfTasks];
    IntVar[] res = new IntVar[noOfTasks];
    IntVar[] present = new IntVar[noOfTasks];
    for (int i = 0; i < noOfTasks; i++) {
      durations[i] = new IntVar(store, "d" + i, 1, maxDuration);
      res[i] = new IntVar(store, "r" + i, resources[i], resources[i]);
      present[i] = new IntVar(store, "o" + i, optionalTasks ? 0 : 1, 1);
    }
    IntVar limitVar = new IntVar(store, "limit", limit, limit);

    if (optionalConstraint) {
      store.impose(new CumulativeOptional(starts, durations, res, limitVar, present));
    } else {
      store.impose(new Cumulative(starts, durations, res, limitVar));
    }

    return noOfAllSolutions(store, starts, durations, present);
  }

  /** Counts the same solutions as {@link #cumulativeSolutions} by enumerating all assignments. */
  private static int cumulativeBruteForce(
      int noOfTasks,
      int horizon,
      int maxDuration,
      int[] resources,
      int limit,
      boolean optionalTasks) {

    int perTask = horizon * maxDuration * (optionalTasks ? 2 : 1);
    int combinations = (int) Math.pow(perTask, noOfTasks);
    int count = 0;
    for (int code = 0; code < combinations; code++) {
      int rest = code;
      int[] s = new int[noOfTasks];
      int[] d = new int[noOfTasks];
      boolean[] o = new boolean[noOfTasks];
      for (int i = 0; i < noOfTasks; i++) {
        s[i] = rest % horizon;
        rest /= horizon;
        d[i] = 1 + rest % maxDuration;
        rest /= maxDuration;
        o[i] = !optionalTasks || rest % 2 == 1;
        if (optionalTasks) {
          rest /= 2;
        }
      }
      boolean ok = true;
      for (int t = 0; t < horizon + maxDuration && ok; t++) {
        int load = 0;
        for (int i = 0; i < noOfTasks; i++) {
          if (o[i] && s[i] <= t && t < s[i] + d[i]) {
            load += resources[i];
          }
        }
        ok = load <= limit;
      }
      if (ok) {
        count++;
      }
    }
    return count;
  }

  /**
   * Fingerprints the search of the rectangle constraints built on AbstractDiff: for each kind, the
   * solutions found, in order, and the search statistics on seeded random instances. Refactoring
   * that engine must leave every fingerprint unchanged, which means the same search tree and not
   * only the same solutions.
   */
  @Test
  void rectangleConstraintsKeepTheirSearchTrees() {
    Map<String, String> actual = new LinkedHashMap<>();
    for (String kind :
        List.of(
            "Diff2",
            "Diff2NoProfile",
            "Diff2Exclusive",
            "Disjoint",
            "DisjointNoProfile",
            "DisjointConditional",
            "DisjointConditionalNoProfile")) {
      actual.put(kind, rectangleSearchFingerprint(kind));
    }

    assertThat(actual)
        .isEqualTo(
            Map.of(
                "Diff2",
                "solutions=261426 nodes=271150 decisions=266268 wrong=4882 hash=67a9b6d05bb56939",
                "Diff2NoProfile",
                "solutions=261426 nodes=275572 decisions=268479 wrong=7093 hash=1d2a26df1730729",
                "Diff2Exclusive",
                "solutions=274199 nodes=281043 decisions=277601 wrong=3442 hash=e3ba8c5362d530ad",
                "Disjoint",
                "solutions=247963 nodes=260991 decisions=254457 wrong=6534 hash=a1fa0a58cbb797cb",
                "DisjointNoProfile",
                "solutions=247963 nodes=265933 decisions=256928 wrong=9005 hash=5fb343dc7ec8745",
                "DisjointConditional",
                "solutions=737646 nodes=757904 decisions=747755 wrong=10149 hash=f7e9e3977ef731a1",
                "DisjointConditionalNoProfile",
                "solutions=737646 nodes=759402 decisions=748504 wrong=10898 hash=5f89905bc162726d"));
  }

  private static String rectangleSearchFingerprint(String kind) {
    Random random = new Random(20261024L);
    long solutions = 0;
    long nodes = 0;
    long decisions = 0;
    long wrongDecisions = 0;
    long[] hash = {17};
    for (int instance = 0; instance < 40; instance++) {
      Store store = new Store();
      int n = 2 + random.nextInt(2);
      List<List<? extends IntVar>> rectangles = new ArrayList<>();
      List<IntVar> vars = new ArrayList<>();
      for (int i = 0; i < n; i++) {
        List<IntVar> r =
            List.of(
                rectangleVar(store, random, 0, 3),
                rectangleVar(store, random, 0, 3),
                rectangleVar(store, random, 0, 2),
                rectangleVar(store, random, 0, 2));
        rectangles.add(r);
        vars.addAll(r);
      }
      List<List<Integer>> pairs = new ArrayList<>();
      for (int i = 1; i <= n; i++) {
        for (int j = i + 1; j <= n; j++) {
          if (random.nextInt(3) == 0) {
            pairs.add(List.of(i, j));
          }
        }
      }
      List<IntVar> conditions = new ArrayList<>();
      for (int p = 0; p < pairs.size(); p++) {
        conditions.add(new IntVar(store, "c" + p, 0, 1));
      }
      switch (kind) {
        case "Diff2" -> store.impose(new Diff2(rectangles));
        case "Diff2NoProfile" -> store.impose(new Diff2(rectangles, false));
        case "Diff2Exclusive" -> store.impose(new Diff2(rectangles, pairs));
        case "Disjoint" -> store.impose(new Disjoint(rectangles));
        case "DisjointNoProfile" -> store.impose(new Disjoint(rectangles, false));
        case "DisjointConditional" ->
            store.impose(new DisjointConditional(rectangles, pairs, conditions));
        case "DisjointConditionalNoProfile" ->
            store.impose(new DisjointConditional(rectangles, pairs, conditions, false));
        default -> throw new IllegalArgumentException(kind);
      }
      if (kind.startsWith("DisjointConditional")) {
        vars.addAll(conditions);
      }
      Collections.shuffle(vars, random);

      IntVar[] order = vars.toArray(IntVar[]::new);
      SelectChoicePoint<IntVar> select =
          new SimpleSelect<>(
              order,
              null,
              instance % 2 == 0 ? new IndomainMin<>() : new IndomainRandom<>(instance));
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      // hashes every solution in the order the search finds it
      search.setSolutionListener(
          new SimpleSolutionListener<>() {
            @Override
            public boolean executeAfterSolution(
                Search<IntVar> s, SelectChoicePoint<IntVar> choicePoint) {
              long value = 0;
              for (IntVar v : order) {
                value = value * 31 + v.value();
              }
              hash[0] = hash[0] * 1_000_003 + value;
              return super.executeAfterSolution(s, choicePoint);
            }
          });
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      search.labeling(store, select);

      solutions += search.getSolutionListener().solutionsNo();
      nodes += search.getNodes();
      decisions += search.getDecisions();
      wrongDecisions += search.getWrongDecisions();
    }
    return "solutions="
        + solutions
        + " nodes="
        + nodes
        + " decisions="
        + decisions
        + " wrong="
        + wrongDecisions
        + " hash="
        + Long.toHexString(hash[0]);
  }

  @Test
  void equalityShiftsReachFixpointWhenTheFirstVariableOnlyKeepsBounds() {
    // A boolean x keeps only bounds, so pruning x from z leaves it at 0..1 and then z gets fixed;
    // one more pass is needed to fix x to 0.
    List<Function<IntVar[], Constraint>> constraints =
        List.of(
            v -> new XeqY(v[0], v[1]),
            v -> new XplusCeqZ(v[0], 0, v[1]),
            v -> new Not(new XplusCneqZ(v[0], 0, v[1])),
            v -> new XplusYeqZ(v[0], v[2], v[1]),
            v -> new XplusYeqZ(v[2], v[0], v[1]),
            v -> new XplusYeqC(v[1], v[0], 5));
    for (Function<IntVar[], Constraint> constraint : constraints) {
      Store store = new Store();
      IntVar x = new BooleanVar(store, "x");
      IntVar z = new IntVar(store, "z", 0, 0);
      z.addDom(5, 5);
      IntVar zero = new IntVar(store, "zero", 0, 0);
      Constraint c = constraint.apply(new IntVar[] {x, z, zero});
      store.impose(c);
      assertThat(store.consistency()).isTrue();
      assertThat(x.max()).as(c.toString()).isEqualTo(0);
      assertThat(z.singleton()).as(c.toString()).isTrue();
    }
  }

  @Test
  void memberIncludedAgainDuringSearchSurvivesBacktracking() {
    // A wrapper includes its nested constraints each time it is imposed, also at a search level,
    // and calls their consistency without imposing them. include() created a new position stamp
    // each time, so after backtracking below that level the stamp had no value and consistency
    // threw ArrayIndexOutOfBoundsException.
    Store store = new Store();
    IntVar[] x = getIntVars(store, "x", 3, 3);
    IntVar e = new IntVar(store, "e", 3, 3);
    x[1].addDom(3, 3);
    Member member = new Member(x, e);
    member.include(store);
    store.setLevel(1);
    member.include(store);
    store.removeLevel(1);
    store.setLevel(0);

    member.consistency(store);
    assertThat(x[1].singleton(3)).isTrue();

    // included first at a search level, its stamp is gone after backtracking and is replaced
    Store other = new Store();
    IntVar[] y = getIntVars(other, "y", 3, 3);
    IntVar f = new IntVar(other, "f", 3, 3);
    y[1].addDom(3, 3);
    Member late = new Member(y, f);
    other.setLevel(1);
    late.include(other);
    other.removeLevel(1);
    other.setLevel(0);
    late.include(other);

    late.consistency(other);
    assertThat(y[1].singleton(3)).isTrue();
  }

  @Test
  void reifiedMemberIsEntailedWhenFixedListValuesCoverTheElement() {
    // e in {0, 1}, x = [1, 0, {0, 1}]: both values of e are taken by fixed list variables, so
    // member holds whatever e and x3 become and b must be 1. satisfied() checked only a fixed e.
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x1", 1, 1), new IntVar(store, "x2", 0, 0), new IntVar(store, "x3", 0, 1)
    };
    IntVar e = new IntVar(store, "e", 0, 1);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new Member(x, e), b));
    assertThat(store.consistency()).isTrue();
    assertThat(b.singleton(1)).isTrue();
  }

  @Test
  void memberWithTheElementOnItsListIsAlwaysTrue() {
    // e is x[0], so member holds whatever the values are. Not(Member) must fail and the reified
    // form must set b = 1 at once, not only when e is fixed.
    Store store = new Store();
    IntVar e = new IntVar(store, "e", 0, 3);
    IntVar a = new IntVar(store, "a", 5, 6);
    store.impose(new Not(new Member(new IntVar[] {e, a}, e)));
    assertThat(store.consistency()).isFalse();

    Store other = new Store();
    IntVar f = new IntVar(other, "f", 0, 3);
    IntVar c = new IntVar(other, "c", 5, 6);
    IntVar b = new IntVar(other, "b", 0, 1);
    other.impose(new Reified(new Member(new IntVar[] {c, f}, f), b));
    assertThat(other.consistency()).isTrue();
    assertThat(b.singleton(1)).isTrue();
  }

  @Test
  void memberPrunesTheLastCandidateWhenItIsRepeated() {
    // x = [a, a, c] with c disjoint from e: a is the only candidate and must equal e, although it
    // takes two positions of the list.
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 5);
    IntVar c = new IntVar(store, "c", 8, 9);
    IntVar e = new IntVar(store, "e", 2, 3);
    store.impose(new Member(new IntVar[] {a, a, c}, e));
    assertThat(store.consistency()).isTrue();
    assertThat(a.min()).isEqualTo(2);
    assertThat(a.max()).isEqualTo(3);
  }

  @Test
  void memberSatisfiedIsExactEntailment() {
    // Without repeated variables, member is entailed exactly when every tuple of the domains
    // satisfies it.
    Random random = new Random(47);
    for (int instance = 0; instance < 5000; instance++) {
      Store store = new Store();
      int n = 1 + random.nextInt(4);
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        int min = random.nextInt(4);
        x[i] =
            new IntVar(store, "x" + i, min, random.nextInt(3) == 0 ? min : min + random.nextInt(3));
      }
      IntVar e = new IntVar(store, "e");
      for (int v = 0; v < 5; v++) {
        if (random.nextInt(3) == 0) {
          e.addDom(v, v);
        }
      }
      if (e.dom().isEmpty()) {
        e.addDom(2, 2);
      }
      boolean entailed = true;
      int[] tuple = new int[n];
      for (ValueEnumeration ev = e.dom().valueEnumeration(); ev.hasMoreElements(); ) {
        int value = ev.nextElement();
        for (int i = 0; i < n; i++) {
          tuple[i] = x[i].min();
        }
        do {
          boolean found = false;
          for (int i = 0; i < n; i++) {
            found |= tuple[i] == value;
          }
          entailed &= found;
        } while (nextBoxTuple(tuple, x));
      }
      Member member = new Member(x, e);
      assertThat(member.satisfied()).as(member.toString()).isEqualTo(entailed);
    }
  }

  private static boolean nextBoxTuple(int[] tuple, IntVar[] x) {
    for (int i = 0; i < tuple.length; i++) {
      if (tuple[i] < x[i].max()) {
        tuple[i]++;
        return true;
      }
      tuple[i] = x[i].min();
    }
    return false;
  }

  @Test
  void alldifferentExceptAcceptsRepeatedExceptionValues() {
    // [0, 0, 1] and [4, 4, 1] satisfy the constraints: exception values may repeat
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 0, 0), new IntVar(store, "x1", 0, 0), new IntVar(store, "x2", 1, 1)
    };
    IntVar[] y = {
      new IntVar(store, "y0", 4, 4), new IntVar(store, "y1", 4, 4), new IntVar(store, "y2", 1, 1)
    };
    AlldifferentExceptZero zero = new AlldifferentExceptZero(x);
    AlldifferentExcept except = new AlldifferentExcept(y, new IntervalDomain(4, 4));
    store.impose(zero);
    store.impose(except);

    assertThat(store.consistency()).isTrue();
    assertThat(zero.satisfied()).isTrue();
    assertThat(zero.notSatisfied()).isFalse();
    assertThat(except.satisfied()).isTrue();
    assertThat(except.notSatisfied()).isFalse();
  }

  @Test
  void alldifferentExceptIsDomainConsistentAndKeepsAllSolutions() {
    // Random instances with 0-3 exception values, some outside the domains, and offsets that send
    // the values of some instances beyond the range the joker filtering handles, so the
    // feasibility-only fallback is covered as well. After the root propagation every value left
    // must have a support (domain consistency), and an all-solution search must find exactly the
    // brute-force solutions.
    Random random = new Random(15);
    for (int run = 0; run < 1500; run++) {
      int n = 3 + random.nextInt(4);
      int offset = run % 7 == 0 ? 100_000 : 0;
      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = randomVar(store, "x" + i, -1, Math.min(n, 4), random);
        if (offset != 0 && random.nextBoolean()) {
          x[i].addDom(offset, offset);
        }
      }
      boolean zero = run % 3 == 0;
      IntervalDomain except = new IntervalDomain();
      if (zero) {
        except.unionAdapt(0, 0);
      } else {
        for (int k = random.nextInt(4); k > 0; k--) {
          int e = random.nextInt(n + 3) - 1;
          except.unionAdapt(e, e);
        }
      }
      Predicate<int[]> check =
          t -> {
            int[] kept = Arrays.stream(t).filter(v -> !except.contains(v)).toArray();
            return Arrays.stream(kept).distinct().count() == kept.length;
          };
      String instance = "run " + run + " except " + except + " " + domainsOf(x);
      List<int[]> solutions = bruteForce(x, check);

      store.impose(zero ? new AlldifferentExceptZero(x) : new AlldifferentExcept(x, except));
      boolean consistent = store.consistency();
      assertThat(consistent).as(instance).isEqualTo(!solutions.isEmpty());
      if (!consistent) {
        continue;
      }
      if (offset == 0) {
        for (int i = 0; i < n; i++) {
          int position = i;
          int[] supported =
              solutions.stream().mapToInt(t -> t[position]).distinct().sorted().toArray();
          assertThat(valuesOf(x[i])).as(instance + " " + x[i]).containsExactly(supported);
        }
      }
      assertThat(countSolutions(store, x, random)).as(instance).isEqualTo(solutions.size());
    }
  }

  @Test
  void linearIntWithManyVariablesHasTheSolutionCountOfBruteForce() {
    // a LinearInt with more than three variables stops reading the variables that get fixed and
    // reads them again after backtracking, which an all-solution search exercises
    String[] relations = {"==", "<=", "<", "!=", ">", ">="};
    Random random = new Random(7);
    for (int run = 0; run < 600; run++) {
      int n = 4 + random.nextInt(4);
      int[] weights = new int[n];
      for (int i = 0; i < n; i++) {
        weights[i] = (1 + random.nextInt(3)) * (random.nextBoolean() ? 1 : -1);
      }
      String rel = relations[run % relations.length];
      int b = random.nextInt(9) - 4;
      Store store = new Store();
      IntVar[] vars = new IntVar[n];
      for (int i = 0; i < n; i++) {
        vars[i] = randomVar(store, "v" + i, -2, 3, random);
      }
      if (run % 5 == 0) {
        vars[n - 1] = vars[0];
      }
      String instance =
          "run "
              + run
              + " "
              + Arrays.toString(weights)
              + " "
              + rel
              + " "
              + b
              + " "
              + domainsOf(vars);
      int expected = countLinearSolutions(vars, weights, rel, b, new int[n], 0);
      store.impose(new LinearInt(vars, weights, rel, b));
      assertThat(noOfAllSolutionsNoRecord(store, vars)).as(instance).isEqualTo(expected);
    }
  }

  @Test
  void tableWithReusedTuplesImposedDuringSearchRejectsGroundAssignmentOutsideTable() {
    // Variables fixed at the root to a non-tuple, the table imposed at a search level: the tuples
    // were not filtered by the constructor, and the empty word left in the bit-set kept the table
    // from being empty, so all variables being singletons from an older level skipped the check.
    for (boolean reuse : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", -1, 3);
      IntVar y = new IntVar(store, "y", -1, 3);
      x.domain.in(store.level, x, 0, 0);
      y.domain.in(store.level, y, 1, 1);
      store.setLevel(store.level + 1);
      store.impose(new Table(new IntVar[] {x, y}, new int[][] {{0, 2}, {1, 1}}, reuse));
      assertThat(store.consistency()).as("reuse " + reuse).isFalse();
    }
  }

  @Test
  void hybridTableWithTwoRestrictionsBetweenTheSameColumnsPrunesTheChangedColumn() {
    // x1 > x2 and x2 >= x1 - 1 in one tuple mean x1 = x2 + 1: (0, -1) and (3, 2). After x1 != 0
    // the tuple removes 2 from x1 itself; skipping the only changed column kept it and the
    // constraint was removed with x1 = 2, x2 = 2 still possible.
    for (boolean expand : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", new IntervalDomain(-1, 0));
      x0.addDom(2, 3);
      IntVar x1 = new IntVar(store, "x1", 0, 0);
      x1.addDom(2, 3);
      IntVar x2 = new IntVar(store, "x2", -1, -1);
      x2.addDom(2, 3);
      IntVar[] x = {x0, x1, x2};
      Restriction[][] tuples = {
        {
          Restriction.le(3),
          Restriction.column(Restriction.Relation.GT, 2),
          Restriction.column(Restriction.Relation.GE, 1, -1)
        }
      };
      store.impose(new HybridTable(x, tuples, expand));
      assertThat(noOfAllSolutionsNoRecord(store, x)).as("expand " + expand).isEqualTo(8);
    }
  }

  @Test
  void hybridTableRefiltersTheChangedColumnWhenTheRevisionRemovesItsSupports() {
    // The second tuple, x0 != x1 + 2 and x1 = x0 - 2, allows nothing, but arc consistency on its
    // restrictions only finds that out once x0 has lost values. At the root it is the only support
    // of x0 = 0; after x0 != 3 it is removed and x0 = 0 must go too, or the constraint is removed
    // with x0 = 0, x1 = -2 still possible.
    for (boolean expand : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", 0, 0);
      x0.addDom(3, 4);
      IntVar x1 = new IntVar(store, "x1", -2, -2);
      x1.addDom(1, 1);
      IntVar[] x = {x0, x1};
      Restriction[][] tuples = {
        {Restriction.eq(4), Restriction.eq(-2)},
        {
          Restriction.column(Restriction.Relation.NE, 1, 2),
          Restriction.column(Restriction.Relation.EQ, 0, -2)
        }
      };
      store.impose(new HybridTable(x, tuples, expand));
      assertThat(store.consistency()).isTrue();
      store.setLevel(1);
      x0.domain.inComplement(1, x0, 3);
      assertThat(store.consistency()).isTrue();
      assertThat(x0.dom()).as("expand " + expand).hasToString("4");
    }
  }

  @Test
  void hybridTablesOverTheSameTuplesShareThemWithoutChangingTheSolutions() {
    // A chain of tables over the same tuples, each with its own domains, posted once with tables
    // of their own and once with tables that share the tuples and bit-sets of the first one,
    // including tuples with a restriction between columns that each table expands at imposition.
    Random random = new Random(7);
    for (int trial = 0; trial < 60; trial++) {
      int n = 2 + random.nextInt(3);
      int span = 2 + random.nextInt(5);
      List<Restriction[]> rows = new ArrayList<>();
      int count = 1 + random.nextInt(12);
      for (int k = 0; k < count; k++) {
        if (random.nextInt(4) == 0) {
          rows.add(
              new Restriction[] {
                Restriction.le(random.nextInt(span)),
                Restriction.column(Restriction.Relation.GE, 0, random.nextInt(3) - 1)
              });
        } else {
          rows.add(
              new Restriction[] {
                Restriction.eq(random.nextInt(span)), Restriction.eq(random.nextInt(span))
              });
        }
      }
      Restriction[][] tuples = rows.toArray(new Restriction[0][]);
      int[][] domains = new int[n + 1][];
      for (int i = 0; i <= n; i++) {
        domains[i] = random.ints(span, 0, span).distinct().toArray();
      }
      long[] solutions = new long[2];
      for (int shared = 0; shared < 2; shared++) {
        Store store = new Store();
        IntVar[] x = new IntVar[n + 1];
        for (int i = 0; i <= n; i++) {
          x[i] = new IntVar(store, "x" + i);
          for (int v : domains[i]) {
            x[i].addDom(v, v);
          }
        }
        HybridTable first = new HybridTable(new IntVar[] {x[0], x[1]}, tuples);
        store.impose(first);
        for (int i = 1; i < n; i++) {
          IntVar[] pair = {x[i], x[i + 1]};
          store.impose(shared == 1 ? new HybridTable(pair, first) : new HybridTable(pair, tuples));
        }
        solutions[shared] = noOfAllSolutionsNoRecord(store, x);
      }
      assertThat(solutions[1]).as("trial " + trial).isEqualTo(solutions[0]);
    }
  }

  @Test
  void hybridTableRepeatsTheFirstFilteringAfterBacktrackingAboveIt() {
    // The first consistency at level 1 filtered every column and was undone by the backtrack. The
    // next call, with only x0 changed, took the old filtering as done: x0 = 1 kept no support and
    // the constraint was removed with x0 = 1, x1 = 0 still possible.
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 2);
    IntVar x1 = new IntVar(store, "x1", 0, 1);
    store.impose(new HybridTable(new IntVar[] {x0, x1}, new int[][] {{0, 0}, {2, 0}}));
    store.setLevel(1);
    x1.domain.inComplement(1, x1, 1);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(1);
    store.setLevel(0);
    store.setLevel(1);
    x0.domain.inComplement(1, x0, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(x0.dom()).hasToString("0");
  }

  @Test
  void booleanDomainOperationsKeepTheHolesOfTheOtherDomain() {
    // The domain of a BooleanVar treated {-1, 2} as its bounds -1..2: subtract gave {} and
    // isIntersecting true, so a hybrid table with b not in {-1, 2} failed although b = 0 and b = 1
    // are allowed, and intersecting with an empty domain threw a NullPointerException. Subtracting
    // a disjoint interval enlarged the domain, which sent the revision of a tuple into an endless
    // loop.
    Store store = new Store();
    BooleanVar b = new BooleanVar(store, "b");
    IntDomain bd = b.dom();
    IntervalDomain holes = new IntervalDomain(-1, -1);
    holes.unionAdapt(2, 2);
    assertThat(bd.subtract(holes)).hasToString("{0..1}");
    assertThat(bd.isIntersecting(holes)).isFalse();
    assertThat(bd.intersect(holes).isEmpty()).isTrue();
    assertThat(bd.intersect(new IntervalDomain()).isEmpty()).isTrue();
    IntervalDomain oneAndThree = new IntervalDomain(1, 1);
    oneAndThree.unionAdapt(3, 3);
    assertThat(bd.subtract(oneAndThree)).hasToString("0");
    assertThat(bd.intersect(oneAndThree)).hasToString("1");
    // A disjoint interval made the domain grow: {0..1} minus -5..-3 gave {-2..1}.
    assertThat(bd.subtract(new IntervalDomain(-5, -3))).hasToString("{0..1}");
    assertThat(bd.subtract(-5, -3)).hasToString("{0..1}");
    assertThat(bd.subtract(new IntervalDomain(4, 6))).hasToString("{0..1}");
    assertThat(bd.subtract(4, 6)).hasToString("{0..1}");

    IntervalDomain far = new IntervalDomain(0, 1);
    far.unionAdapt(100_000, 100_000);
    IntVar y = new IntVar(store, "y", far);
    Restriction[][] tuples = {
      {Restriction.notIn(-1, 2), Restriction.column(Restriction.Relation.GE, 0)},
      {Restriction.column(Restriction.Relation.EQ, 1, 600_000_000), Restriction.any()}
    };
    store.impose(new HybridTable(new IntVar[] {b, y}, tuples, false));
    assertThat(store.consistency()).isTrue();
    assertThat(noOfAllSolutionsNoRecord(store, new IntVar[] {b, y})).isEqualTo(5);
  }

  @Test
  void booleanVarInADomainWithHolesKeepsOnlyItsValues() {
    // The domain of a BooleanVar pruned by the bounds -1..1 of {-1, 1}, which removed nothing, so
    // b in {-1, 1} accepted b = 0.
    IntervalDomain minusOneAndOne = new IntervalDomain(-1, -1);
    minusOneAndOne.unionAdapt(1, 1);
    Store store = new Store();
    BooleanVar b = new BooleanVar(store, "b");
    store.impose(new In(b, minusOneAndOne));
    assertThat(store.consistency()).isTrue();
    assertThat(b.dom()).hasToString("1");

    // The same for a shifted domain: b + 1 in {0, 2} is b in {-1, 1}.
    store = new Store();
    b = new BooleanVar(store, "b");
    store.setLevel(1);
    IntervalDomain zeroAndTwo = new IntervalDomain(0, 0);
    zeroAndTwo.unionAdapt(2, 2);
    b.domain.inShift(store.level, b, zeroAndTwo, -1);
    assertThat(b.dom()).hasToString("1");

    store = new Store();
    b = new BooleanVar(store, "b");
    store.impose(new In(b, minusOneAndOne));
    assertThat(noOfAllSolutionsNoRecord(store, new IntVar[] {b})).isEqualTo(1);
  }

  /** Counts the assignments of vars[i..] that satisfy the relation, given values[0..i). */
  @Test
  void xmulYeqCNegatedWithZeroFactor() {
    // with x = 0 the negation divided c by 0; x * y != c then holds for all y when c != 0 and for
    // no y when c == 0
    for (int c : new int[] {-5, 0}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 0);
      IntVar y = new IntVar(store, "y", -2, 2);
      store.impose(new Not(new XmulYeqC(x, y, c)));
      IntVar[] vars = {x, y};
      int expected = c == 0 ? 0 : 5;
      assertThat(store.consistency() ? countSolutions(store, vars, new Random(c)) : 0)
          .isEqualTo(expected);
    }
  }

  @Test
  void xmulYeqCNotSatisfiedWithNegativeBounds() {
    // -2 * 3 = -6 is possible, but notSatisfied() compared c with min * min and max * max only
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -4, 2);
    IntVar y = new IntVar(store, "y", -4, 4);
    XmulYeqC mul = new XmulYeqC(x, y, -6);
    assertThat(mul.notSatisfied()).isFalse();

    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new XmulYeqC(x, y, -6), b));
    IntVar[] vars = {x, y, b};
    List<int[]> expected = bruteForce(vars, t -> (t[0] * t[1] == -6) == (t[2] == 1));
    assertThat(countSolutions(store, vars, new Random(1))).isEqualTo(expected.size());
  }

  @Test
  void absXeqYWithNegativeY() {
    // |x| = y never holds for a negative y, but satisfied() accepted x = y = -5 and the negation
    // removed -5 and 5 from x
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -5, -5);
    IntVar y = new IntVar(store, "y", -5, -5);
    assertThat(new AbsXeqY(x, y).satisfied()).isFalse();

    for (boolean domainConsistency : new boolean[] {false, true}) {
      store = new Store();
      x = new IntVar(store, "x", -5, 5);
      y = new IntVar(store, "y", -5, -5);
      store.impose(new Not(new AbsXeqY(x, y, domainConsistency)));
      assertThat(store.consistency()).isTrue();
      assertThat(x.getSize()).isEqualTo(11);
    }
  }

  @Test
  void distanceNegatedWithGroundVariables() {
    // with x and y ground the negation removed y - x from x instead of z, and removed the
    // negative x - y from z
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -3, -3);
    IntVar y = new IntVar(store, "y", -2, -2);
    IntVar z = new IntVar(store, "z", -4, 6);
    store.impose(new Not(new Distance(x, y, z)));
    assertThat(store.consistency()).isTrue();
    assertThat(z.dom().contains(1)).isFalse();
    assertThat(z.getSize()).isEqualTo(10);

    // |x - y| != z holds for every x and y when z is negative
    store = new Store();
    x = new IntVar(store, "x", 3, 3);
    y = new IntVar(store, "y", 0, 6);
    z = new IntVar(store, "z", -2, -2);
    store.impose(new Not(new Distance(x, y, z)));
    assertThat(store.consistency()).isTrue();
    assertThat(y.getSize()).isEqualTo(7);
  }

  @Test
  void xdivAndXmodYeqZSatisfiedRoundTowardsZero() {
    // consistency() uses Java division and remainder; satisfied() rounded the quotient down
    for (int a = -6; a <= 6; a++) {
      for (int b = -3; b <= 3; b++) {
        for (int c = -7; c <= 7; c++) {
          Store store = new Store();
          IntVar x = new IntVar(store, a, a);
          IntVar y = new IntVar(store, b, b);
          IntVar z = new IntVar(store, c, c);
          assertThat(new XdivYeqZ(x, y, z).satisfied()).isEqualTo(b != 0 && a / b == c);
          assertThat(new XmodYeqZ(x, y, z).satisfied()).isEqualTo(b != 0 && a % b == c);
        }
      }
    }
  }

  @Test
  void xdivYeqZPrunesUnsupportedDivisorBounds() {
    // 9 div y is in z only for y = 1 and y = 3; the interval rules kept y >= -3
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 9, 9);
    IntVar y = new IntVar(store, "y", -3, 3);
    y.domain.subtractAdapt(0);
    y.refreshBounds();
    y.domain.subtractAdapt(2);
    y.refreshBounds();
    IntVar z = new IntVar(store, "z", -1, -1);
    z.addDom(1, 6);
    z.addDom(9, 9);
    store.impose(new XdivYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isEqualTo(1);
    assertThat(y.max()).isEqualTo(3);
    assertThat(z.min()).isEqualTo(3);
    assertThat(z.max()).isEqualTo(9);
  }

  @Test
  void xmodYeqZPrunesToNegativeDividends() {
    // a remainder of -2 needs a negative x and |y| > 2: x in -8..-2; x kept its positive values
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -9, 1);
    x.addDom(4, 5);
    x.addDom(8, 9);
    IntVar y = new IntVar(store, "y", -3, -1);
    y.addDom(1, 1);
    y.addDom(3, 4);
    IntVar z = new IntVar(store, "z", -2, -2);
    store.impose(new XmodYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(-8);
    assertThat(x.max()).isEqualTo(-2);
    assertThat(y.min()).isEqualTo(-3);
    assertThat(y.max()).isEqualTo(4);
  }

  @Test
  void xexpYeqZBoundsOnWideDomains() {
    // x is too wide for the enumeration of supports until the bounds narrow it: z in 9..30 holds
    // the squares of 3..5 and of -5..-3 and the cube 27, so x is in -5..5 and z in 9..27; then the
    // supports remove -2..2
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1000, 1000);
    IntVar y = new IntVar(store, "y", 2, 3);
    IntVar z = new IntVar(store, "z", 9, 30);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(-5);
    assertThat(x.max()).isEqualTo(5);
    assertThat(z.min()).isEqualTo(9);
    assertThat(z.max()).isEqualTo(27);
    assertThat(x.domain.contains(0)).isFalse();
  }

  @Test
  void xexpYeqZWithInfiniteOrHugePowers() {
    // satisfied() threw for 0 ^ -1 and consistency() threw when x ^ y does not fit in a long
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 0);
    IntVar y = new IntVar(store, "y", -1, -1);
    IntVar z = new IntVar(store, "z", 0, 0);
    assertThat(new XexpYeqZ(x, y, z).satisfied()).isFalse();

    store = new Store();
    x = new IntVar(store, "x", 10, 10);
    y = new IntVar(store, "y", 100, 101);
    z = new IntVar(store, "z", 0, 1000);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    x = new IntVar(store, "x", 2, 10);
    y = new IntVar(store, "y", 2, 100);
    z = new IntVar(store, "z", 0, 1000);
    store.impose(new XexpYeqZ(x, y, z));
    IntVar[] vars = {x, y, z};
    List<int[]> expected = bruteForce(vars, t -> Math.pow(t[0], t[1]) == t[2]);
    assertThat(countSolutions(store, vars, new Random(1))).isEqualTo(expected.size());
  }

  @Test
  void xexpYeqZFixedExponentIsDomainConsistent() {
    // a fixed exponent n > 0 with x^n increasing on x (n odd, or x >= 0) has its own propagator;
    // at every fixpoint x and z must hold exactly the values that occur in solutions
    Random random = new Random(7);
    for (int instance = 0; instance < 400; instance++) {
      Store store = new Store();
      int n = 1 + random.nextInt(5);
      int xLo = random.nextBoolean() ? 0 : -8;
      IntVar x = randomVar(store, "x", xLo, 8, random);
      IntVar y = new IntVar(store, "y", n, n);
      int zRange = random.nextInt(3) == 0 ? 40 : 700;
      IntVar z = randomVar(store, "z", -zRange, zRange, random);
      IntVar[] vars = {x, y, z};
      List<int[]> expected = bruteForce(vars, t -> Math.pow(t[0], t[1]) == t[2]);

      store.impose(new XexpYeqZ(x, y, z));
      boolean consistent = store.consistency();
      assertThat(consistent).as("instance %d", instance).isEqualTo(!expected.isEmpty());
      if (consistent && ((n & 1) == 1 || xLo >= 0)) {
        assertThat(valuesOf(x))
            .as("x, instance %d", instance)
            .containsExactly(expected.stream().mapToInt(t -> t[0]).distinct().sorted().toArray());
        assertThat(valuesOf(z))
            .as("z, instance %d", instance)
            .containsExactly(expected.stream().mapToInt(t -> t[2]).distinct().sorted().toArray());
      }
      if (consistent) {
        assertThat(countSolutions(store, vars, random))
            .as("instance %d", instance)
            .isEqualTo(expected.size());
      }
    }
  }

  @Test
  void xexpYeqZFixedExponentNearIntLimits() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 2000);
    IntVar y = new IntVar(store, "y", 3, 3);
    IntVar z = new IntVar(store, "z", IntDomain.MIN_INT, IntDomain.MAX_INT);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    long r = x.max();
    assertThat(r * r * r).isLessThanOrEqualTo(IntDomain.MAX_INT);
    assertThat((r + 1) * (r + 1) * (r + 1)).isGreaterThan(IntDomain.MAX_INT);
    assertThat(z.max()).isEqualTo((int) (r * r * r));
    assertThat(z.getSize()).isEqualTo(x.getSize());

    store = new Store();
    x = new IntVar(store, "x", -2000, 2000);
    y = new IntVar(store, "y", 3, 3);
    z = new IntVar(store, "z", -1000000, 1000000);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().toString()).isEqualTo("{-100..100}");
    assertThat(z.getSize()).isEqualTo(201);
    assertThat(z.min()).isEqualTo(-1000000);

    store = new Store();
    x = new IntVar(store, "x", 813, 2000);
    y = new IntVar(store, "y", 3, 3);
    z = new IntVar(store, "z", 0, IntDomain.MAX_INT);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isFalse();

    // z holds no cube between the cubes of the bounds of x
    store = new Store();
    x = new IntVar(store, "x", 2, 3);
    y = new IntVar(store, "y", 3, 3);
    z = new IntVar(store, "z", 12, 12);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    x = new IntVar(store, "x", 2, 3);
    y = new IntVar(store, "y", 40, 40);
    z = new IntVar(store, "z", IntDomain.MIN_INT, IntDomain.MAX_INT);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isFalse();
  }

  private static int countLinearSolutions(
      IntVar[] vars, int[] weights, String rel, int b, int[] values, int i) {
    if (i == vars.length) {
      int sum = 0;
      for (int j = 0; j < vars.length; j++) {
        sum += weights[j] * values[j];
      }
      return switch (rel) {
        case "==" -> sum == b ? 1 : 0;
        case "<=" -> sum <= b ? 1 : 0;
        case "<" -> sum < b ? 1 : 0;
        case "!=" -> sum != b ? 1 : 0;
        case ">" -> sum > b ? 1 : 0;
        default -> sum >= b ? 1 : 0;
      };
    }
    for (int j = 0; j < i; j++) {
      if (vars[j] == vars[i]) {
        // a repeated variable takes the value it already has
        values[i] = values[j];
        return countLinearSolutions(vars, weights, rel, b, values, i + 1);
      }
    }
    int count = 0;
    for (ValueEnumeration e = vars[i].dom().valueEnumeration(); e.hasMoreElements(); ) {
      values[i] = e.nextElement();
      count += countLinearSolutions(vars, weights, rel, b, values, i + 1);
    }
    return count;
  }

  private static IntVar rectangleVar(Store store, Random random, int min, int max) {
    IntVar v = new IntVar(store);
    for (int value = min; value <= max; value++) {
      if (random.nextInt(3) != 0) {
        v.addDom(value, value);
      }
    }
    if (v.dom().isEmpty()) {
      v.addDom(min, min);
    }
    return v;
  }

  // GCC(x, counters) reads its counted values from the domains of x, so once x was ground it could
  // not be created; GCC(x, counters, firstValue) names the counted values instead.
  @Test
  void testGccWithFirstValueAndGroundedVariables() {

    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 1, 1), new IntVar(store, "x1", 1, 1), new IntVar(store, "x2", 1, 2)
    };
    IntVar[] counters = {
      new IntVar(store, "c0", 0, 3), new IntVar(store, "c1", 0, 3), new IntVar(store, "c2", 0, 3)
    };

    assertThatThrownBy(() -> new GCC(x, counters)).isInstanceOf(IllegalArgumentException.class);
    store.impose(new GCC(x, counters, 0));

    // c0 = 0, and x2 = 1 (c1 = 3, c2 = 0) or x2 = 2 (c1 = 2, c2 = 1)
    assertThat(noOfAllSolutions(store, x, counters)).isEqualTo(2);
  }

  // An implication whose conclusion holds holds whatever its condition is, but Implies and IfThen
  // reported satisfied() only with the condition true: a reification of one stayed open, and after
  // its b was fixed to 0 during search (rewritten to the negation) nothing failed although the
  // conclusion, 2 x2 + 2 x3 - 2 x0 != -1, always holds (WakeUpFixpointTest seed 4624408).
  @Test
  void testReifiedImplicationWithAConclusionThatHoldsIsTrue() {

    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -1, 2);
    IntVar x2 = new IntVar(store, "x2", 0, 6);
    IntVar x3 = new IntVar(store, "x3", -2, 3);
    IntVar[] v = {x2, x3, x0};
    int[] w = {2, 2, -2};
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar r = new IntVar(store, "r", 0, 1);
    store.impose(new Reified(new Implies(b, new LinearInt(v, w, "!=", -1)), r));
    IntVar c = new IntVar(store, "c", 0, 1);
    IntVar s = new IntVar(store, "s", 0, 1);
    store.impose(new Reified(new IfThen(new XeqC(c, 1), new LinearInt(v, w, "!=", -1)), s));
    assertThat(store.consistency()).isTrue();

    assertThat(r.singleton(1)).isTrue();
    assertThat(s.singleton(1)).isTrue();
  }

  // IfThenElse decided its condition from a branch that cannot hold only when imposed itself, so a
  // reification with b = 1, rewritten to its nested constraint during search, missed that the then
  // branch (2 x3 + 2 x2 - 2 x1 = -1, odd) never holds while the condition holds
  // (WakeUpFixpointTest seed 3418738).
  @Test
  void testReifiedIfThenElseDecidesTheConditionFromABranchThatCannotHold() {

    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -2, 4);
    IntVar x1 = new IntVar(store, "x1", -1, 2);
    IntVar x2 = new IntVar(store, "x2", -2, 1);
    IntVar x3 = new IntVar(store, "x3", 0, 0);
    x3.addDom(2, 3);
    IntVar b0 = new IntVar(store, "b0", 0, 1);
    IntVar b1 = new IntVar(store, "b1", 0, 1);
    IntVar b2 = new IntVar(store, "b2", 0, 1);
    IntVar r = new IntVar(store, "r", 0, 1);
    store.impose(
        new Reified(
            new IfThenElse(
                new SumInt(new IntVar[] {x0, x2}, "!=", x3),
                new LinearInt(new IntVar[] {x3, x2, x1}, new int[] {2, 2, -2}, "==", -1),
                new OrBoolVector(new IntVar[] {b1, b0}, b2)),
            r));
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    r.domain.in(store.level, r, 1, 1);
    assertThat(store.consistency()).isTrue();

    // the condition must fail, x0 + x2 = x3, which x0 = -2 cannot satisfy
    assertThat(x0.min()).isEqualTo(-1);
  }

  // IfThenElseBool decided the condition from a branch that cannot hold only when imposed, so a
  // Reified with b = 1 left it open; its negation and satisfied() missed the case of both
  // branches being equal (ComposedTightnessTest)
  @Test
  void testNestedIfThenElseBoolDecidesTheConditionAndBothBranches() {
    Store store = new Store();
    BooleanVar c = new BooleanVar(store, "c");
    BooleanVar t = new BooleanVar(store, "t");
    BooleanVar e = new BooleanVar(store, "e");
    IntVar r = new IntVar(store, "r", 0, 1);
    store.impose(new Reified(new IfThenElseBool(c, t, e), r));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    r.domain.in(store.level, r, 1, 1);
    t.domain.in(store.level, t, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(c.max()).isZero();
    assertThat(e.min()).isOne();

    Store s2 = new Store();
    BooleanVar c2 = new BooleanVar(s2, "c");
    BooleanVar t2 = new BooleanVar(s2, "t", 1, 1);
    BooleanVar e2 = new BooleanVar(s2, "e", 1, 1);
    IntVar r2 = new IntVar(s2, "r", 0, 1);
    s2.impose(new Reified(new IfThenElseBool(c2, t2, e2), r2));
    assertThat(s2.consistency()).isTrue();
    // both branches hold, so the constraint holds whatever the condition
    assertThat(r2.min()).isOne();

    Store s3 = new Store();
    BooleanVar c3 = new BooleanVar(s3, "c");
    BooleanVar t3 = new BooleanVar(s3, "t", 1, 1);
    BooleanVar e3 = new BooleanVar(s3, "e");
    IntVar r3 = new IntVar(s3, "r", 0, 0);
    s3.impose(new Reified(new IfThenElseBool(c3, t3, e3), r3));
    assertThat(s3.consistency()).isTrue();
    // the negation needs c = 0 and e = 0 once the then branch holds
    assertThat(c3.max()).isZero();
    assertThat(e3.max()).isZero();
  }

  // CountBounds.satisfied() asked for every variable to be decided, so a reification did not see
  // that a count whose fixed occurrences reach lb and whose possible ones stay within ub holds;
  // its negation did not prune (ComposedTightnessTest)
  @Test
  void testReifiedCountBoundsIsTrueOnceEveryCountFits() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 2);
    IntVar x1 = new IntVar(store, "x1", -2, -2);
    x1.addDom(1, 2);
    IntVar x2 = new IntVar(store, "x2", 0, 2);
    IntVar r = new IntVar(store, "r", 0, 1);
    // x1 cannot be 0, so at most two zeros
    store.impose(new Reified(new CountBounds(new IntVar[] {x0, x1, x2}, 0, 0, 2), r));
    assertThat(store.consistency()).isTrue();
    assertThat(r.min()).isOne();

    Store s2 = new Store();
    IntVar y0 = new IntVar(s2, "y0", 0, 0);
    IntVar y1 = new IntVar(s2, "y1", 0, 2);
    IntVar y2 = new IntVar(s2, "y2", 1, 2);
    IntVar r2 = new IntVar(s2, "r", 0, 0);
    // not (count = 1): with one zero fixed and at most two possible the count must be 2
    s2.impose(new Reified(new CountBounds(new IntVar[] {y0, y1, y2}, 0, 1, 1), r2));
    assertThat(s2.consistency()).isTrue();
    assertThat(y1.max()).isZero();
  }

  // The negation of AtMost (at least counter + 1 values) woke only on GROUND, so a bound that
  // removed the value from a variable left the last candidate unfixed (WakeUpFixpointTest seed
  // 2154389).
  @Test
  void testNegatedAtMostWakesWhenAVariableLosesTheValue() {

    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -1, 4);
    IntVar x1 = new IntVar(store, "x1", -2, 4);
    IntVar x2 = new IntVar(store, "x2", 0, 0);
    IntVar r = new IntVar(store, "r", 0, 1);
    store.impose(new Reified(new AtMost(new IntVar[] {x2, x0, x1}, 0, 4), r));
    assertThat(store.consistency()).isTrue();

    store.setLevel(store.level + 1);
    r.domain.in(store.level, r, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(x0.max()).isEqualTo(4);

    store.setLevel(store.level + 1);
    x1.domain.in(store.level, x1, -2, 2);
    assertThat(store.consistency()).isTrue();

    // x0 is the only variable left that can be 4
    assertThat(x0.singleton(4)).isTrue();
  }

  // GCC drops the counters of values no variable can take; with none left, toString read
  // counters[-1] (LCG fuzz, a model grounded at impose).
  @Test
  void testGccWithoutACounterOfAReachableValue() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 5, 6)};
    IntVar[] counters = {new IntVar(store, "c0", 0, 1), new IntVar(store, "c1", 0, 1)};
    GCC gcc = new GCC(x, counters, 0);

    assertThat(gcc.toString()).contains("GCC ([x0::{5..6}], [])");
    store.impose(gcc);

    // x0 can take only the counted values 0 and 1
    assertThat(store.consistency()).isFalse();
  }

  // GCC computed its counted values again at impose, so a variable ground between creating the
  // constraint and imposing it made impose throw IllegalArgumentException.
  @Test
  void testGccWithVariablesGroundBeforeImpose() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 0, 2)};
    IntVar[] counters = {
      new IntVar(store, "c0", 0, 2), new IntVar(store, "c1", 0, 2), new IntVar(store, "c2", 0, 2)
    };
    GCC gcc = new GCC(x, counters);
    for (IntVar v : x) {
      v.domain.in(store.level, v, 1, 1);
    }
    store.impose(gcc);

    assertThat(noOfAllSolutions(store, x, counters)).isEqualTo(1);
    assertThat(counters[1].value()).isEqualTo(2);
  }

  // CostRegular dropped the changes queued between impose and its first consistency call, so
  // values removed then still labelled edges and a wrong cost was accepted.
  @Test
  void testCostRegularWithVariablesGroundAfterImpose() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 2)};
    IntVar cost = new IntVar(store, "cost", -3, 8);
    int[][] delta = {{1, 0, 0}, {0, 0, 1}};
    int[][][] costs = {{{2, -2, 3}, {1, -2, 3}}};
    store.impose(new CostRegular(x, delta, 0, 0, new int[] {0, 1}, costs, cost));
    x[0].domain.in(store.level, x[0], 0, 0);
    cost.domain.in(store.level, cost, -2, -2);

    // label 0 from the initial state costs 2
    assertThat(noOfAllSolutions(store, x, new IntVar[] {cost})).isZero();
  }

  // CostRegular unfolded its automaton by enumerating every value of each domain to keep those of
  // the alphabet: over MIN_INT..MAX_INT (var int in FlatZinc) that is about 4 * 10^9 values per
  // variable, seconds for each variable before anything was pruned.
  @Test
  void costRegularOverUnboundedVariablesUnfoldsOnlyItsAlphabet() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, IntDomain.MIN_INT, IntDomain.MAX_INT);
    }
    IntVar cost = new IntVar(store, "cost", 0, 100);
    // symbols 1 and 2; the words with an odd number of 2s; costs by state and symbol
    int[][] transition = {{0, 1}, {1, 0}};
    int[][] costs = {{1, 3}, {2, 5}};
    long solutions =
        assertTimeoutPreemptively(
            Duration.ofSeconds(2),
            () -> {
              store.impose(new CostRegular(x, transition, 1, 0, new int[] {1}, costs, cost));
              return noOfAllSolutions(store, x, new IntVar[] {cost});
            });
    assertThat(solutions).isEqualTo(4);
  }

  // Knapsack found the ground instance inconsistent at impose but still registered for
  // removeLevelLate, which then threw NullPointerException on backtracking.
  @Test
  void testKnapsackInconsistentAtImposeBacktracks() {

    Store store = new Store();
    IntVar[] quantity = {new IntVar(store, "q0", 1, 1), new IntVar(store, "q1", 0, 2)};
    IntVar capacity = new IntVar(store, "capacity", 1, 1);
    IntVar profit = new IntVar(store, "profit", 2, 2);
    store.impose(new Knapsack(new int[] {2, 1}, new int[] {2, 2}, quantity, capacity, profit));

    assertThat(noOfAllSolutions(store, quantity, new IntVar[] {capacity, profit})).isZero();
  }

  /**
   * Imposes a wrapper around And(x0 {@literal <} x1, x0 = x1) with x0 in 0..1 and x1 in 0..2 and
   * the constants 0 and 1, and runs the root consistency. One pass of the And fixes x0 = x1 = 1, so
   * only a second pass, started by the variable events the wrapper forwards, finds the conflict.
   */
  private static boolean consistentWithNestedAnd(
      BiFunction<PrimitiveConstraint, IntVar[], Constraint> wrapper) {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 1);
    IntVar x1 = new IntVar(store, "x1", 0, 2);
    IntVar[] zeroOne = {new IntVar(store, "zero", 0, 0), new IntVar(store, "one", 1, 1)};
    store.impose(wrapper.apply(new And(new XltY(x0, x1), new XeqY(x0, x1)), zeroOne));
    return store.consistency();
  }

  @Test
  void impliesForwardsVariableEventsToNestedConstraint() {
    assertThat(consistentWithNestedAnd((and, b) -> new And(new PrimitiveConstraint[] {and})))
        .isFalse();
    assertThat(consistentWithNestedAnd((and, b) -> new Implies(b[1], and))).isFalse();
  }

  // Implies(b, x != y) woke on every domain change of x and y, since its satisfied() check uses
  // the events that decide x != y, while its propagation and the check that sets b = 0 only need
  // x or y fixed. On crossword models with thousands of such constraints per letter this was most
  // of the search time.
  @Test
  void impliesWakesOnlyOnTheEventsOfItsPropagation() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 5);
    IntVar y = new IntVar(store, "y", 1, 5);
    IntVar b = new IntVar(store, "b", 0, 1);
    Implies implies = new Implies(b, new XneqY(x, y));
    assertThat(implies.getConsistencyPruningEvent(x)).isEqualTo(IntDomain.GROUND);
    assertThat(implies.getConsistencyPruningEvent(y)).isEqualTo(IntDomain.GROUND);
    assertThat(implies.getConsistencyPruningEvent(b)).isEqualTo(IntDomain.GROUND);
    assertThat(new Implies(b, new XltY(x, y)).getConsistencyPruningEvent(x))
        .isEqualTo(IntDomain.BOUND);
    store.impose(implies);
    assertThat(store.consistency()).isTrue();
    store.impose(new XeqC(x, 3));
    store.impose(new XeqC(y, 3));
    assertThat(store.consistency()).isTrue();
    assertThat(b.max()).isZero();
  }

  // Implies(b, x >= 6) woke only on c's own consistency event, GROUND for XgteqC, so x <= 5 did
  // not set b = 0 until x was fixed; a reification set it at once
  @Test
  void impliesSetsItsBooleanFalseAsSoonAsItsConstraintFails() {
    Random random = new Random(20261027);
    for (int trial = 0; trial < 300; trial++) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 9);
      IntVar y = new IntVar(store, "y", 0, 9);
      IntVar b = new IntVar(store, "b", 0, 1);
      int c = random.nextInt(10);
      PrimitiveConstraint nested =
          switch (random.nextInt(6)) {
            case 0 -> new XgteqC(x, c);
            case 1 -> new XlteqC(x, c);
            case 2 -> new XltY(x, y);
            case 3 -> new XlteqY(x, y);
            case 4 -> new LinearInt(new IntVar[] {x, y}, new int[] {1, 2}, "<=", c);
            default -> new XneqY(x, y);
          };
      store.impose(new Implies(b, nested));
      assertThat(store.consistency()).isTrue();
      store.setLevel(1);
      int lo = random.nextInt(10);
      int hi = lo + random.nextInt(10 - lo);
      x.domain.in(1, x, lo, hi);
      if (random.nextBoolean()) {
        int v = random.nextInt(10);
        y.domain.in(1, y, v, v);
      }
      assertThat(store.consistency()).isTrue();
      if (nested.notSatisfied()) {
        assertThat(b.max()).as("trial %d, %s, x = %s, y = %s", trial, nested, x, y).isZero();
      }
    }
  }

  @Test
  void impliesOfPrimitiveConstraintsMatchesBruteForce() {
    Random random = new Random(47);
    for (int trial = 0; trial < 300; trial++) {
      Store store = new Store();
      IntVar[] x = new IntVar[4];
      for (int i = 0; i < x.length; i++) {
        int min = random.nextInt(4);
        x[i] = new IntVar(store, "x" + i, min, min + 1 + random.nextInt(3));
        if (random.nextBoolean()) {
          x[i].domain.inComplement(store.level, x[i], min + 1);
        }
      }
      IntVar[] b = new IntVar[3];
      List<Predicate<int[]>> parts = new ArrayList<>();
      for (int k = 0; k < b.length; k++) {
        b[k] = new IntVar(store, "b" + k, 0, 1);
        int i = random.nextInt(4);
        int j = (i + 1 + random.nextInt(3)) % 4;
        int c = random.nextInt(5);
        int bi = 4 + k;
        PrimitiveConstraint nested;
        Predicate<int[]> holds;
        switch (random.nextInt(6)) {
          case 0 -> {
            nested = new XneqY(x[i], x[j]);
            holds = a -> a[i] != a[j];
          }
          case 1 -> {
            nested = new XeqY(x[i], x[j]);
            holds = a -> a[i] == a[j];
          }
          case 2 -> {
            nested = new XltY(x[i], x[j]);
            holds = a -> a[i] < a[j];
          }
          case 3 -> {
            nested = new XplusCeqZ(x[i], c - 2, x[j]);
            holds = a -> a[i] + c - 2 == a[j];
          }
          case 4 -> {
            nested = new XneqC(x[i], c);
            holds = a -> a[i] != c;
          }
          default -> {
            nested = new LinearInt(new IntVar[] {x[i], x[j]}, new int[] {1, 2}, "!=", c + 3);
            holds = a -> a[i] + 2 * a[j] != c + 3;
          }
        }
        store.impose(new Implies(b[k], nested));
        parts.add(a -> a[bi] == 0 || holds.test(a));
      }
      IntVar[] all = Stream.concat(Arrays.stream(x), Arrays.stream(b)).toArray(IntVar[]::new);
      int expected = bruteForce(all, a -> parts.stream().allMatch(p -> p.test(a))).size();
      List<IntVar> order = new ArrayList<>(Arrays.asList(all));
      Collections.shuffle(order, random);
      assertThat(countSolutions(store, order.toArray(new IntVar[0]), random))
          .as("trial %d", trial)
          .isEqualTo(expected);
    }
  }

  @Test
  void negatedImpliesFixesItsVariableBeforeNegatingTheConstraint() {
    // not(b => (b = 1 <=> b)) has no solution; the reification is decided only once b is fixed
    Store store = new Store();
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Not(new Implies(b, new Reified(new XeqC(b, 1), b))));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void nestedXorForwardsVariableEventsToNestedConstraint() {
    assertThat(consistentWithNestedAnd((and, b) -> new Reified(new Xor(and, b[0]), b[1])))
        .isFalse();
    assertThat(consistentWithNestedAnd((and, b) -> new Not(new Not(new Xor(and, b[0]))))).isFalse();
  }

  @Test
  void conditionalForwardsVariableEventsToNestedConstraint() {
    assertThat(
            consistentWithNestedAnd(
                (and, b) -> new Conditional(new IntVar[] {b[1]}, new PrimitiveConstraint[] {and})))
        .isFalse();
  }

  @Test
  void negatedIfThenReachesFixpoint() {
    // not(x0 = 0 and x1 = 0 => x0 = x1): the condition fixes x0 = x1 = 0 after the negated
    // consequence has run, so the negated consequence must run again and fail
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 1);
    IntVar x1 = new IntVar(store, "x1", 0, 1);
    store.impose(new Not(new IfThen(new And(new XeqC(x0, 0), new XeqC(x1, 0)), new XeqY(x0, x1))));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void ifThenElseReachesFixpoint() {
    // the false branch rules out its side of the condition, then the other branch fixes the
    // condition's variables to the side that was ruled out
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 1);
    IntVar x1 = new IntVar(store, "x1", 0, 1);
    IntVar zero = new IntVar(store, "zero", 0, 0);
    PrimitiveConstraint both = new And(new XeqC(x0, 1), new XeqC(x1, 1));
    store.impose(new IfThenElse(new XeqY(x0, x1), new XeqC(zero, 1), both));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    x0 = new IntVar(store, "x0", 0, 1);
    x1 = new IntVar(store, "x1", 0, 1);
    zero = new IntVar(store, "zero", 0, 0);
    both = new And(new XeqC(x0, 1), new XeqC(x1, 1));
    store.impose(new IfThenElse(new XneqY(x0, x1), both, new XeqC(zero, 1)));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void imposedIfThenAndIfThenElseAreSatisfiedWhenTheirRelationHolds() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 1);
    IntVar y = new IntVar(store, "y", 1, 1);
    IfThen ifThen = new IfThen(new XeqC(x, 1), new XeqC(y, 1));
    IfThenElse ifThenElse = new IfThenElse(new XeqC(x, 1), new XeqC(y, 1), new XeqC(y, 0));
    store.impose(ifThen);
    store.impose(ifThenElse);
    int constraints = store.numberConstraints();
    assertThat(ifThen.satisfied()).isTrue();
    assertThat(ifThenElse.satisfied()).isTrue();
    // satisfied() only answers; it does not impose the branch
    assertThat(ifThenElse.satisfied()).isTrue();
    assertThat(store.numberConstraints()).isEqualTo(constraints);
  }

  @Test
  void ifThenPropagatesWithoutImposingItsParts() {
    // x = 1 => (y = 1 or z = 1), decided at a search level: the consequence is propagated in
    // place, and after backtracking all solutions are found again
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar z = new IntVar(store, "z", 0, 1);
    store.impose(new IfThen(new XeqC(x, 1), new Or(new XeqC(y, 1), new XeqC(z, 1))));
    int constraints = store.numberConstraints();
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    x.domain.in(store.level, x, 1, 1);
    z.domain.in(store.level, z, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(y.value()).isEqualTo(1);
    assertThat(store.numberConstraints()).isEqualTo(constraints);
    store.removeLevel(1);
    store.setLevel(0);
    assertThat(countSolutions(store, new IntVar[] {x, y, z}, new Random(1))).isEqualTo(7);
  }

  @Test
  void channelsAreSatisfiedWhenTheirRelationHolds() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 2, 2);
    IntVar[] b = {new IntVar(store, "b0", 0, 0), new IntVar(store, "b1", 1, 1)};
    assertThat(new ChannelReif(x, b, new int[] {1, 2}).satisfied()).isTrue();
    assertThat(new ChannelReif(x, b, new int[] {2, 1}).satisfied()).isFalse();
    assertThat(new ChannelImply(x, b, new int[] {1, 2}).satisfied()).isTrue();
    assertThat(new ChannelImply(x, b, new int[] {2, 1}).satisfied()).isFalse();

    IntVar three = new IntVar(store, "three", 3, 3);
    IntVar[] zeros = {new IntVar(store, "z0", 0, 0), new IntVar(store, "z1", 0, 0)};
    assertThat(new ChannelReif(three, zeros, new int[] {1, 2}).satisfied()).isTrue();
    assertThat(new ChannelImply(three, zeros, new int[] {1, 2}).satisfied()).isTrue();
  }

  /** Counts all solutions, labelling the variables in the given order. */
  private static int countInOrder(Store store, IntVar... vars) {
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.labeling(store, new SimpleSelect<>(vars, null, new IndomainMin<>()));
    return search.getSolutionListener().solutionsNo();
  }

  @Test
  void testNegatedEqBoolKeepsAllSolutions() {
    // not(eqBool(x, r)) holds for exactly the half of the 16 assignments where r differs from
    // "all x are equal"; the negation used to force the wrong values
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    IntVar r = new IntVar(store, "r", 0, 1);
    store.impose(new Not(new EqBool(x, r)));
    assertThat(countInOrder(store, x[0], x[1], x[2], r)).isEqualTo(8);

    // with x0 = 0 and the result 0, the negation needs all equal: x1 = x2 = 0 only
    Store store2 = new Store();
    IntVar[] y = {
      new IntVar(store2, "y0", 0, 0), new IntVar(store2, "y1", 0, 1), new IntVar(store2, "y2", 0, 1)
    };
    IntVar b = new IntVar(store2, "b", 0, 1);
    IntVar r2 = new IntVar(store2, "r2", 0, 0);
    store2.impose(new Reified(new EqBool(y, r2), b));
    // b = 1 needs y not all equal (3 assignments), b = 0 needs all equal (1 assignment)
    assertThat(countInOrder(store2, b, y[1], y[2])).isEqualTo(4);
  }

  @Test
  void testEqBoolDecomposition() {
    // the decomposition put every pair at index 0 and left a null in And
    for (int n = 1; n <= 4; n++) {
      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 1);
      }
      IntVar r = new IntVar(store, "r", 0, 1);
      store.imposeDecomposition(new EqBool(x, r));
      IntVar[] all = Arrays.copyOf(x, n + 1);
      all[n] = r;
      assertThat(store.consistency()).isTrue();
      store.setLevel(1);
      for (IntVar v : x) {
        v.domain.in(store.level, v, 0, 0);
      }
      assertThat(store.consistency()).isTrue();
      assertThat(r.singleton(1)).as("n = " + n).isTrue();
      store.removeLevel(1);
      store.setLevel(0);
      // one solution per assignment of x, with r = 1 exactly when all x are equal
      assertThat(countInOrder(store, all)).as("n = " + n).isEqualTo(1 << n);
    }
  }

  @Test
  void testIfThenBoolSatisfied() {
    // satisfied() and notSatisfied() of (x => y) <=> z on every ground assignment
    for (int t = 0; t < 8; t++) {
      Store store = new Store();
      int xv = t >> 2;
      int yv = (t >> 1) & 1;
      int zv = t & 1;
      IfThenBool c =
          new IfThenBool(
              new IntVar(store, "x", xv, xv),
              new IntVar(store, "y", yv, yv),
              new IntVar(store, "z", zv, zv));
      boolean holds = (xv == 0 || yv == 1) == (zv == 1);
      assertThat(c.satisfied()).as("x=%d y=%d z=%d", xv, yv, zv).isEqualTo(holds);
      assertThat(c.notSatisfied()).as("x=%d y=%d z=%d", xv, yv, zv).isEqualTo(!holds);
    }
  }

  @Test
  void testIfThenElseBoolSatisfied() {
    // satisfied() of an imposed IfThenElseBool used to remove the constraint, impose a
    // replacement and answer false whenever the condition was ground
    for (int t = 0; t < 8; t++) {
      Store store = new Store();
      int cv = t >> 2;
      int tv = (t >> 1) & 1;
      int ev = t & 1;
      BooleanVar cond = new BooleanVar(store, "c", cv, cv);
      BooleanVar thenVar = new BooleanVar(store, "t", tv, tv);
      BooleanVar elseVar = new BooleanVar(store, "e", ev, ev);
      IfThenElseBool c = new IfThenElseBool(cond, thenVar, elseVar);
      boolean holds = cv == 1 ? tv == 1 : ev == 1;
      store.impose(c);
      int constraints = store.numberConstraints();
      assertThat(c.satisfied()).as("c=%d t=%d e=%d", cv, tv, ev).isEqualTo(holds);
      assertThat(c.notSatisfied()).as("c=%d t=%d e=%d", cv, tv, ev).isEqualTo(!holds);
      assertThat(store.numberConstraints()).isEqualTo(constraints);
      assertThat(store.consistency()).isEqualTo(holds);
    }
  }

  @Test
  void testBoolVectorsUnderIfThenAfterBacktracking() {
    // IfThen imposes its consequence at a search level; that used to re-create the backtrackable
    // position of AndBoolVector, OrBoolVector and BoolClause, which was emptied on backtracking
    // while the consequence was still nested in IfThen (ArrayIndexOutOfBoundsException)
    for (int kind = 0; kind < 3; kind++) {
      Store store = new Store();
      IntVar b = new IntVar(store, "b", 0, 1);
      IntVar[] x = new IntVar[3];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 1);
      }
      IntVar r = new IntVar(store, "r", 0, 1);
      PrimitiveConstraint consequence =
          switch (kind) {
            case 0 -> new AndBoolVector(x, r);
            case 1 -> new OrBoolVector(x, r);
            default -> new BoolClause(x, new IntVar[] {r});
          };
      store.impose(new IfThen(new XeqC(b, 1), consequence));
      // b = 0: all 16 assignments; b = 1: 8 for AndBoolVector and OrBoolVector, 15 for the clause
      int expected = 16 + (kind == 2 ? 15 : 8);
      assertThat(countInOrder(store, b, x[0], x[1], x[2], r))
          .as("kind " + kind)
          .isEqualTo(expected);
      // and again with b = 1 tried first, so the nested constraint is used after backtracking
      store = new Store();
      IntVar nb = new IntVar(store, "nb", 0, 1);
      IntVar[] y = new IntVar[3];
      for (int i = 0; i < y.length; i++) {
        y[i] = new IntVar(store, "y" + i, 0, 1);
      }
      IntVar s = new IntVar(store, "s", 0, 1);
      consequence =
          switch (kind) {
            case 0 -> new AndBoolVector(y, s);
            case 1 -> new OrBoolVector(y, s);
            default -> new BoolClause(y, new IntVar[] {s});
          };
      store.impose(new IfThen(new XeqC(nb, 0), consequence));
      assertThat(countInOrder(store, nb, y[0], y[1], y[2], s))
          .as("kind " + kind)
          .isEqualTo(expected);
    }
  }

  @Test
  void testBoolVectorsReimposedAfterBacktrackingFromTheirFirstImpose() {
    // the other order: first imposed at a search level, backtracked, imposed again
    for (int kind = 0; kind < 3; kind++) {
      Store store = new Store();
      IntVar[] x = new IntVar[3];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 1);
      }
      IntVar r = new IntVar(store, "r", 0, 1);
      PrimitiveConstraint c =
          switch (kind) {
            case 0 -> new AndBoolVector(x, r);
            case 1 -> new OrBoolVector(x, r);
            default -> new BoolClause(x, new IntVar[] {r});
          };
      store.setLevel(1);
      store.impose(c);
      assertThat(store.consistency()).isTrue();
      store.removeLevel(1);
      store.setLevel(1);
      store.impose(c);
      int expected = kind == 2 ? 15 : 8;
      assertThat(countInOrder(store, x[0], x[1], x[2], r)).as("kind " + kind).isEqualTo(expected);
    }
  }

  // NoGood watched a repeated variable as if it were two, so a no-good that can never match (one
  // variable with two values) removed a value, and one with a repeated value threw
  // IllegalStateException.
  @Test
  void testNoGoodWithRepeatedVariable() {

    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 1, 3);
    store.impose(new NoGood(new IntVar[] {x, y, y}, new int[] {3, 1, 2}));

    assertThat(noOfAllSolutions(store, new IntVar[] {x, y})).isEqualTo(12);

    store = new Store();
    x = new IntVar(store, "x", 0, 3);
    y = new IntVar(store, "y", 0, 3);
    store.impose(new NoGood(new IntVar[] {x, x, y}, new int[] {1, 1, 1}));

    assertThat(noOfAllSolutions(store, new IntVar[] {x, y})).isEqualTo(15);
  }

  // ElementBool never restricted the value variable to 0..1, so value 2 was accepted once the
  // value variable had 1 as its minimum.
  @Test
  void testElementBoolValueOutsideZeroOne() {

    Store store = new Store();
    IntVar index = new IntVar(store, "index", 1, 3);
    IntVar value = new IntVar(store, "value", 1, 2);
    store.impose(new ElementBool(index, new int[] {1, 1, 0}, value, 0));

    assertThat(noOfAllSolutions(store, new IntVar[] {index, value})).isEqualTo(2);
  }

  // Sum stopped propagating after changing the sum, so when the sum variable was also summed and
  // became ground by that change the wrong value was accepted.
  @Test
  void testSumWithSumVariableInList() {

    Store store = new Store();
    IntVar a = new IntVar(store, "a", -2, -2);
    IntVar b = new IntVar(store, "b", 0, 0);
    IntVar c = new IntVar(store, "c", -2, 3);
    // a + b + c = c needs a + b = 0
    store.impose(new Sum(new IntVar[] {a, b, c}, c));

    assertThat(noOfAllSolutions(store, new IntVar[] {a, b, c})).isZero();
  }

  // MaxSimple and MinSimple reported satisfied() when both arguments were on the right side of the
  // result, without checking that one of them is equal to it.
  @Test
  void testMaxSimpleMinSimpleSatisfied() {

    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", -2, -1);
    IntVar x2 = new IntVar(store, "x2", -2, -1);
    IntVar m = new IntVar(store, "m", -1, -1);
    MaxSimple max = new MaxSimple(x1, x2, m);
    assertThat(max.satisfied()).isFalse();
    x2.domain.in(store.level, x2, -1, -1);
    assertThat(max.satisfied()).isTrue();

    store = new Store();
    x1 = new IntVar(store, "x1", 2, 3);
    x2 = new IntVar(store, "x2", 2, 3);
    m = new IntVar(store, "m", 2, 2);
    MinSimple min = new MinSimple(x1, x2, m);
    assertThat(min.satisfied()).isFalse();
    x1.domain.in(store.level, x1, 2, 2);
    assertThat(min.satisfied()).isTrue();
  }

  // CountValuesBounds.satisfied() counted only the ground variables, so it held while variables
  // that may still take a value could exceed its upper bound.
  @Test
  void testCountValuesBoundsSatisfied() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 2, 2), new IntVar(store, "x1", 0, 2)};
    CountValuesBounds count =
        new CountValuesBounds(x, new int[] {0, 1}, new int[] {1, 1}, new int[] {0, 2});
    // x1 = 2 counts 2 twice
    assertThat(count.satisfied()).isFalse();
    x[1].domain.in(store.level, x[1], 0, 0);
    assertThat(count.satisfied()).isTrue();
  }

  // AmongVar.satisfied() threw IllegalStateException (with asserts enabled) when the constraint
  // grounded variables itself, since its counters do not see those changes.
  @Test
  void testAmongVarSatisfiedAfterGroundingItsVariables() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 2, 2)};
    IntVar y = new IntVar(store, "y", 0, 2);
    IntVar n = new IntVar(store, "n", 2, 2);
    y.domain.in(store.level, y, new IntervalDomain(0, 0).union(2));
    AmongVar among = new AmongVar(x, new IntVar[] {y}, n);
    store.impose(among);

    assertThat(store.consistency()).isTrue();
    assertThat(x[0].value()).isEqualTo(2);
    assertThat(among.satisfied()).isTrue();
  }

  // IfThen, IfThenElse and Implies did not pass include() on to their constraints, so a counting
  // constraint nested in them under another wrapper never created its TimeStamps and threw
  // NullPointerException from consistency() or notConsistency().
  @Test
  void testCountingConstraintsNestedInWrappers() {

    Map<String, Function<IntVar[], PrimitiveConstraint>> constraints = new LinkedHashMap<>();
    constraints.put("Count", x -> new Count(new IntVar[] {x[0], x[1]}, x[2], 1));
    constraints.put("CountBounds", x -> new CountBounds(new IntVar[] {x[0], x[1], x[2]}, 1, 1, 2));
    constraints.put("CountVar", x -> new CountVar(new IntVar[] {x[0], x[1]}, x[2], x[1]));
    constraints.put("AtLeast", x -> new AtLeast(new IntVar[] {x[0], x[1], x[2]}, 2, 1));
    constraints.put("AtMost", x -> new AtMost(new IntVar[] {x[0], x[1], x[2]}, 1, 1));
    constraints.put("AllEqual", x -> new AllEqual(new IntVar[] {x[0], x[1], x[2]}));

    // variables: r, b, x0, x1, x2
    List<BiFunction<IntVar[], PrimitiveConstraint, PrimitiveConstraint>> models =
        List.of(
            (v, c) -> new Reified(new IfThen(c, new XeqC(v[1], 1)), v[0]),
            (v, c) -> new And(new IfThen(c, new XeqC(v[1], 1)), new XeqC(v[0], 1)),
            (v, c) -> new Or(new IfThen(new XeqC(v[1], 1), c), new XeqC(v[0], 1)),
            (v, c) -> new Not(new IfThen(c, new XeqC(v[1], 1))),
            (v, c) -> new Reified(new IfThenElse(new XeqC(v[1], 1), c, new XeqC(v[2], 0)), v[0]),
            (v, c) -> new Xor(new IfThen(c, new XeqC(v[1], 1)), v[0]),
            (v, c) -> new Reified(new Implies(v[1], c), v[0]),
            (v, c) ->
                new IfThen(
                    new XeqC(v[0], 1), new IfThenElse(new XeqC(v[1], 1), c, new XeqC(v[2], 0))),
            (v, c) ->
                new IfThenElse(new XeqC(v[0], 1), new IfThen(new XeqC(v[1], 1), c), new Not(c)));

    for (Map.Entry<String, Function<IntVar[], PrimitiveConstraint>> e : constraints.entrySet()) {
      for (int m = 0; m < models.size(); m++) {
        BiFunction<IntVar[], PrimitiveConstraint, PrimitiveConstraint> model = models.get(m);

        // reference: the model posted on ground variables, one store per assignment
        int expected = 0;
        for (int t = 0; t < 4 * 27; t++) {
          Store ground = new Store();
          int[] values = {t / 54, t / 27 % 2, t / 9 % 3, t / 3 % 3, t % 3};
          IntVar[] g = new IntVar[5];
          for (int i = 0; i < 5; i++) {
            g[i] = new IntVar(ground, "v" + i, values[i], values[i]);
          }
          ground.impose(model.apply(g, e.getValue().apply(Arrays.copyOfRange(g, 2, 5))));
          if (ground.consistency()) {
            expected++;
          }
        }

        for (int order = 0; order < 5; order++) {
          Store store = new Store();
          IntVar[] v = {
            new IntVar(store, "r", 0, 1),
            new IntVar(store, "b", 0, 1),
            new IntVar(store, "x0", 0, 2),
            new IntVar(store, "x1", 0, 2),
            new IntVar(store, "x2", 0, 2)
          };
          store.impose(model.apply(v, e.getValue().apply(Arrays.copyOfRange(v, 2, 5))));
          IntVar[] vars = new IntVar[5];
          for (int i = 0; i < 5; i++) {
            vars[i] = v[(i + order) % 5];
          }
          DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
          search.setPrintInfo(false);
          search.getSolutionListener().searchAll(true);
          search.getSolutionListener().recordSolutions(false);
          search.labeling(store, new SimpleSelect<>(vars, null, new IndomainMax<>()));
          assertThat(search.getSolutionListener().solutionsNo())
              .as(e.getKey() + " in model " + m + " order " + order)
              .isEqualTo(expected);
        }
      }
    }
  }

  static class TestWatcherExtension implements BeforeEachCallback {
    @Override
    public void beforeEach(ExtensionContext context) {
      log.info("Starting test: " + context.getDisplayName());
    }
  }

  @Test
  void testSequenceWithBoundsOutsideWindowHasNoSolution() {

    // a window of 2 holds at most 2 values of the set, so min = 3 or max = -1 cannot be met
    for (int[] minMax : new int[][] {{3, 3}, {-1, -1}}) {
      Store store = new Store();
      IntVar[] x = new IntVar[3];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 1);
      }

      store.imposeDecomposition(new Sequence(x, new IntervalDomain(1, 1), 2, minMax[0], minMax[1]));

      assertThat(noOfAllSolutions(store, x)).isZero();
    }
  }

  @Test
  void testSequenceWithWindowLongerThanListHoldsTrivially() {

    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }

    // no window of 4 fits in 3 variables, so every assignment is a solution
    store.imposeDecomposition(new Sequence(x, new IntervalDomain(1, 1), 4, 1, 1));

    assertThat(noOfAllSolutions(store, x)).isEqualTo(8);
  }

  @Test
  void testSequenceRejectsNonPositiveWindow() {

    Store store = new Store();
    IntVar[] x = getIntVars(store, "x", 3, 2);

    assertThatThrownBy(() -> new Sequence(x, new IntervalDomain(1, 1), 0, 0, 0))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testStretchForbidsValueWithZeroMaximalLength() {

    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 2);
    }

    // value 2 may form stretches of length 0 only, so x must be [1, 1, 1]
    store.imposeDecomposition(new Stretch(new int[] {1, 2}, new int[] {1, 0}, new int[] {3, 0}, x));

    assertThat(noOfAllSolutions(store, x)).isEqualTo(1);
  }

  @Test
  void testStretchRejectsRepeatedValues() {

    Store store = new Store();
    IntVar[] x = getIntVars(store, "x", 2, 2);

    // with value 1 listed twice, [1, 1] was accepted as two stretches of length 1
    assertThatThrownBy(() -> new Stretch(new int[] {1, 1}, new int[] {1, 1}, new int[] {1, 1}, x))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testStretchRejectsArraysOfDifferentLengths() {

    Store store = new Store();
    IntVar[] x = getIntVars(store, "x", 2, 2);

    assertThatThrownBy(() -> new Stretch(new int[] {1, 2}, new int[] {1}, new int[] {2, 2}, x))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void testBoundDomainInEmptyDomainFails() {

    Store store = new Store();
    // Boolean variables have a BoundDomain
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new BooleanVar(store, "x" + i);
    }

    // the automaton has no accepting word, so Regular restricts x to empty domains
    store.imposeDecomposition(new Sequence(x, new IntervalDomain(1, 1), 2, -1, -1));

    assertThat(store.consistency()).isFalse();
  }

  @Test
  void testCountValuesBoundsIsNotSatisfiedWhileUnassignedVariablesCanExceedABound() {

    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 2, 3);
    }
    // at most one variable equal to 3: nothing is assigned, so the occurrences of 3 counted so far
    // (none) are within the bounds, but two or three variables can still take 3
    CountValuesBounds c = new CountValuesBounds(x, new int[] {0}, new int[] {1}, new int[] {3});
    store.impose(c);

    assertThat(store.consistency()).isTrue();
    assertThat(c.satisfied()).isFalse();
  }

  @Test
  void testCountValuesIsNotSatisfiedWhileAnUnassignedVariableCanChangeACount() {

    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 3, 3), new IntVar(store, "x1", 2, 3)};
    IntVar counter = new IntVar(store, "counter", 1, 1);
    CountValues c = new CountValues(x, new IntVar[] {counter}, new int[] {3});

    // checked before propagation, which would remove 3 from x1: x1 = 3 would still give two 3s
    assertThat(c.satisfied()).isFalse();
  }

  // Counterexample of the consistency checker: only x0, x1 and x3 can take 0 or 1, and at least
  // one of them is 0, so at most two are 1. Each counter alone has a support, the pair has not.
  @Test
  void testCountValuesBoundsTheCountOfTwoValuesTogether() {

    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", new IntervalDomain(0, 1)),
      new IntVar(store, "x1", 0, 3),
      new IntVar(store, "x2", 2, 3),
      new IntVar(store, "x3", 0, 1)
    };
    x[0].addDom(3, 3);
    IntVar c0 = new IntVar(store, "c0", 1, 2);
    IntVar c1 = new IntVar(store, "c1", 0, 1);
    c1.addDom(3, 3);
    IntVar c2 = new IntVar(store, "c2", 0, 2);
    store.impose(new CountValues(x, new IntVar[] {c0, c1, c2}, new int[] {0, 1, 3}));

    assertThat(store.consistency()).isTrue();
    assertThat(c1.max()).isEqualTo(1);
  }

  // x0 and x1 fill the values 0 and 1, each counted at most once, so x2 and x3 take neither.
  @Test
  void testCountValuesRemovesValuesOfAFullSetOfValues() {

    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 0, 1),
      new IntVar(store, "x1", 0, 1),
      new IntVar(store, "x2", 0, 2),
      new IntVar(store, "x3", 0, 3)
    };
    IntVar c0 = new IntVar(store, "c0", 0, 1);
    IntVar c1 = new IntVar(store, "c1", 0, 1);
    IntVar c2 = new IntVar(store, "c2", 0, 4);
    store.impose(new CountValues(x, new IntVar[] {c0, c1, c2}, new int[] {0, 1, 2}));

    assertThat(store.consistency()).isTrue();
    assertThat(x[2].value()).isEqualTo(2);
    assertThat(x[3].min()).isEqualTo(2);
    assertThat(c0.value()).isEqualTo(1);
    assertThat(c1.value()).isEqualTo(1);
  }

  // With min = max the windows force a period of q, so Sequence posts reified memberships on q
  // Booleans and one sum instead of Regular. It must keep the solutions and the domain
  // consistency of the Regular automaton.
  @Test
  void testSequenceWithEqualBoundsMatchesRegular() {

    Random random = new Random(7);
    for (int instance = 0; instance < 300; instance++) {
      int n = 2 + random.nextInt(6);
      int q = 1 + random.nextInt(n);
      int count = random.nextInt(q + 1);
      int[][] values = new int[n][];
      for (int i = 0; i < n; i++) {
        values[i] = random.ints(1 + random.nextInt(3), 0, 4).toArray();
      }
      IntervalDomain set = new IntervalDomain(1, 1 + random.nextInt(2));

      Store periodStore = new Store();
      IntVar[] x = sequenceVariables(periodStore, values);
      Sequence periodic = new Sequence(x, set, q, count, count);
      assertThat(periodic.decompose(periodStore)).noneMatch(c -> c instanceof Regular);
      periodStore.imposeDecomposition(periodic);

      Store regularStore = new Store();
      IntVar[] y = sequenceVariables(regularStore, values);
      for (Constraint c : Sequence.decomposeByRegular(new Sequence(y, set, q, count, count))) {
        regularStore.impose(c);
      }

      boolean consistent = regularStore.consistency();
      assertThat(periodStore.consistency()).isEqualTo(consistent);
      if (consistent) {
        for (int i = 0; i < n; i++) {
          assertThat(x[i].dom().toString()).isEqualTo(y[i].dom().toString());
        }
        assertThat(noOfAllSolutions(periodStore, x)).isEqualTo(noOfAllSolutions(regularStore, y));
      }
    }
  }

  private static IntVar[] sequenceVariables(Store store, int[][] values) {
    IntVar[] x = new IntVar[values.length];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i);
      for (int v : values[i]) {
        x[i].addDom(v, v);
      }
    }
    return x;
  }

  /** LinearForm compares, hashes and prints its arrays by content, not by identity. */
  @Test
  void linearFormComparesArraysByContent() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar y = new IntVar(store, "y", 0, 5);
    LinearForm a = new LinearForm(new IntVar[] {x, y}, new long[] {1, -2}, 3, LinearForm.LE);
    LinearForm b = new LinearForm(new IntVar[] {x, y}, new long[] {1, -2}, 3, LinearForm.LE);
    assertThat(a).isEqualTo(b).hasSameHashCodeAs(b);
    assertThat(a).isNotEqualTo(a.negated());
    assertThat(a.toString()).contains("weights=[1, -2]");
  }

  // Rectangle 2 overlaps rectangle 0 in x at every position and always covers y = 2, so rectangle 0
  // (at least 2 high) cannot start at y 1 or 2. Rectangle 3 reaches outside rectangle 0 in y; it
  // must not widen the limit of
  // the sweep profile, or the pruning is lost.
  @Test
  void diffnSweepLimitIgnoresRectanglesOutsideInOtherDimension() {
    Store store = new Store();
    IntVar y0 = new IntVar(store, "y0", 0, 3);
    IntVar[][] rectangles = {
      {new IntVar(store, 4, 4), y0, new IntVar(store, 3, 3), new IntVar(store, 2, 3)},
      {
        new IntVar(store, 4, 6),
        new IntVar(store, 3, 6),
        new IntVar(store, 1, 1),
        new IntVar(store, 3, 3)
      },
      {
        new IntVar(store, 4, 5),
        new IntVar(store, 0, 2),
        new IntVar(store, 1, 2),
        new IntVar(store, 3, 3)
      },
      {
        new IntVar(store, 3, 3),
        new IntVar(store, 4, 6),
        new IntVar(store, 3, 3),
        new IntVar(store, 3, 4)
      }
    };
    store.impose(new Diffn(rectangles, false));

    assertThat(store.consistency()).isTrue();
    assertThat(y0.dom().toString()).isEqualTo("{0, 3}");
  }

  @Test
  void sumWeightPrunesOnceATermExceedsTheSlack() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar z = new IntVar(store, "z", 0, 1);
    // x + y + 2z = 2: both sides have a slack of 2, as large as the term of z, so nothing prunes
    store.impose(new SumWeight(new IntVar[] {x, y, z}, new int[] {1, 1, 2}, 2));
    assertThat(store.consistency()).isTrue();
    assertThat(z.dom().toString()).isEqualTo("{0..1}");
    store.setLevel(store.level + 1);
    x.domain.in(store.level, x, 1, 1);
    // now the slack below the sum is 1 and z must be 0
    assertThat(store.consistency()).isTrue();
    assertThat(z.value()).isZero();
    assertThat(y.value()).isEqualTo(1);
    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    assertThat(z.dom().toString()).isEqualTo("{0..1}");

    Store other = new Store();
    IntVar a = new IntVar(other, "a", 0, 1);
    IntVar b = new IntVar(other, "b", 0, 1);
    IntVar c = new IntVar(other, "c", 0, 1);
    // a + b + 3c = 3: the slack above the sum is 2, less than the term of c, so c = 1
    other.impose(new SumWeight(new IntVar[] {a, b, c}, new int[] {1, 1, 3}, 3));
    assertThat(other.consistency()).isTrue();
    assertThat(c.value()).isEqualTo(1);
    assertThat(a.value()).isZero();
    assertThat(b.value()).isZero();
  }

  // A LinearInt that drops fixed variables listened to every removed level, so many short sums
  // (such as the blocks of a split long sum) were each called at every backtrack. It now restores
  // its state only at the levels where it dropped a variable.
  @Test
  void testLinearIntRestoresDroppedTermsOnlyWhereTheyChanged() {

    Store store = new Store();
    IntVar[] x = new IntVar[5];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 4);
    }
    int[] a = {1, 2, -1, 3, -2};
    store.impose(new LinearInt(x, a, "==", 5));
    assertThat(store.removeLevelListeners).isEmpty();

    int expected = 0;
    for (int t = 0; t < 5 * 5 * 5 * 5 * 5; t++) {
      long sum = 0;
      for (int i = 0, v = t; i < x.length; i++, v /= 5) {
        sum += (long) a[i] * (v % 5);
      }
      if (sum == 5) {
        expected++;
      }
    }
    assertThat(noOfAllSolutions(store, x)).isEqualTo(expected);
  }

  // Under --lcg a long linear constraint is split into block sums, and a failure of the sum of the
  // blocks weighed only the block sums, which dom/wdeg does not branch on: cutstock type04_TEST9
  // found no solution in 60 s. The sum of the blocks now weighs the terms it stands for.
  @Test
  void testLinearIntFailureWeighsTheVariablesItIsGiven() {

    Store store = new Store();
    store.variableWeightManagement = true;
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar s = new IntVar(store, "s", 0, 2);
    IntVar t = new IntVar(store, "t", 0, 2);
    LinearInt sum = new LinearInt(new IntVar[] {s, t}, new int[] {1, 1}, ">=", 5);
    sum.setWeightedVariables(new IntVar[] {x, y});
    store.impose(sum);

    assertThat(store.consistency()).isFalse();
    assertThat(new int[] {x.weight, y.weight, s.weight, t.weight}).containsExactly(2, 2, 1, 1);
  }

  @Test
  public void scopeAndBoolVectorKeepInputOrder() {
    // both were HashSets, so their order followed identity hash codes: constraints attached to
    // variables in another order, and -f searched another tree, under other JVM flags
    Store store = new Store();
    IntVar[] x = new IntVar[40];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar[] list = new IntVar[x.length + 1];
    for (int i = 0; i < x.length; i++) {
      list[i] = x[x.length - 1 - i];
    }
    list[x.length] = x[7];

    OrBoolVector c = new OrBoolVector(list, y);

    List<Var> expected = new ArrayList<>(Arrays.asList(list).subList(0, x.length));
    expected.add(y);
    assertThat(c.arguments()).containsExactlyElementsOf(expected);
    String s = c.toString();
    for (int i = 1; i < x.length; i++) {
      assertThat(s.indexOf(list[i - 1].id() + ":")).isLessThan(s.indexOf(list[i].id() + ":"));
    }
  }

  @Test
  public void constraintCountsItsConsistencyCalls() {
    // the replays of LCG explanations are budgeted by these counts, not by time, so that a run
    // repeats its search
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 9);
    IntVar y = new IntVar(store, "y", 0, 9);
    XltY c = new XltY(x, y);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    long calls = c.consistencyCalls();
    assertThat(calls).isPositive();

    store.setLevel(1);
    store.impose(new XeqC(y, 5));
    assertThat(store.consistency()).isTrue();
    assertThat(c.consistencyCalls()).isGreaterThan(calls);
    assertThat(store.numberConsistencyCalls).isGreaterThanOrEqualTo(c.consistencyCalls());
  }

  @Test
  void interDistanceSixteenCoordinates() {
    // Found on XCSP3 Hsp-table-14409 (a cumulative of tasks of length 22 posted as InterDistance):
    // the interval sweep has exactly 16 distinct coordinates, and the segment array, which needs
    // one entry more, still had its initial length 16 (ArrayIndexOutOfBoundsException in adjust).
    int[][] dom = {
      {0, 0}, {88, 110}, {22, 44}, {88, 154}, {198, 198},
      {220, 522}, {22, 534}, {22, 525}, {22, 516}, {22, 507}
    };
    Store store = new Store();
    IntVar[] x = new IntVar[dom.length];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, dom[i][0], dom[i][1]);
    }
    store.impose(new InterDistance(x, 22));
    assertThat(store.consistency()).isTrue();
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    assertThat(search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()))).isTrue();
    for (int i = 0; i < x.length; i++) {
      for (int j = i + 1; j < x.length; j++) {
        assertThat(Math.abs(x[i].value() - x[j].value())).isGreaterThanOrEqualTo(22);
      }
    }
  }

  // the own reason of every entry of the constraint (none replayed) and the variables it cites
  private static Map<IntVar, List<IntVar>> ownReasons(AtomicTrail trail, Constraint c) {
    Map<IntVar, List<IntVar>> reasons = new LinkedHashMap<>();
    EntryList reason = new EntryList();
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) != c) {
        continue;
      }
      reason.clear();
      assertThat(trail.explain(e, reason)).as(trail.atomString(e)).isTrue();
      assertThat(trail.replayed()).as(trail.atomString(e)).isFalse();
      List<IntVar> vars = new ArrayList<>();
      for (int k = 0; k < reason.size(); k++) {
        vars.add(trail.variable(reason.get(k)));
      }
      reasons.put(trail.variable(e), vars);
    }
    return reasons;
  }

  /**
   * A variable that is both a cell and a count of CardinalityMatrix or SymmetricGCC: narrowing it
   * as a count changes the cells the flow saw, so the constraint must run its flows again. It
   * stopped instead and left an assignment that breaks it (LcgFuzzTest seed 85884339 with holes: x2
   * >= 2 fixed every variable and consistency held).
   */
  @Test
  void cardinalityMatrixWithACountThatIsACell() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 1);
    x0.addDom(3, 3);
    IntVar x2 = new IntVar(store, "x2", 1, 2);
    IntVar x3 = new IntVar(store, "x3", -1, -1);
    x3.addDom(2, 2);
    IntVar x4 = new IntVar(store, "x4", -1, 4);
    IntVar[] sc = new IntVar[4];
    for (int i = 0; i < 4; i++) {
      sc[i] = new IntVar(store, "sc" + i, 0, 1);
    }
    store.impose(
        new CardinalityMatrix(
            new IntVar[][] {{x2, x4}, {x0, x3}},
            new int[] {0, 2},
            new IntVar[][] {{sc[0], x2}, {x0, sc[2]}},
            new IntVar[][] {{x0, sc[1]}, {x0, sc[3]}}));
    store.impose(new XgteqC(x2, 2));
    // row 1 counts its 0s by x0, a cell of that row: x0 = 0 counts itself, x0 = 1 needs x3 = 0
    assertThat(store.consistency()).isFalse();

    // random matrices whose counts are partly their own cells: every solution against brute force
    Random random = new Random(20261114);
    for (int run = 0; run < 400; run++) {
      boolean symmetric = random.nextBoolean();
      Store s = new Store();
      List<IntVar> pool = new ArrayList<>();
      for (int i = 0; i < 4 + random.nextInt(2); i++) {
        pool.add(
            symmetric
                ? new IntVar(s, "v" + i, 0, 1)
                : new IntVar(s, "v" + i, random.nextInt(2) - 1, 1 + random.nextInt(2)));
      }
      int[] values =
          symmetric ? new int[] {1} : random.nextBoolean() ? new int[] {1} : new int[] {0, 2};
      IntVar[][] cells = new IntVar[2][2];
      for (IntVar[] row : cells) {
        for (int c = 0; c < 2; c++) {
          row[c] = pool.get(random.nextInt(pool.size()));
        }
      }
      IntVar[][] rows = new IntVar[2][values.length];
      IntVar[][] cols = new IntVar[2][values.length];
      for (IntVar[][] counts : new IntVar[][][] {rows, cols}) {
        for (IntVar[] count : counts) {
          for (int k = 0; k < values.length; k++) {
            count[k] = pool.get(random.nextInt(pool.size()));
          }
        }
      }
      IntVar[] all = pool.toArray(new IntVar[0]);
      Predicate<int[]> holds =
          a -> {
            for (int k = 0; k < values.length; k++) {
              for (int i = 0; i < 2; i++) {
                int inRow = 0;
                int inCol = 0;
                for (int j = 0; j < 2; j++) {
                  inRow += a[pool.indexOf(cells[i][j])] == values[k] ? 1 : 0;
                  inCol += a[pool.indexOf(cells[j][i])] == values[k] ? 1 : 0;
                }
                if (a[pool.indexOf(rows[i][k])] != inRow || a[pool.indexOf(cols[i][k])] != inCol) {
                  return false;
                }
              }
            }
            return true;
          };
      int expected = bruteForce(all, holds).size();
      if (symmetric) {
        s.impose(
            new SymmetricGCC(
                cells,
                new IntVar[] {rows[0][0], rows[1][0]},
                new IntVar[] {cols[0][0], cols[1][0]}));
      } else {
        s.impose(new CardinalityMatrix(cells, values, rows, cols));
      }
      int found = s.consistency() ? countSolutions(s, all, random) : 0;
      assertThat(found).as("run %d", run).isEqualTo(expected);
    }

    // Same and UsedBy over variables that occur in both arrays
    for (int run = 0; run < 400; run++) {
      boolean subset = random.nextBoolean();
      Store s = new Store();
      List<IntVar> pool = new ArrayList<>();
      for (int i = 0; i < 3 + random.nextInt(2); i++) {
        pool.add(new IntVar(s, "v" + i, random.nextInt(2), 1 + random.nextInt(3)));
      }
      IntVar[] x = new IntVar[2 + random.nextInt(2)];
      IntVar[] y = new IntVar[subset ? 1 + random.nextInt(x.length) : x.length];
      for (IntVar[] array : new IntVar[][] {x, y}) {
        for (int i = 0; i < array.length; i++) {
          array[i] = pool.get(random.nextInt(pool.size()));
        }
      }
      IntVar[] all = pool.toArray(new IntVar[0]);
      Predicate<int[]> holds =
          a -> {
            Map<Integer, Integer> counts = new HashMap<>();
            for (IntVar v : x) {
              counts.merge(a[pool.indexOf(v)], 1, Integer::sum);
            }
            for (IntVar v : y) {
              if (counts.merge(a[pool.indexOf(v)], -1, Integer::sum) < 0) {
                return false;
              }
            }
            return true;
          };
      int expected = bruteForce(all, holds).size();
      s.impose(subset ? new UsedBy(x, y) : new Same(x, y));
      int found = s.consistency() ? countSolutions(s, all, random) : 0;
      assertThat(found).as("%s run %d", subset ? "UsedBy" : "Same", run).isEqualTo(expected);
    }
  }

  /**
   * Under LCG, Geost explains a bound by the obstacles whose compulsory parts cover the swept
   * region, not by replay or the generic reason: three unit squares on a line fixed at 0, 1 and 3
   * push a fourth one to 2, its lower bound because of the squares at 0 and 1, its upper bound
   * because of the square at 3.
   */
  @Test
  void geostExplainsItsAtoms() {
    Store store = new Store();
    Shape square = new Shape(0, new int[] {0, 0}, new int[] {1, 1});
    IntVar[] x = new IntVar[4];
    IntVar[] y = new IntVar[4];
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < 4; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 3);
      y[i] = new IntVar(store, "y" + i, 0, 1);
      objects.add(
          new GeostObject(
              i,
              new IntVar[] {x[i], y[i]},
              new IntVar(store, "s" + i, 0, 0),
              new IntVar(store, 0, 0),
              new IntVar(store, 1, 1),
              new IntVar(store, 1, 1)));
    }
    Geost geost =
        new Geost(
            objects,
            List.<ExternalConstraint>of(new NonOverlapping(objects, new int[] {0, 1, 2})),
            List.of(square));
    store.impose(geost);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    for (int i = 0; i < 4; i++) {
      if (i < 3) {
        x[i].domain.in(store.level, x[i], i == 2 ? 3 : i, i == 2 ? 3 : i);
      }
      y[i].domain.in(store.level, y[i], 0, 0);
    }
    assertThat(store.consistency()).isTrue();
    assertThat(x[3].singleton(2)).isTrue();
    int explained = 0;
    EntryList reason = new EntryList();
    for (int e = 0; e < trail.size(); e++) {
      if (trail.reason(e) != geost || trail.variable(e) != x[3]) {
        continue;
      }
      reason.clear();
      assertThat(trail.explain(e, reason)).as(trail.atomString(e)).isTrue();
      assertThat(trail.replayed()).as(trail.atomString(e)).isFalse();
      List<IntVar> vars = new ArrayList<>();
      for (int k = 0; k < reason.size(); k++) {
        vars.add(trail.variable(reason.get(k)));
      }
      explained++;
      if (trail.kind(e) == AtomicTrail.GE) {
        assertThat(vars).doesNotContain(x[2]).contains(x[0], x[1]);
      } else {
        assertThat(vars).doesNotContain(x[0], x[1]).contains(x[2]);
      }
    }
    assertThat(explained).isPositive();
    trail.detach();
  }

  /**
   * Under LCG, SymmetricGCC, CardinalityMatrix, Same and UsedBy explain their atoms by the cuts of
   * their flow networks, not by replay or the generic reason.
   */
  @Test
  void catalogCardinalityExplainsItsAtoms() {
    // two items using two of three resources each, the third resource used once: x00 = 0 makes
    // item 0 use resources 1 and 2, so item 1 cannot use resource 2
    Store store = new Store();
    IntVar[][] x = new IntVar[2][3];
    for (int r = 0; r < 2; r++) {
      for (int c = 0; c < 3; c++) {
        x[r][c] = new IntVar(store, "x" + r + c, 0, 1);
      }
    }
    IntVar[] rows = {new IntVar(store, "r0", 2, 2), new IntVar(store, "r1", 2, 2)};
    IntVar[] cols = {
      new IntVar(store, "c0", 0, 2), new IntVar(store, "c1", 0, 2), new IntVar(store, "c2", 0, 1)
    };
    SymmetricGCC symmetric = new SymmetricGCC(x, rows, cols);
    store.impose(symmetric);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x[0][0].domain.in(store.level, x[0][0], 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(x[1][2].max()).isZero();
    Map<IntVar, List<IntVar>> reasons = ownReasons(trail, symmetric);
    assertThat(reasons.get(x[0][1])).containsExactly(x[0][0]);
    assertThat(reasons).containsKey(x[1][2]);
    trail.detach();

    // value 1 once in every row and column of a 2 x 2 matrix over 1..2: a = 2 fixes the others
    Store store1 = new Store();
    IntVar[][] m = new IntVar[2][2];
    for (int r = 0; r < 2; r++) {
      for (int c = 0; c < 2; c++) {
        m[r][c] = new IntVar(store1, "m" + r + c, 1, 2);
      }
    }
    IntVar[][] counts = new IntVar[2][];
    IntVar[][] colCounts = new IntVar[2][];
    for (int i = 0; i < 2; i++) {
      counts[i] = new IntVar[] {new IntVar(store1, "rc" + i, 1, 1)};
      colCounts[i] = new IntVar[] {new IntVar(store1, "cc" + i, 1, 1)};
    }
    CardinalityMatrix matrix = new CardinalityMatrix(m, new int[] {1}, counts, colCounts);
    store1.impose(matrix);
    assertThat(store1.consistency()).isTrue();
    AtomicTrail trail1 = new AtomicTrail(store1);
    store1.setLevel(store1.level + 1);
    m[0][0].domain.in(store1.level, m[0][0], 2, 2);
    assertThat(store1.consistency()).isTrue();
    assertThat(m[1][1].value()).isEqualTo(2);
    assertThat(ownReasons(trail1, matrix)).isNotEmpty();
    trail1.detach();

    // same([a, b], [c, d]) with a = 1 and b = 2 leaves c and d in 1..2; used_by with y = [c]
    for (boolean subset : new boolean[] {false, true}) {
      Store store2 = new Store();
      IntVar a = new IntVar(store2, "a", 1, 3);
      IntVar b = new IntVar(store2, "b", 1, 3);
      IntVar c = new IntVar(store2, "c", 1, 3);
      IntVar d = new IntVar(store2, "d", 1, 3);
      Constraint same =
          subset
              ? new UsedBy(new IntVar[] {a, b}, new IntVar[] {c})
              : new Same(new IntVar[] {a, b}, new IntVar[] {c, d});
      store2.impose(same);
      assertThat(store2.consistency()).isTrue();
      AtomicTrail trail2 = new AtomicTrail(store2);
      store2.setLevel(store2.level + 1);
      a.domain.in(store2.level, a, 1, 1);
      b.domain.in(store2.level, b, 2, 2);
      assertThat(store2.consistency()).isTrue();
      assertThat(c.max()).isEqualTo(2);
      Map<IntVar, List<IntVar>> own = ownReasons(trail2, same);
      assertThat(own.get(c)).containsOnly(a, b);
      trail2.detach();
    }
  }

  // imposes c, raises the level, applies the change and propagates; returns the own reasons of c
  private static Map<IntVar, List<IntVar>> reasonsAfter(
      Store store, Constraint c, Runnable change) {
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    change.run();
    assertThat(store.consistency()).isTrue();
    Map<IntVar, List<IntVar>> reasons = ownReasons(trail, c);
    trail.detach();
    return reasons;
  }

  /**
   * Under LCG, the globals added in 5.0 explain their atoms themselves: InterDistance by the
   * compulsory parts and the unary rules, CircuitCost by the reduced costs of the assignment,
   * Spread, Deviation, MultiInterDistance and StockingCost by boxes of bounds without solution, and
   * IncreasingNValue by the order.
   */
  @Test
  void recentGlobalsExplainTheirAtoms() {
    CircuitCost.setAssignmentReasons(true);
    InterDistance.setExplanations(true);
    try {
      // x0 in 5..6 with distance 3 takes 4..7 from x1 wherever it starts
      Store s1 = new Store();
      IntVar a0 = new IntVar(s1, "a0", 0, 10);
      IntVar a1 = new IntVar(s1, "a1", 0, 10);
      Map<IntVar, List<IntVar>> r1 =
          reasonsAfter(
              s1,
              new InterDistance(new IntVar[] {a0, a1}, 3),
              () -> a0.domain.in(s1.level, a0, 5, 6));
      assertThat(a1.domain.contains(4) || a1.domain.contains(7)).isFalse();
      assertThat(r1.get(a1)).containsOnly(a0);

      // a circuit over 3 nodes has two directions; the cost bound excludes the expensive one
      Store s2 = new Store();
      IntVar[] next = {
        new IntVar(s2, "n0", 1, 3), new IntVar(s2, "n1", 1, 3), new IntVar(s2, "n2", 1, 3)
      };
      IntVar tour = new IntVar(s2, "tour", 0, 100);
      int[][] costs = {{0, 1, 9}, {9, 0, 1}, {1, 9, 0}};
      Map<IntVar, List<IntVar>> r2 =
          reasonsAfter(
              s2, new CircuitCost(next, costs, tour), () -> tour.domain.in(s2.level, tour, 0, 10));
      assertThat(next[0].value()).isEqualTo(2);
      assertThat(r2.get(next[0])).containsOnly(tour);

      // three values summing to 6 with a spread of at most 6: none can be 0 or 4
      for (boolean squares : new boolean[] {true, false}) {
        Store s3 = new Store();
        IntVar[] y = {
          new IntVar(s3, "y0", 0, 4), new IntVar(s3, "y1", 0, 4), new IntVar(s3, "y2", 0, 4)
        };
        IntVar d = new IntVar(s3, "d", 0, 100);
        Constraint balance = squares ? new Spread(y, 6, d) : new Deviation(y, 6, d);
        Map<IntVar, List<IntVar>> r3 =
            reasonsAfter(s3, balance, () -> d.domain.in(s3.level, d, 0, squares ? 18 : 6));
        assertThat(y[0].min()).isPositive();
        assertThat(r3.get(y[0])).contains(d);
      }

      // three tasks of length 2 on two machines within 0..2: the third starts at 2 at the latest
      Store s4 = new Store();
      IntVar[] t = {
        new IntVar(s4, "t0", 0, 0), new IntVar(s4, "t1", 0, 5), new IntVar(s4, "t2", 0, 5)
      };
      Map<IntVar, List<IntVar>> r4 =
          reasonsAfter(
              s4, new MultiInterDistance(t, 2, 2), () -> t[1].domain.in(s4.level, t[1], 0, 0));
      assertThat(t[2].min()).isEqualTo(2);
      // t0 starts at 0 from the start, so only t1 is cited
      assertThat(r4.get(t[2])).containsOnly(t[1]);

      // three orders due at 3, one per period, at most 2 periods of stock: produced at 1..3
      Store s5 = new Store();
      IntVar[] q = {
        new IntVar(s5, "q0", 0, 3), new IntVar(s5, "q1", 0, 3), new IntVar(s5, "q2", 0, 3)
      };
      IntVar stock = new IntVar(s5, "stock", 0, 10);
      Map<IntVar, List<IntVar>> r5 =
          reasonsAfter(
              s5,
              new StockingCost(q, new int[] {3, 3, 3}, stock, 1),
              () -> stock.domain.in(s5.level, stock, 0, 3));
      assertThat(q[0].min()).isEqualTo(1);
      assertThat(r5.get(q[0])).containsOnly(stock);

      // an increasing sequence: x0 >= 2 raises x1 by x0 alone
      Store s6 = new Store();
      IntVar[] z = {new IntVar(s6, "z0", 0, 3), new IntVar(s6, "z1", 0, 3)};
      Map<IntVar, List<IntVar>> r6 =
          reasonsAfter(
              s6,
              new IncreasingNValue(z, new IntVar(s6, "nv", 1, 2)),
              () -> z[0].domain.in(s6.level, z[0], 2, 3));
      assertThat(r6.get(z[1])).containsExactly(z[0]);
    } finally {
      CircuitCost.setAssignmentReasons(false);
      InterDistance.setExplanations(false);
    }
  }

  /**
   * Under LCG, AndBoolSimple and OrBoolSimple explain their atoms themselves (opd flener_et_al
   * 15_350_100 replayed 91 % of 367,000 AndBoolSimple reasons and gave 31,000 the generic one).
   */
  @Test
  void boolSimpleExplainsItsAtoms() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 1);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar r = new IntVar(store, "r", 0, 1);
    AndBoolSimple and = new AndBoolSimple(a, b, r);
    store.impose(and);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    a.domain.in(store.level, a, 1, 1);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    r.domain.in(store.level, r, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(b.max()).isZero();
    // b = 0 because r = 0 and a = 1
    assertThat(ownReasons(trail, and)).containsExactly(Map.entry(b, List.of(r, a)));
    trail.detach();

    // a failure: a = 1, b = 1 and r = 0 cite all three
    Store store1 = new Store();
    IntVar a1 = new IntVar(store1, "a", 0, 1);
    IntVar b1 = new IntVar(store1, "b", 0, 1);
    IntVar r1 = new IntVar(store1, "r", 0, 1);
    AndBoolSimple and1 = new AndBoolSimple(a1, b1, r1);
    store1.impose(and1);
    assertThat(store1.consistency()).isTrue();
    AtomicTrail trail1 = new AtomicTrail(store1);
    store1.setLevel(store1.level + 1);
    a1.domain.in(store1.level, a1, 1, 1);
    b1.domain.in(store1.level, b1, 1, 1);
    r1.domain.in(store1.level, r1, 0, 0);
    EntryList reason = new EntryList();
    assertThat(trail1.explainFailure(and1, reason)).isTrue();
    List<IntVar> failure = new ArrayList<>();
    for (int k = 0; k < reason.size(); k++) {
      failure.add(trail1.variable(reason.get(k)));
    }
    assertThat(failure).containsExactlyInAnyOrder(a1, b1, r1);
    trail1.detach();

    Store store2 = new Store();
    IntVar c = new IntVar(store2, "c", 0, 1);
    IntVar d = new IntVar(store2, "d", 0, 1);
    IntVar s = new IntVar(store2, "s", 0, 1);
    OrBoolSimple or = new OrBoolSimple(c, d, s);
    store2.impose(or);
    assertThat(store2.consistency()).isTrue();
    AtomicTrail trail2 = new AtomicTrail(store2);
    store2.setLevel(store2.level + 1);
    s.domain.in(store2.level, s, 0, 0);
    assertThat(store2.consistency()).isTrue();
    // c = 0 and d = 0, each because s = 0
    assertThat(ownReasons(trail2, or))
        .containsExactly(Map.entry(c, List.of(s)), Map.entry(d, List.of(s)));
    trail2.detach();
  }

  /**
   * Under LCG, x + y = c explains a hole or a bound of one variable by the mirrored atom of the
   * other (cgt_5_h27 gave 35 % of its XplusYeqC reasons the generic one, with 39 atoms on average).
   */
  @Test
  void xPlusYeqCExplainsByTheMirror() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar y = new IntVar(store, "y", 0, 10);
    XplusYeqC sum = new XplusYeqC(x, y, 10);
    store.impose(sum);
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    y.domain.inComplement(store.level, y, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(x.domain.contains(7)).isFalse();
    store.setLevel(store.level + 1);
    y.domain.in(store.level, y, 0, 5);
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(5);
    Map<IntVar, List<IntVar>> reasons = ownReasons(trail, sum);
    assertThat(reasons).containsOnlyKeys(x);
    assertThat(reasons.get(x)).containsOnly(y).hasSize(1);
    trail.detach();
  }

  /**
   * The solution hint of a coloured spanning tree is a common base within the domains after the
   * root propagation: n-1 edges without a cycle, within the colour limits, with the selected edges
   * in it and of the least cost, also when the filtering selected edges after the components were
   * made.
   */
  @Test
  void colouredSpanningTreeHintIsACommonBase() {
    Random random = new Random(20261108L);
    int hinted = 0;
    for (int trial = 0; trial < 300; trial++) {
      int n = 3 + random.nextInt(5);
      int m = n - 1 + random.nextInt(2 * n);
      int colourNo = 1 + random.nextInt(3);
      int[] from = new int[m];
      int[] to = new int[m];
      int[] w = new int[m];
      int[] colours = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = e < n - 1 ? e + 1 : random.nextInt(n);
        to[e] = e < n - 1 ? random.nextInt(e + 1) : random.nextInt(n);
        w[e] = random.nextInt(10);
        colours[e] = random.nextInt(colourNo + 1) - 1;
      }
      int[] caps = new int[colourNo];
      for (int c = 0; c < colourNo; c++) {
        caps[c] = random.nextInt(n);
      }
      Store store = new Store();
      IntVar[] es = new IntVar[m];
      for (int e = 0; e < m; e++) {
        es[e] = new IntVar(store, "e" + e, 0, 1);
      }
      IntVar cost = new IntVar(store, "cost", 0, 9 * m);
      ColouredSpanningTreeBound tree =
          new ColouredSpanningTreeBound(n, from, to, w, colours, caps, es, cost, 0);
      store.impose(tree);
      if (!store.consistency() || tree.hintValues() == null) {
        continue;
      }
      hinted++;
      IntVar[] vars = tree.hintVariables();
      int[] values = tree.hintValues();
      int[] parent = IntStream.range(0, n).toArray();
      int[] count = new int[colourNo];
      int size = 0;
      for (int i = 0; i < vars.length; i++) {
        int e = Arrays.asList(es).indexOf(vars[i]);
        assertThat(vars[i].domain.contains(values[i])).as("trial %d edge %d", trial, e).isTrue();
        if (values[i] == 1) {
          int a = root(parent, from[e]);
          int b = root(parent, to[e]);
          assertThat(a).as("trial %d: cycle at edge %d", trial, e).isNotEqualTo(b);
          parent[a] = b;
          size++;
          if (colours[e] >= 0) {
            count[colours[e]]++;
            assertThat(count[colours[e]])
                .as("trial %d colour", trial)
                .isLessThanOrEqualTo(caps[colours[e]]);
          }
        }
      }
      assertThat(size).as("trial %d", trial).isEqualTo(n - 1);
      int weight = 0;
      for (int i = 0; i < vars.length; i++) {
        weight += values[i] * w[Arrays.asList(es).indexOf(vars[i])];
      }
      assertThat(weight).as("trial %d", trial).isEqualTo(cost.min());
    }
    assertThat(hinted).isGreaterThan(50);
  }

  /**
   * A coloured spanning tree reaches its fixpoint: after edge 0 was removed, the filtering removed
   * edge 1 and selected edges 2 and 3, a tree of weight 6 under a cost of at most 4, and the
   * constraint was not run again on its own pruning, so search took the tree as a solution
   * (LcgFuzzTest seed 8765006 with holes).
   */
  @Test
  void colouredSpanningTreeFailsOnTheEdgesItsFilteringSelects() {
    Store store = new Store();
    IntVar[] es = new IntVar[4];
    for (int e = 0; e < es.length; e++) {
      es[e] = new IntVar(store, "e" + e, 0, 1);
    }
    IntVar cost = new IntVar(store, "cost", 1, 1);
    cost.addDom(3, 4);
    store.impose(
        new ColouredSpanningTreeBound(
            3,
            new int[] {2, 2, 0, 0},
            new int[] {0, 1, 1, 2},
            new int[] {0, 2, 3, 3},
            new int[] {1, 1, -1, 0},
            new int[] {1, 1},
            es,
            cost,
            0));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    es[0].domain.in(store.level, es[0], 0, 0);
    // without edge 0 every tree weighs at least 5
    assertThat(store.consistency()).isFalse();
  }

  /**
   * Enforcement inlining posts {@code ImpliesNot(b, XneqC)} for {@code int_ne_imp} under a negated
   * control; presolve copies every constraint, so XneqC must be copyable (hook_mdd-decomp.fzn).
   */
  @Test
  void impliesNotOfXneqCCanBeCopied() {
    Store store = new Store();
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar x = new IntVar(store, "x", 0, 2);
    ImpliesNot c = new ImpliesNot(b, new XneqC(x, 2));
    assertThat(Copyable.canCopy(c)).isTrue();

    Store child = new Store();
    IntVar cb = new IntVar(child, "b", 0, 1);
    IntVar cx = new IntVar(child, "x", 0, 2);
    Map<Var, Var> copies = Map.of(b, cb, x, cx);
    child.impose(
        c.copy(
            new VarMap() {
              @Override
              public Store target() {
                return child;
              }

              @Override
              @SuppressWarnings("unchecked")
              public <V extends Var> V get(V v) {
                return (V) copies.get(v);
              }
            }));
    assertThat(child.consistency()).isTrue();
    child.setLevel(child.level + 1);
    cb.domain.in(child.level, cb, 0, 0);
    assertThat(child.consistency()).isTrue();
    assertThat(cx.max()).isEqualTo(1);
  }

  @Test
  void elementIsNotQueuedForAPositionTheIndexCannotSelect() {
    Store store = new Store();
    IntVar index = new IntVar(store, "i", 1, 3);
    IntVar[] list = new IntVar[3];
    for (int p = 0; p < 3; p++) {
      list[p] = new IntVar(store, "x" + p, 0, 10);
    }
    IntVar value = new IntVar(store, "v", 0, 10);
    store.impose(new ElementVariableFast(index, list, value));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    index.domain.in(store.level, index, 1, 2);
    assertThat(store.consistency()).isTrue();
    // the third position cannot be selected: its change does not wake the element
    list[2].domain.in(store.level, list[2], 5, 5);
    long calls = store.numberConsistencyCalls;
    assertThat(store.consistency()).isTrue();
    assertThat(store.numberConsistencyCalls).isEqualTo(calls);
    // a change at a selectable position still prunes the value
    list[0].domain.in(store.level, list[0], 7, 7);
    list[1].domain.in(store.level, list[1], 8, 8);
    assertThat(store.consistency()).isTrue();
    assertThat(value.min()).isEqualTo(7);
    assertThat(value.max()).isEqualTo(8);
  }

  /**
   * An exact TableCover requires the values that tuples cover in the range of the domains, but a
   * value that no variable can take (a hole in that range) cannot be taken: the all different over
   * {0, 2} takes both values and covers both groups, yet the tuple {1} of the first group made
   * value 1 required, so the constraint failed at once.
   */
  @Test
  void tableCoverExactIgnoresValuesOutsideTheDomains() {
    Store store = new Store();
    IntervalDomain d = new IntervalDomain(0, 0);
    d.unionAdapt(2, 2);
    IntVar x0 = new IntVar(store, "x0", d.cloneLight());
    IntVar x1 = new IntVar(store, "x1", d.cloneLight());
    store.impose(
        new TableCover(
            new IntVar[][] {{x0}, {x1}}, new int[][][] {{{0}, {1}, {2}}, {{0}, {2}}}, true));
    assertThat(store.consistency()).isTrue();
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(true);
    assertThat(
            search.labeling(
                store, new SimpleSelect<>(new IntVar[] {x0, x1}, null, new IndomainMin<>())))
        .isTrue();
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(2);
  }

  /**
   * Conditional did not include its nested constraints in the store, so a nested CountVar never
   * created its backtrackable counts and threw a NullPointerException once its condition was 1.
   */
  @Test
  void conditionalIncludesNestedCountVar() {
    Store store = new Store();
    IntVar[] list = {new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 0, 2)};
    IntVar counter = new IntVar(store, "n", 2, 2);
    IntVar value = new IntVar(store, "v", 1, 1);
    IntVar b0 = new IntVar(store, "b0", 1, 1);
    IntVar b1 = new IntVar(store, "b1", 1, 1);
    store.impose(
        new Conditional(
            new IntVar[] {b0, b1},
            new PrimitiveConstraint[] {new CountVar(list, counter, value), new XeqC(list[0], 0)}));
    assertThat(store.consistency()).isTrue();
    assertThat(list[0].singleton(1)).isTrue();
    assertThat(list[1].singleton(1)).isTrue();
  }

  /**
   * Knapsack keeps the items changed at a level in a list of that level and applied only the list
   * of the level of its consistency. When the store raised its level before the first consistency
   * (as it does once Alldistinct is imposed), the quantities fixed after impose at level 0 never
   * reached its tree, and the stale tree removed the only solution.
   */
  @Test
  void knapsackSeesItemsChangedBeforeARaisedLevel() {
    Store store = new Store();
    IntervalDomain d0 = new IntervalDomain(0, 0);
    d0.unionAdapt(2, 2);
    IntVar[] q = {new IntVar(store, "q0", d0), new IntVar(store, "q1", 1, 2)};
    IntVar capacity = new IntVar(store, "c", 2, 10);
    IntVar profit = new IntVar(store, "p", 0, 10);
    store.impose(new Knapsack(new int[] {1, 1}, new int[] {1, 2}, q, capacity, profit));
    q[0].domain.in(store.level, q[0], 2, 2);
    q[1].domain.in(store.level, q[1], 2, 2);
    capacity.domain.in(store.level, capacity, 6, 6);
    profit.domain.in(store.level, profit, 4, 4);
    store.raiseLevelBeforeConsistency = true;
    assertThat(store.consistency()).isTrue();
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    assertThat(
            search.labeling(
                store,
                new SimpleSelect<>(
                    new IntVar[] {q[0], q[1], capacity, profit}, null, new IndomainMin<>())))
        .isTrue();
  }

  /**
   * Diffn skipped a rectangle fixed at an earlier level as already checked. When the store raised
   * its level before the first consistency (as it does once Alldistinct is imposed), rectangles
   * fixed after impose at level 0 were first seen at level 1, all skipped, and two overlapping ones
   * were accepted.
   */
  @Test
  void diffnChecksRectanglesFixedBeforeARaisedLevel() {
    Store store = new Store();
    int[] values = {2, 1, 1, 1, 2, 0, 1, 2};
    IntVar[] x = new IntVar[values.length];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 2);
    }
    store.impose(
        new Diffn(new IntVar[][] {{x[0], x[1], x[2], x[3]}, {x[4], x[5], x[6], x[7]}}, true));
    for (int i = 0; i < x.length; i++) {
      x[i].domain.in(store.level, x[i], values[i], values[i]);
    }
    store.raiseLevelBeforeConsistency = true;
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void diff2ChecksRectanglesFixedBeforeARaisedLevel() {
    for (String kind : new String[] {"Diff2", "Disjoint"}) {
      Store store = new Store();
      IntVar[][] r = overlappingRectanglesVars(store);
      store.impose(kind.equals("Diff2") ? new Diff2(r) : new Disjoint(r));
      fixOverlappingRectangles(store, r);
      store.raiseLevelBeforeConsistency = true;
      assertThat(store.consistency()).as(kind).isFalse();
    }
  }

  @Test
  void hybridTableKeyMatchesItsTuples() {
    // the key of a table was a map of boxed values in every table (24 million entries for 300
    // tables over 80,000 words); it is now a sorted index shared by the tables over the same tuples
    Random random = new Random(7);
    for (int trial = 0; trial < 300; trial++) {
      int arity = 2 + random.nextInt(3);
      int n = 1 + random.nextInt(30);
      int keyed = random.nextInt(arity + 1);
      int[][] tuples = new int[n][arity];
      Set<List<Integer>> distinct = new HashSet<>();
      for (int t = 0; t < n; t++) {
        do {
          for (int i = 0; i < arity; i++) {
            tuples[t][i] = i == keyed ? 3 * t - 20 : random.nextInt(8);
          }
        } while (!distinct.add(Arrays.stream(tuples[t]).boxed().toList()));
      }
      Store store = new Store();
      IntVar[] x = new IntVar[arity];
      IntVar[] y = new IntVar[arity];
      for (int i = 0; i < arity; i++) {
        x[i] = new IntVar(store, -30, 100);
        y[i] = new IntVar(store, -30, 100);
      }
      HybridTable first = new HybridTable(x, tuples);
      HybridTable second = new HybridTable(y, first);
      int expected = -1;
      for (int i = 0; i < arity && expected < 0; i++) {
        Set<Integer> values = new HashSet<>();
        boolean unique = true;
        for (int[] t : tuples) {
          unique &= values.add(t[i]);
        }
        expected = unique ? i : -1;
      }
      for (HybridTable table : List.of(first, second)) {
        assertThat(table.keyColumn()).isEqualTo(expected);
        for (int v = -25; v < 100 && expected >= 0; v++) {
          int[] row = null;
          for (int[] t : tuples) {
            row = t[expected] == v ? t : row;
          }
          for (int c = 0; c < arity; c++) {
            assertThat(table.keyedValue(c, v, -99)).isEqualTo(row == null ? -99 : row[c]);
          }
        }
      }
    }
  }

  @Test
  void diffnKChecksBoxesFixedBeforeARaisedLevel() {
    Store store = new Store();
    IntVar[][] r = overlappingRectanglesVars(store);
    IntVar[][] origin = {{r[0][0], r[0][1]}, {r[1][0], r[1][1]}};
    IntVar[][] length = {{r[0][2], r[0][3]}, {r[1][2], r[1][3]}};
    store.impose(new DiffnK(origin, length, true));
    fixOverlappingRectangles(store, r);
    store.raiseLevelBeforeConsistency = true;
    assertThat(store.consistency()).isFalse();
  }

  /** Two rectangles [x, y, width, height] over 0..2, fixed by fixOverlappingRectangles. */
  private static IntVar[][] overlappingRectanglesVars(Store store) {
    IntVar[][] r = new IntVar[2][4];
    for (int i = 0; i < 2; i++) {
      for (int j = 0; j < 4; j++) {
        r[i][j] = new IntVar(store, "r" + i + "_" + j, 0, 2);
      }
    }
    return r;
  }

  /** Fixes the rectangles to (2, 1, 1, 1) and (2, 0, 1, 2), which overlap at (2, 1). */
  private static void fixOverlappingRectangles(Store store, IntVar[][] r) {
    int[][] values = {{2, 1, 1, 1}, {2, 0, 1, 2}};
    for (int i = 0; i < 2; i++) {
      for (int j = 0; j < 4; j++) {
        r[i][j].domain.in(store.level, r[i][j], values[i][j], values[i][j]);
      }
    }
  }

  private static int root(int[] parent, int v) {
    while (parent[v] != v) {
      v = parent[v];
    }
    return v;
  }

  /**
   * Tree cuts take a node Boolean that is not a column of the relaxation as the constant of its
   * bound: made at a first solve above the root under n0 <= 0, a cut kept that bound after the
   * backtrack and the search ended at one edge of the triangle in place of two. The relaxation now
   * stops solving once the bounds its tree cuts took no longer hold.
   */
  @Test
  void treeCutsOfAFirstSolveUnderDecisionsDoNotOutliveIt() {
    Store store = new Store();
    IntVar[] n = new IntVar[3];
    IntVar[] e = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      n[i] = new IntVar(store, "n" + i, 0, 1);
      e[i] = new IntVar(store, "e" + i, 0, 1);
    }
    IntVar cost = new IntVar(store, "cost", -3, 0);
    store.impose(
        new LinearInt(new IntVar[] {e[0], e[1], e[2], cost}, new int[] {1, 1, 1, 1}, "==", 0));
    store.impose(new LinearInt(new IntVar[] {e[0], e[1], e[2]}, new int[] {2, 2, 3}, "<=", 6));
    store.impose(new Forest(n, e, new int[] {0, 1, 0}, new int[] {1, 2, 2}));
    store.setLevel(1);
    assertThat(store.consistency()).isTrue();
    LinearRelaxation r =
        LinearRelaxation.of(
            store, cost, false, List.of(), List.of(), Set.of(), LinearRelaxation.Simplex.DENSE);
    store.impose(r);
    store.setLevel(2);
    n[0].domain.inMax(2, n[0], 0);
    assertThat(store.consistency()).isTrue();
    assertThat(r.treeCuts).isPositive();
    store.removeLevel(2);
    store.setLevel(1);
    IntVar[] all = {e[0], e[1], e[2], n[0], n[1], n[2]};
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    assertThat(
            search.labeling(store, new InputOrderSelect<>(store, all, new IndomainMax<>()), cost))
        .isTrue();
    assertThat(search.getCostValue()).isEqualTo(-2);
  }

  @Test
  void forestCutsHoldOnEveryForest() {
    // the generalized subtour elimination cuts of a Forest (SuccessorForestDetector) cut off a
    // fractional cycle and hold on every assignment the Forest accepts, over all 0/1 assignments
    // of 4 nodes and the 6 edges between them
    int[] tail = {0, 0, 0, 1, 1, 2};
    int[] head = {1, 2, 3, 2, 3, 3};
    Store store = new Store();
    IntVar[] ns = new IntVar[4];
    IntVar[] es = new IntVar[6];
    for (int i = 0; i < ns.length; i++) {
      ns[i] = new IntVar(store, "n" + i, 0, 1);
    }
    for (int e = 0; e < es.length; e++) {
      es[e] = new IntVar(store, "e" + e, 0, 1);
    }
    Forest forest = new Forest(ns, es, tail, head);
    TreeCuts cuts = TreeCuts.of(forest);
    assertThat(cuts).isNotNull();
    // the triangle 0-1-2 with its edges at 1 and at 0.8 (node 3 out): 3 and 2.4 > 3 - 1
    double[][] points = {{1, 1, 1, 1, 1, 1, 0, 1, 0, 0}, {1, 1, 1, 0, 0.8, 0.8, 0, 0.8, 0, 0}};
    List<TreeCuts.Cut> found = new ArrayList<>();
    for (double[] point : points) {
      List<TreeCuts.Cut> c = cuts.separate(point, 10);
      assertThat(c).isNotEmpty();
      found.addAll(c);
    }
    int forests = 0;
    for (int bits = 0; bits < 1 << 10; bits++) {
      int level = store.level;
      store.setLevel(level + 1);
      int[] value = new int[10];
      for (int a = 0; a < 10; a++) {
        value[a] = bits >> a & 1;
        IntVar v = a < 4 ? ns[a] : es[a - 4];
        v.domain.in(store.level, v, value[a], value[a]);
      }
      if (forest.satisfied()) {
        forests++;
        for (TreeCuts.Cut cut : found) {
          int lhs = 0;
          for (int e : cut.edges()) {
            lhs += value[4 + e];
          }
          for (int i : cut.nodes()) {
            lhs -= value[i];
          }
          assertThat(lhs).as("cut on assignment %s", Arrays.toString(value)).isLessThanOrEqualTo(0);
        }
      }
      store.removeLevel(level + 1);
      store.setLevel(level);
    }
    // as many assignments as a plain count over all subsets gives
    assertThat(forests).isEqualTo(countForests(tail, head, 4));
  }

  @Test
  void forestChecksItsArgumentsAndCopies() {
    Store store = new Store();
    IntVar[] ns = {new IntVar(store, 0, 1), new IntVar(store, 0, 1), new IntVar(store, 0, 1)};
    IntVar[] es = {new IntVar(store, 0, 1), new IntVar(store, 0, 1)};
    int[] tail = {0, 1};
    int[] head = {1, 2};
    // each bound of each check is crossed by one value
    int[][][] edges = {
      {{0}, {1, 2}}, {{0, 1}, {1}}, {{0, 3}, head}, {{-1, 1}, head}, {tail, {1, 3}}, {tail, {-1, 2}}
    };
    for (int[][] edge : edges) {
      assertThatThrownBy(() -> new Forest(ns, es, edge[0], edge[1]))
          .isInstanceOf(IllegalArgumentException.class);
    }
    for (IntVar bad : new IntVar[] {new IntVar(store, -1, 1), new IntVar(store, 0, 2)}) {
      assertThatThrownBy(() -> new Forest(ns, new IntVar[] {es[0], bad}, tail, head))
          .isInstanceOf(IllegalArgumentException.class);
      assertThatThrownBy(() -> new Forest(new IntVar[] {ns[0], ns[1], bad}, es, tail, head))
          .isInstanceOf(IllegalArgumentException.class);
    }
    assertThatThrownBy(() -> new Forest(null, es, tail, head))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new Forest(ns, null, tail, head))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new Forest(ns, es, null, head))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new Forest(ns, es, tail, null))
        .isInstanceOf(IllegalArgumentException.class);
    Forest forest = new Forest(ns, es, tail, head);
    assertThat(forest.arguments()).hasSize(5);
    // not yet ground: not satisfied, whatever is fixed
    es[0].domain.in(store.level, es[0], 1, 1);
    assertThat(forest.satisfied()).isFalse();
    for (IntVar v : ns) {
      v.domain.in(store.level, v, 1, 1);
    }
    assertThat(forest.satisfied()).isFalse();
    es[1].domain.in(store.level, es[1], 0, 0);
    assertThat(forest.satisfied()).isTrue();
    Store copy = new Store();
    Map<Var, Var> copies = new HashMap<>();
    VarMap map =
        new VarMap() {
          @Override
          public Store target() {
            return copy;
          }

          @Override
          @SuppressWarnings("unchecked")
          public <V extends Var> V get(V v) {
            return (V)
                copies.computeIfAbsent(
                    v, k -> new IntVar(copy, ((IntVar) k).min(), ((IntVar) k).max()));
          }
        };
    Forest other = forest.copy(map);
    assertThat(other.arguments()).hasSize(5);
    assertThat(other.toString()).contains("Forest(").contains("[0, 1]").contains("[1, 2]");
  }

  // the assignments of nodes and edges where every selected edge joins two selected nodes and the
  // selected edges have no cycle, by a plain count over all subsets
  private static int countForests(int[] tail, int[] head, int n) {
    int count = 0;
    for (int nodes = 0; nodes < 1 << n; nodes++) {
      for (int edges = 0; edges < 1 << tail.length; edges++) {
        boolean ok = true;
        int[] parent = new int[n];
        for (int i = 0; i < n; i++) {
          parent[i] = i;
        }
        for (int e = 0; e < tail.length && ok; e++) {
          if ((edges >> e & 1) == 1) {
            int a = tail[e];
            int b = head[e];
            ok = (nodes >> a & 1) == 1 && (nodes >> b & 1) == 1;
            while (parent[a] != a) {
              a = parent[a];
            }
            while (parent[b] != b) {
              b = parent[b];
            }
            ok &= a != b;
            parent[a] = b;
          }
        }
        if (ok) {
          count++;
        }
      }
    }
    return count;
  }

  /**
   * Every term |a * x[i] - b| of a deviation is a multiple of g = gcd(a, b) and congruent to a *
   * x[i] - b modulo 2g, so the deviation is congruent to a * sum - n * b modulo 2g; a spread is
   * congruent to g (a * sum - n * b) modulo 2g<sup>2</sup>. Here the deviation is a multiple of 8
   * and the spread is even.
   */
  @Test
  void balancingCostsKeepTheirResidue() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 3);
    }
    IntVar d = new IntVar(store, "d", 0, 0);
    d.addDom(4, 14);
    store.impose(new Deviation(x, 4, 4, 4, d));
    assertThat(store.consistency()).isTrue();
    assertThat(d.min()).isZero();
    assertThat(d.max()).isEqualTo(8);

    store = new Store();
    IntVar[] y = new IntVar[3];
    for (int i = 0; i < y.length; i++) {
      y[i] = new IntVar(store, "y" + i, 0, 3);
    }
    IntVar s = new IntVar(store, "s", 0, 7);
    store.impose(new Spread(y, 4, s));
    assertThat(store.consistency()).isTrue();
    assertThat(s.singleton(6)).as(s.toString()).isTrue();
  }

  /**
   * A present interval of a span starts no earlier than the master and ends no later, so the master
   * lasts at least as long as it.
   */
  @Test
  void spanLastsAtLeastAsLongAsAPresentInterval() {
    Store store = new Store();
    IntVar p0 = new IntVar(store, "mp", 1, 1);
    IntVar s0 = new IntVar(store, "ms", 0, 3);
    IntVar d0 = new IntVar(store, "md", 0, 2);
    IntVar[] p = {new IntVar(store, "p0", 0, 1), new IntVar(store, "p1", 1, 1)};
    IntVar[] st = {new IntVar(store, "s0", 0, 0), new IntVar(store, "s1", 0, 3)};
    st[0].addDom(2, 2);
    IntVar[] d = {new IntVar(store, "d0", 0, 2), new IntVar(store, "d1", 1, 2)};
    store.impose(new org.jacop.constraints.Span(p0, s0, d0, p, st, d));
    assertThat(store.consistency()).isTrue();
    assertThat(d0.min()).isEqualTo(1);

    // an interval longer than the master is absent, and so is the master without other intervals
    store = new Store();
    IntVar q0 = new IntVar(store, "mp", 0, 1);
    IntVar[] q = {new IntVar(store, "p0", 0, 1)};
    store.impose(
        new org.jacop.constraints.Span(
            q0,
            new IntVar(store, "ms", 0, 3),
            new IntVar(store, "md", 0, 0),
            q,
            new IntVar[] {new IntVar(store, "s0", 0, 3)},
            new IntVar[] {new IntVar(store, "d0", 1, 2)}));
    assertThat(store.consistency()).isTrue();
    assertThat(q[0].max()).isZero();
    assertThat(q0.max()).isZero();

    // the only present interval is the master: it has the master's duration
    store = new Store();
    IntVar[] r = {new IntVar(store, "p0", 0, 0), new IntVar(store, "p1", 1, 1)};
    IntVar[] e = {new IntVar(store, "d0", 0, 2), new IntVar(store, "d1", 1, 2)};
    store.impose(
        new org.jacop.constraints.Span(
            new IntVar(store, "mp", 1, 1),
            new IntVar(store, "ms", 0, 3),
            new IntVar(store, "md", 2, 2),
            r,
            new IntVar[] {new IntVar(store, "s0", 0, 3), new IntVar(store, "s1", 0, 3)},
            e));
    assertThat(store.consistency()).isTrue();
    assertThat(e[1].singleton(2)).isTrue();
  }

  /**
   * Alternative unifies the master with its present interval value by value and Span makes the
   * master present once its duration loses 0, so a hole in a domain must wake them.
   */
  @Test
  void optionalIntervalsWakeOnHoles() {
    Store store = new Store();
    IntVar ms = new IntVar(store, "ms", 1, 1);
    ms.addDom(3, 3);
    IntVar[] p = {new IntVar(store, "p0", 0, 1), new IntVar(store, "p1", 0, 1)};
    IntVar[] d = {new IntVar(store, "d0", 0, 2), new IntVar(store, "d1", 0, 2)};
    store.impose(
        new org.jacop.constraints.Alternative(
            new IntVar(store, "mp", 1, 1),
            ms,
            new IntVar(store, "md", 1, 1),
            p,
            new IntVar[] {new IntVar(store, "s0", 0, 3), new IntVar(store, "s1", 0, 3)},
            d));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    d[1].domain.inComplement(store.level, d[1], 1);
    assertThat(store.consistency()).isTrue();
    assertThat(p[1].max()).isZero();
    assertThat(p[0].min()).isEqualTo(1);

    store = new Store();
    IntVar mp = new IntVar(store, "mp", 0, 1);
    IntVar md = new IntVar(store, "md", -1, 2);
    store.impose(
        new org.jacop.constraints.Span(
            mp,
            new IntVar(store, "ms", 0, 3),
            md,
            new IntVar[] {new IntVar(store, "p0", 0, 1)},
            new IntVar[] {new IntVar(store, "s0", 0, 3)},
            new IntVar[] {new IntVar(store, "d0", 0, 2)}));
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    md.domain.inComplement(store.level, md, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(mp.min()).isEqualTo(1);
  }

  /** An EqBool over a single variable holds whatever its value, so the result is 1. */
  @Test
  void eqBoolOfOneVariableHolds() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    store.impose(new EqBool(new IntVar[] {x}, y));
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isEqualTo(1);
    assertThat(x.max() - x.min()).isEqualTo(1);
  }

  /**
   * Sum read the bounds of the sum before narrowing it: with x0 = x2 = 3, x1 in {-2, -1} and the
   * sum in {4, 6, 7}, the sum becomes 4 through its hole, which leaves x1 = -2, but the variables
   * were not narrowed and the constraint stopped short of its fixpoint.
   */
  @Test
  void sumFollowsTheSumThroughAHole() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 3, 3);
    IntVar x1 = valuesVar(store, "x1", -2, -1);
    IntVar x2 = new IntVar(store, "x2", 3, 3);
    IntVar sum = valuesVar(store, "sum", 4, 6, 7);
    store.impose(new Sum(new IntVar[] {x0, x1, x2}, sum));
    assertThat(store.consistency()).isTrue();
    assertThat(sum.value()).isEqualTo(4);
    assertThat(x1.value()).isEqualTo(-2);
  }

  /**
   * The condition of a DisjointConditional pair was never fixed: when the compulsory parts of the
   * two rectangles overlap, they cannot be kept apart and the condition is 0.
   */
  @Test
  void disjointConditionalReleasesAPairThatMustOverlap() {
    Store store = new Store();
    IntVar[][] r = {
      {new IntVar(store, "x1", 0, 0), new IntVar(store, "y1", 0, 0), one(store), one(store)},
      {new IntVar(store, "x2", 0, 0), new IntVar(store, "y2", 0, 0), oneTwo(store), one(store)}
    };
    IntVar c = new IntVar(store, "c", 0, 1);
    store.impose(new DisjointConditional(r, List.of(List.of(1, 2)), List.of(c)));
    assertThat(store.consistency()).isTrue();
    assertThat(c.max()).isZero();
  }

  /**
   * MaxCliqueBound.satisfied() read the value of a vertex in conflict with a vertex fixed to 1
   * before checking that it is fixed, and threw.
   */
  @Test
  void maxCliqueBoundSatisfiedWithAnOpenVertex() {
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 1, 1), new IntVar(store, "x1", 0, 1), new IntVar(store, "x2", 0, 0)
    };
    IntVar sum = new IntVar(store, "sum", 1, 1);
    MaxCliqueBound c = new MaxCliqueBound(x, new int[][] {{1}, {}, {}}, sum);
    store.impose(c);
    assertThat(c.satisfied()).isFalse();
  }

  /**
   * ConditionalSelect was woken only by bound changes, but a hole can rule a branch out: x0 = 3 and
   * y loses 3 inside its bounds, so the first branch can no longer be selected and b0 = 0.
   */
  @Test
  void conditionalSelectWakesOnAHole() {
    Store store = new Store();
    IntVar b0 = new IntVar(store, "b0", 0, 1);
    IntVar b1 = new IntVar(store, "b1", 0, 1);
    IntVar x0 = new IntVar(store, "x0", 3, 3);
    IntVar x1 = new IntVar(store, "x1", 1, 4);
    IntVar y = new IntVar(store, "y", 1, 4);
    store.impose(new ConditionalSelect(new IntVar[] {b0, b1}, new IntVar[] {x0, x1}, y));
    assertThat(store.consistency()).isTrue();
    assertThat(b0.max()).isEqualTo(1);
    store.setLevel(1);
    y.domain.inComplement(1, y, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(b0.max()).isZero();
  }

  private static IntVar valuesVar(Store store, String name, int... values) {
    IntVar v = new IntVar(store, name);
    for (int value : values) {
      v.addDom(value, value);
    }
    return v;
  }

  /**
   * After a forbidden region a rectangle's length was limited by the gap between the region and the
   * interval of its start domain that met the region, not the least start before the region, and
   * starts past the region were left out when the domain had a hole right at its end.
   */
  @Test
  void disjointKeepsTheLengthsOfStartsAcrossHoles() {
    // B (x 2, y 0 or 2) fits on top of A ([1, 3) x [0, 1)) with any height
    Store store = new Store();
    IntVar by = valuesVar(store, "by", 0, 2);
    IntVar bh = valuesVar(store, "bh", 0, 1, 2);
    store.impose(
        new Disjoint(
            new IntVar[] {valuesVar(store, "ax", 1), valuesVar(store, "bx", 2)},
            new IntVar[] {valuesVar(store, "ay", 0), by},
            new IntVar[] {valuesVar(store, "aw", 2), valuesVar(store, "bw", 1)},
            new IntVar[] {valuesVar(store, "ah", 1), bh}));
    assertThat(store.consistency()).isTrue();
    assertThat(bh.max()).isEqualTo(2);

    // B at x 0 may be 1 wide next to A ([1 or 2, +2) x [0, 2))
    store = new Store();
    IntVar bw = valuesVar(store, "bw", 0, 1, 2);
    store.impose(
        new Disjoint(
            new IntVar[] {valuesVar(store, "ax", 1, 2), valuesVar(store, "bx", 0, 2)},
            new IntVar[] {valuesVar(store, "ay", 0), valuesVar(store, "by", 0)},
            new IntVar[] {valuesVar(store, "aw", 2), bw},
            new IntVar[] {valuesVar(store, "ah", 2), valuesVar(store, "bh", 1, 2)}));
    assertThat(store.consistency()).isTrue();
    assertThat(bw.max()).isPositive();
  }

  /** A rectangle of Disjoint 0 long in both dimensions is a point and may not lie in another. */
  @Test
  void disjointRejectsAPointInsideARectangle() {
    Store store = new Store();
    IntVar[] fixed = {
      valuesVar(store, "ax", 1), valuesVar(store, "px", 2),
      valuesVar(store, "ay", 0), valuesVar(store, "py", 1),
      valuesVar(store, "aw", 2), valuesVar(store, "pw", 0),
      valuesVar(store, "ah", 2), valuesVar(store, "ph", 0)
    };
    Disjoint c =
        new Disjoint(
            new IntVar[] {fixed[0], fixed[1]},
            new IntVar[] {fixed[2], fixed[3]},
            new IntVar[] {fixed[4], fixed[5]},
            new IntVar[] {fixed[6], fixed[7]});
    store.impose(c);
    assertThat(c.satisfied()).isFalse();
    assertThat(store.consistency()).isFalse();
  }

  /**
   * A rectangle of width 0 may lie on the common border of two touching rectangles: B at x = 2
   * between A (x in [0, 2)) and C (x in [2, 3)). The merged barrier of A and C left no gap, so
   * Disjoint forced the height of B to 0 although B = (2, 1, 0, 2) is a solution.
   */
  @Test
  void disjointLetsASegmentLieOnTheBorderOfTouchingRectangles() {
    Store store = new Store();
    IntVar bh = new IntVar(store, "bh", 0, 2);
    store.impose(
        new Disjoint(
            new IntVar[] {
              new IntVar(store, "ax", 0, 0),
              new IntVar(store, "bx", 1, 2),
              new IntVar(store, "cx", 2, 2)
            },
            new IntVar[] {
              new IntVar(store, "ay", 0, 1),
              new IntVar(store, "by", 1, 1),
              new IntVar(store, "cy", 1, 1)
            },
            new IntVar[] {
              new IntVar(store, "aw", 2, 2),
              new IntVar(store, "bw", 0, 2),
              new IntVar(store, "cw", 1, 1)
            },
            new IntVar[] {new IntVar(store, "ah", 2, 2), bh, new IntVar(store, "ch", 1, 1)},
            false));
    assertThat(store.consistency()).isTrue();
    assertThat(bh.max()).isEqualTo(2);
  }

  /**
   * A successor variable of ArcTimes that is also a time variable queues nodes while the constraint
   * prunes it; they were dropped at the end of the pass. Here t0 = t1 = x1, so node 1 can follow
   * neither node 0 (t1 &ge; t0 + 1) nor itself (lag 1), and node 1 cannot reach node 0 (t0 &ge; t1
   * + 2): there is no solution, but the root propagation stopped once x1 was pruned.
   */
  @Test
  void arcTimesFollowsItsOwnPruningOfASharedVariable() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 3);
    IntVar x1 = new IntVar(store, "x1", 1, 2);
    IntVar x2 = new IntVar(store, "x2", 2, 3);
    IntVar t2 = new IntVar(store, "t2", 0, 4);
    store.impose(
        new org.jacop.constraints.ArcTimes(
            new IntVar[] {x0, x1, x2},
            1,
            new IntVar[] {x1, x1, t2},
            new long[][] {{2, 1, 1}, {2, 1, -1}, {2, 0, -1}}));
    assertThat(store.consistency()).isFalse();
  }

  /** XmulYeqC divided c by y's whole interval around 0, which kept every factor up to |c|. */
  @Test
  void xmulYeqCKeepsOnlyDivisorsOfC() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -2, 1);
    IntVar y = new IntVar(store, "y", -2, 1);
    store.impose(new XmulYeqC(x, y, 2));
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().toString()).isEqualTo("{-2..-1}");
    assertThat(y.dom().toString()).isEqualTo("{-2..-1}");

    Store zero = new Store();
    IntVar a = new IntVar(zero, "a", -3, -1);
    a.addDom(1, 3);
    IntVar b = new IntVar(zero, "b", -1, 1);
    zero.impose(new XmulYeqC(a, b, 0));
    assertThat(zero.consistency()).isTrue();
    assertThat(b.value()).isZero();

    Store large = new Store();
    IntVar p = new IntVar(large, "p", -1000, 1000);
    IntVar q = new IntVar(large, "q", -1000, 1000);
    large.impose(new XmulYeqC(p, q, 999_983 * 2));
    assertThat(large.consistency()).isFalse();
  }

  // ConsistencyChecker repeated mode: an arc variable that is also an arrival time was pruned by
  // the time bounds of the same pass, which left every variable fixed to a set of predecessors that
  // is no circuit; SequenceMdd repeats its pass while it prunes
  @Test
  public void testSequenceMddWithAnArcThatIsAlsoATimeAcceptsOnlyCircuits() {
    int none = org.jacop.constraints.SequenceMdd.NONE;
    int[][] travel = {{1, 2, 2}, {2, 0, 0}, {0, 1, 1}};
    int[] delta = {1, 0, 0};
    long expected = 0;
    int[] outValues = {0, 1, 2, 3, 5};
    for (int a0 = 1; a0 <= 2; a0++) {
      for (int a1 : new int[] {0, 2}) {
        for (int a2 = 0; a2 <= 2; a2++) {
          for (int o0 : outValues) {
            for (int o1 : outValues) {
              int[] arc = {a0, a1, a2};
              int[] in = {a0, a2, a2};
              int[] out = {o0, o1, o0};
              if (Arrays.stream(arc).distinct().count() != 3) {
                continue;
              }
              int[] succ = new int[3];
              for (int i = 0; i < 3; i++) {
                succ[arc[i]] = i;
              }
              boolean ok = succ[succ[succ[0]]] == 0 && succ[0] != 0 && succ[succ[0]] != 0;
              for (int at = 0, k = 0; ok && k < 3; k++, at = succ[at]) {
                int next = succ[at];
                ok = travel[at][next] == none || in[next] >= out[at] + travel[at][next];
              }
              for (int j = 1; ok && j < 3; j++) {
                ok = delta[j] == none || out[j] >= in[j] + delta[j];
              }
              if (ok) {
                expected++;
              }
            }
          }
        }
      }
    }
    Store store = new Store();
    IntVar a0 = new IntVar(store, "a0", 1, 2);
    IntVar a1 = new IntVar(store, "a1", 0, 0);
    a1.addDom(2, 2);
    IntVar a2 = new IntVar(store, "a2", 0, 2);
    IntVar o0 = new IntVar(store, "o0", 0, 3);
    o0.addDom(5, 5);
    IntVar o1 = new IntVar(store, "o1", 0, 3);
    o1.addDom(5, 5);
    store.impose(
        new org.jacop.constraints.SequenceMdd(
            new IntVar[] {a0, a1, a2},
            true,
            0,
            new IntVar[] {a0, a2, a2},
            new IntVar[] {o0, o1, o0},
            travel,
            delta,
            0,
            2));
    assertThat((long) countSolutions(store, new IntVar[] {a0, a1, a2, o0, o1}, new Random(1)))
        .isEqualTo(expected);
  }

  /** 65536 * 65536 wraps to 0 in int: the reification must not call the product equal to 0. */
  @Test
  public void testReifiedXmulYeqCWithAProductBeyondIntIsFalse() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 65536, 65536);
    IntVar y = new IntVar(store, "y", 65536, 65536);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new XmulYeqC(x, y, 0), b));
    assertThat(store.consistency()).isTrue();
    assertThat(b.singleton(0)).isTrue();
  }

  /** As above for a constant factor, the form int_lin_eq_reif([65536], [x], 0, b) is posted in. */
  @Test
  public void testReifiedXmulCeqZWithAProductBeyondIntIsFalse() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 0);
    x.addDom(65536, 65536);
    IntVar z = new IntVar(store, "z", 0, 0);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new XmulCeqZ(x, 65536, z), b));
    store.impose(new XeqC(x, 65536));
    assertThat(store.consistency()).isTrue();
    assertThat(b.singleton(0)).isTrue();
  }

  /** The negation removed the wrapped product 0 from z, the only value of z. */
  @Test
  public void testNegatedXmulCeqZKeepsTheWrappedProductInZ() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 65536, 65536);
    IntVar z = new IntVar(store, "z", 0, 0);
    store.impose(new Not(new XmulCeqZ(x, 65536, z)));
    assertThat(store.consistency()).isTrue();
  }

  /** c - y.max() + 1 wrapped to a large positive bound for c near the smallest int. */
  @Test
  public void testXplusYgtCWithAConstantNearTheSmallestIntHolds() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -10, -5);
    IntVar y = new IntVar(store, "y", 0, 10);
    store.impose(new org.jacop.constraints.XplusYgtC(x, y, -2147483642));
    assertThat(store.consistency()).isTrue();
    assertThat(x.dom().getSize()).isEqualTo(6);
    assertThat(y.dom().getSize()).isEqualTo(11);
  }

  /**
   * The fixed part of the sum passes an int (5 * 500,000,000) before negative terms bring the sum
   * back: the trailed fixed part was clamped to the largest int and later taken for the sum.
   */
  @Test
  public void testSumKeepsAFixedPartBeyondInt() {
    Store store = new Store();
    IntVar[] v = new IntVar[100];
    for (int i = 0; i < 5; i++) {
      v[i] = new IntVar(store, "x" + i, 500000000, 500000000);
    }
    for (int i = 5; i < 10; i++) {
      v[i] = new IntVar(store, "y" + i, -500000000, 0);
    }
    for (int i = 10; i < v.length; i++) {
      v[i] = new IntVar(store, "z" + i, 0, 0);
    }
    IntVar sum = new IntVar(store, "S", -536870000, 536870000);
    store.impose(new Sum(v, sum));
    IntVar[] decisions = Arrays.copyOfRange(v, 5, 11);
    decisions[5] = sum;
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    assertThat(search.labeling(store, new SimpleSelect<>(decisions, null, new IndomainMin<>())))
        .isTrue();
    long real = 0;
    for (IntVar x : v) {
      real += x.value();
    }
    assertThat((long) sum.value()).isEqualTo(real);
  }

  /** Five mandatory parts of 500,000,000 overlap: their profile wrapped in int below the limit. */
  @Test
  public void testCumulativeBasicFailsOnAProfileBeyondInt() {
    Store store = new Store();
    int n = 5;
    IntVar[] s = new IntVar[n];
    IntVar[] d = new IntVar[n];
    IntVar[] r = new IntVar[n];
    for (int i = 0; i < n; i++) {
      s[i] = new IntVar(store, "s" + i, 0, 0);
      d[i] = new IntVar(store, "d" + i, 2, 2);
      r[i] = new IntVar(store, "r" + i, 500000000, 500000000);
    }
    IntVar limit = new IntVar(store, "limit", 500000000, 500000000);
    store.impose(new org.jacop.constraints.cumulative.CumulativeBasic(s, d, r, limit));
    assertThat(store.consistency()).isFalse();
  }

  /**
   * Assignment propagated only the recent pruning of a changed variable, which is empty when the
   * change belongs to a level below the one of the consistency: a constraint imposed after the
   * change (Alldistinct) raised the store level, and x = [1, 0, 2], d = [0, 1, 2] was accepted.
   */
  @Test
  void assignmentSeesChangesBeforeARaisedLevel() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    IntVar[] d = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 2);
      d[i] = new IntVar(store, "d" + i, 0, 2);
    }
    IntVar u = new IntVar(store, "u", 0, 1);
    IntVar w = new IntVar(store, "w", 0, 1);
    store.impose(new Assignment(x, d));
    assertThat(store.consistency()).isTrue();
    int[] xv = {1, 0, 2};
    int[] dv = {0, 1, 2};
    for (int i = 0; i < 3; i++) {
      x[i].domain.in(store.level, x[i], xv[i], xv[i]);
      d[i].domain.in(store.level, d[i], dv[i], dv[i]);
    }
    store.impose(new Alldistinct(new IntVar[] {u, w}));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void assignmentOnUnboundedVariablesEnumeratesOnlyPrunedIndexes() {
    // Assignment enumerated every value pruned from a variable before skipping those outside the
    // index range, about 10^9 values per variable narrowed from MIN_INT..MAX_INT to the indexes
    // (tens of seconds for inverse in FlatZinc, where var int is unbounded).
    int n = 5;
    int[][] excluded = {{0, 1}, {2, 3}, {4, 0}};
    long decomposition = assignmentSolutions(n, excluded, false);
    assertThat(decomposition).isEqualTo(64);
    long solutions =
        assertTimeoutPreemptively(
            Duration.ofSeconds(2), () -> assignmentSolutions(n, excluded, true));
    assertThat(solutions).isEqualTo(decomposition);
  }

  @Test
  void binpackingOnUnboundedItemsEnumeratesOnlyChangedBins() {
    // Binpacking enumerated every value an item lost, or its whole previous domain, before skipping
    // the values that are no bin: an unbounded item narrowed above level 0 before the first
    // consistency (a constraint imposed during search) cost about 10^9 values.
    int[] weights = {2, 1, 1, 3, 1, 1, 1, 1};
    long decomposition = binpackingSolutions(weights, 3, false);
    assertThat(decomposition).isPositive();
    long solutions =
        assertTimeoutPreemptively(
            Duration.ofSeconds(2), () -> binpackingSolutions(weights, 3, true));
    assertThat(solutions).isEqualTo(decomposition);
  }

  private static long binpackingSolutions(int[] weights, int bins, boolean global) {
    Store store = new Store();
    int n = weights.length;
    IntVar[] item = new IntVar[n];
    IntVar[] load = new IntVar[bins];
    for (int i = 0; i < n; i++) {
      item[i] =
          global
              ? new IntVar(store, "b" + i, IntDomain.MIN_INT, IntDomain.MAX_INT)
              : new IntVar(store, "b" + i, 0, bins - 1);
    }
    for (int j = 0; j < bins; j++) {
      load[j] = new IntVar(store, "l" + j, 0, 4);
    }
    if (global) {
      store.impose(new Binpacking(item, load, weights, 0));
      store.setLevel(store.level + 1);
      for (IntVar b : item) {
        b.domain.in(store.level, b, 0, bins - 1);
      }
    } else {
      for (int j = 0; j < bins; j++) {
        IntVar[] in = new IntVar[n];
        for (int i = 0; i < n; i++) {
          in[i] = new BooleanVar(store);
          store.impose(new Reified(new XeqC(item[i], j), in[i]));
        }
        store.impose(new LinearInt(in, weights, "==", load[j]));
      }
    }
    Search<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.labeling(store, new SimpleSelect<>(item, null, new IndomainMin<>()));
    return search.getSolutionListener().solutionsNo();
  }

  private static long assignmentSolutions(int n, int[][] excluded, boolean global) {
    Store store = new Store();
    IntVar[] x = new IntVar[n];
    IntVar[] d = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] =
          global
              ? new IntVar(store, "x" + i, IntDomain.MIN_INT, IntDomain.MAX_INT)
              : new IntVar(store, "x" + i, 0, n - 1);
      d[i] =
          global
              ? new IntVar(store, "d" + i, IntDomain.MIN_INT, IntDomain.MAX_INT)
              : new IntVar(store, "d" + i, 0, n - 1);
    }
    if (global) {
      store.impose(new Assignment(x, d));
    } else {
      for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
          BooleanVar b = new BooleanVar(store);
          store.impose(new Reified(new XeqC(x[i], j), b));
          store.impose(new Reified(new XeqC(d[j], i), b));
        }
      }
    }
    for (int[] pair : excluded) {
      store.impose(new XneqC(x[pair[0]], pair[1]));
    }
    IntVar[] all = Stream.concat(Arrays.stream(x), Arrays.stream(d)).toArray(IntVar[]::new);
    Search<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    SelectChoicePoint<IntVar> select = new SimpleSelect<>(all, null, new IndomainMin<>());
    search.labeling(store, select);
    return search.getSolutionListener().solutionsNo();
  }

  /**
   * DiffnK skipped the boxes fixed before the current level as already checked, also after its
   * first pruning. Segments fixed after a consistency at level 0 reached the next pruning only at
   * level 1, as a constraint imposed in between (Alldistinct) raised the store level, and the
   * overlapping segments [1, 3) and [2, 4) were accepted.
   */
  @Test
  void diffnKChecksBoxesFixedBeforeARaisedLevelAfterAPruning() {
    Store store = new Store();
    IntVar[][] origin = {{new IntVar(store, "o0", 0, 4)}, {new IntVar(store, "o1", 0, 4)}};
    IntVar[][] length = {{new IntVar(store, "l0", 2, 2)}, {new IntVar(store, "l1", 2, 2)}};
    IntVar u = new IntVar(store, "u", 0, 1);
    IntVar w = new IntVar(store, "w", 0, 1);
    store.impose(new DiffnK(origin, length, true));
    assertThat(store.consistency()).isTrue();
    origin[0][0].domain.in(store.level, origin[0][0], 1, 1);
    origin[1][0].domain.in(store.level, origin[1][0], 2, 2);
    store.impose(new Alldistinct(new IntVar[] {u, w}));
    assertThat(store.consistency()).isFalse();
  }

  /**
   * ValuePrecede imposed again (LcgSolver.lend and release impose the same object after removing
   * it) made its positions anew at 0 but skipped the initialisation, as the first imposition had
   * done it, and x2 lost the value 1 of the solution [1, 1, 1, 1].
   */
  @Test
  void valuePrecedeImposedAgainStartsFromFreshPositions() {
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 0, 1),
      new IntVar(store, "x1", 1, 2),
      new IntVar(store, "x2", 0, 2),
      new IntVar(store, "x3", 0, 1)
    };
    ValuePrecede c = new ValuePrecede(0, 2, x);
    store.impose(c);
    x[3].domain.in(0, x[3], 1, 1);
    assertThat(store.consistency()).isTrue();
    c.removeConstraint();
    store.setLevel(1);
    store.clearEntailed(c);
    c.impose(store);
    assertThat(store.consistency()).isTrue();
    store.setLevel(2);
    x[0].domain.in(2, x[0], 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(x[2].domain.contains(1)).isTrue();
  }

  /**
   * HybridTable imposed again (LcgSolver.release at the root, lend one level up) rebuilt its valid
   * tuples but skipped the first full filtering, as the first imposition had done it and nothing
   * had changed since; values without a tuple stayed and [0, 0, 2] was accepted later.
   */
  @Test
  void hybridTableImposedAgainFiltersInFull() {
    for (int level : new int[] {0, 1}) {
      Store store = new Store();
      IntVar[] x = {
        new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 0, 2), new IntVar(store, "x2", 0, 2)
      };
      int[][] tuples = {
        {2, 1, 0}, {1, 2, 0}, {2, 0, 2}, {0, 2, 0}, {1, 0, 2}, {1, 0, 1}, {2, 1, 0}
      };
      HybridTable c = new HybridTable(x, tuples, Integer.MIN_VALUE);
      store.impose(c);
      assertThat(store.consistency()).isTrue();
      c.removeConstraint();
      x[2].domain.in(0, x[2], 2, 2);
      store.setLevel(level);
      store.clearEntailed(c);
      c.impose(store);
      assertThat(store.consistency()).isTrue();
      assertThat(x[0].min()).as("level " + level).isEqualTo(1);
      assertThat(x[1].singleton(0)).as("level " + level).isTrue();
    }
  }

  /**
   * Knapsack, NetworkFlow and Geost listen to removeLevelLate and read there timestamps made by
   * impose. Imposed during search and then backtracked below the level of imposition, whose removal
   * empties those timestamps, they threw ArrayIndexOutOfBoundsException, also at the levels removed
   * later by the search.
   */
  @Test
  void constraintsImposedAboveTheRootSurviveBacktrackingBelowIt() {
    for (int kind = 0; kind < 4; kind++) {
      Store store = new Store();
      IntVar[] x = {
        new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 0, 2), new IntVar(store, "x2", 0, 2)
      };
      IntVar y = new IntVar(store, "y", 0, 10);
      IntVar z = new IntVar(store, "z", 0, 10);
      Knapsack knapsack =
          new Knapsack(new int[] {1, 2}, new int[] {1, 1}, new IntVar[] {x[0], x[1]}, y, z);
      if (kind == 3) {
        // LcgSolver.lend: imposed at the root, removed, imposed again one level up
        store.impose(knapsack);
        assertThat(store.consistency()).isTrue();
        knapsack.removeConstraint();
      }
      store.setLevel(1);
      switch (kind) {
        case 0, 3 -> {
          if (kind == 3) {
            store.clearEntailed(knapsack);
          }
          knapsack.impose(store);
        }
        case 1 ->
            store.imposeDecomposition(
                new SoftAlldifferent(
                    x, new IntVar(store, "cost", 0, 3), ViolationMeasure.VARIABLE_BASED));
        default -> {
          List<Shape> shapes = List.of(new Shape(0, new int[] {0}, new int[] {1}));
          List<GeostObject> objects = new ArrayList<>();
          for (int i = 0; i < 2; i++) {
            objects.add(
                new GeostObject(
                    i,
                    new IntVar[] {x[i]},
                    new IntVar(store, 0, 0),
                    new IntVar(store, 0, 0),
                    new IntVar(store, 1, 1),
                    new IntVar(store, 1, 1)));
          }
          store.impose(
              new Geost(objects, List.of(new NonOverlapping(objects, new int[] {0, 1})), shapes));
        }
      }
      assertThat(store.consistency()).as("kind %d", kind).isTrue();
      store.setLevel(2);
      x[0].domain.in(2, x[0], 1, 1);
      assertThat(store.consistency()).as("kind %d", kind).isTrue();
      store.removeLevel(2);
      store.setLevel(1);
      store.removeLevel(1);
      store.setLevel(0);
      // the search goes on without the constraint
      store.setLevel(1);
      x[1].domain.in(1, x[1], 0, 0);
      store.setLevel(2);
      x[2].domain.in(2, x[2], 0, 0);
      store.removeLevel(2);
      store.setLevel(1);
      store.removeLevel(1);
      store.setLevel(0);
      assertThat(x[1].getSize()).as("kind %d", kind).isEqualTo(3);
    }
  }

  @Test
  void arborescenceBoundFailsWithoutASpanningRoot() {
    // 0 -> 1 is the only edge: no root of {0, 2} reaches all three nodes
    Store store = new Store();
    IntVar root = new IntVar(store, "root", 0, 0);
    root.addDom(2, 2);
    IntVar e0 = new IntVar(store, "e0", 0, 1);
    IntVar cost = new IntVar(store, "cost", 0, 1);
    store.impose(
        new ArborescenceBound(
            3, new int[] {0}, new int[] {1}, new int[] {0}, root, new IntVar[] {e0}, cost, 0));
    assertThat(countSolutions(store, new IntVar[] {root, e0, cost}, new Random(1))).isZero();
    // random graphs over four nodes against brute force
    Random random = new Random(7);
    for (int trial = 0; trial < 60; trial++) {
      int n = 4;
      List<int[]> arcs = new ArrayList<>();
      for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
          if (i != j && random.nextInt(4) == 0) {
            arcs.add(new int[] {i, j, random.nextInt(5) - 1});
          }
        }
      }
      int m = arcs.size();
      int maxCost = random.nextInt(8);
      long expected = 0;
      for (int r = 0; r < n; r++) {
        for (int set = 0; set < 1 << m; set++) {
          int[] parent = new int[n];
          Arrays.fill(parent, -1);
          boolean ok = true;
          int sum = 0;
          for (int e = 0; ok && e < m; e++) {
            if ((set >> e & 1) == 1) {
              int[] a = arcs.get(e);
              ok = parent[a[1]] < 0 && a[1] != r;
              parent[a[1]] = a[0];
              sum += a[2];
            }
          }
          for (int v = 0; ok && v < n; v++) {
            int u = v;
            for (int steps = 0; ok && u != r; steps++) {
              ok = parent[u] >= 0 && steps < n;
              u = ok ? parent[u] : u;
            }
          }
          if (ok) {
            expected += Math.max(0, maxCost - Math.max(sum, -1) + 1);
          }
        }
      }
      Store st = new Store();
      IntVar rt = new IntVar(st, "root", 0, n - 1);
      IntVar[] es = new IntVar[m];
      int[] from = new int[m];
      int[] to = new int[m];
      int[] weights = new int[m];
      for (int e = 0; e < m; e++) {
        es[e] = new IntVar(st, "e" + e, 0, 1);
        from[e] = arcs.get(e)[0];
        to[e] = arcs.get(e)[1];
        weights[e] = arcs.get(e)[2];
      }
      IntVar c = new IntVar(st, "cost", -1, maxCost);
      st.impose(new ArborescenceBound(n, from, to, weights, rt, es, c, 0));
      IntVar[] all = Arrays.copyOf(es, m + 2);
      all[m] = rt;
      all[m + 1] = c;
      assertThat((long) countSolutions(st, all, new Random(trial)))
          .as("trial " + trial)
          .isEqualTo(expected);
    }
  }

  @Test
  void affineViewRangeWithPreimageBelowMinIntHasNoBaseValue() {
    // y = x + 12 over x in MIN_INT..MIN_INT+5: the preimage of MIN_INT+1..MIN_INT+3 lies below
    // MIN_INT, so it holds no value of x; it was clamped to MIN_INT..MIN_INT instead
    int m = IntDomain.MIN_INT;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", m, m + 5);
    org.jacop.core.AffineView y = new org.jacop.core.AffineView(store, "y", x, 1, 12);
    assertThat(y.dom().isIntersecting(m + 1, m + 2)).isFalse();
    store.setLevel(1);
    y.domain.inComplement(1, y, m + 1, m + 3);
    assertThat(x.min()).isEqualTo(m);
    assertThat(x.getSize()).isEqualTo(6);
    assertThatThrownBy(() -> y.domain.in(1, y, m + 1, m + 3)).isInstanceOf(FailException.class);
    store.removeLevel(1);
    store.setLevel(0);
    IntDomain d =
        new org.jacop.core.AffineView(store, "z", new IntVar(store, "u", m, m + 5), 1, 12).domain;
    d.subtractAdapt(m + 1, m + 3);
    assertThat(d.getSize()).isEqualTo(6);
    assertThat(d.intersectAdapt(m + 1, m + 3)).isEqualTo(IntDomain.GROUND);
    assertThat(d.isEmpty()).isTrue();
  }

  @Test
  void intervalAndSmallDenseDomainsTakeTheValuesOfOtherDomains() {
    // setDomain(SmallDenseDomain) kept only the values already in the interval domain, which was
    // cleared first, so it ended empty
    IntervalDomain iv = new IntervalDomain(5, 7);
    iv.setDomain(new SmallDenseDomain(3, 7));
    assertThat(iv.toString()).isEqualTo("{3..7}");
    // intersectAdapt with an affine view left the small dense domain unchanged
    Store store = new Store();
    IntVar u = new IntVar(store, "u", new IntervalDomain(-30, -10));
    IntDomain view = new org.jacop.core.AffineView(store, "v", u, -1, 0).domain;
    SmallDenseDomain d = new SmallDenseDomain(0, 20);
    assertThat(d.intersectAdapt(view)).isEqualTo(IntDomain.BOUND);
    assertThat(d.toString()).isEqualTo("{10..20}");
    // multiply by a negative constant sized its result by a negative capacity
    IntervalDomain m = new IntervalDomain(1, 3);
    m.unionAdapt(5, 5);
    assertThat(m.multiply(-2).toString()).isEqualTo("{-10, -6, -4, -2}");
    assertThat(m.multiply(-1).getSize()).isEqualTo(4);
    assertThat(m.multiply(-1).contains(-3)).isTrue();
  }

  @Test
  void negatedXplusClteqZWithLargeConstantKeepsItsSolutions() {
    // not (x + c <= z) bounded x from below by z.min() - c + 1, which wrapped to a large positive
    // int for c near the largest int, so Not and Reified failed while every tuple was a solution
    int c = 2147483646;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", IntDomain.MIN_INT, IntDomain.MIN_INT);
    IntVar z = new IntVar(store, "z", -32768, -32768);
    z.addDom(536870909, 536870909);
    store.impose(new Not(new XplusClteqZ(x, c, z)));
    assertThat(countSolutions(store, new IntVar[] {x, z}, new Random(1))).isEqualTo(2);

    Store implied = new Store();
    IntVar b = new IntVar(implied, "b", 0, 1);
    IntVar x2 = new IntVar(implied, "x", IntDomain.MIN_INT, IntDomain.MIN_INT);
    IntVar z2 = new IntVar(implied, "z", -32768, -32768);
    z2.addDom(536870909, 536870909);
    implied.impose(new Not(new XplusClteqZImplied(b, x2, c, z2)));
    // b = 1 and x + c > z, which holds for both values of z
    assertThat(countSolutions(implied, new IntVar[] {b, x2, z2}, new Random(1))).isEqualTo(2);
  }

  @Test
  void elementIntegerSkipsConstantsBeyondTheDomainRange() {
    // constants beyond MIN_INT..MAX_INT were added to the domain of the values, which cannot
    // hold them: an ArrayIndexOutOfBoundsException, or a lost solution
    Store store = new Store();
    IntVar i = new IntVar(store, "i", 1, 3);
    IntVar v = new IntVar(store, "v", -3, -1);
    store.impose(new ElementInteger(i, new int[] {536870909, -3, Integer.MIN_VALUE}, v, 0));
    assertThat(countSolutions(store, new IntVar[] {i, v}, new Random(1))).isEqualTo(1);

    Store other = new Store();
    IntVar j = new IntVar(other, "j", -2, -1);
    j.addDom(46341, 46341);
    IntVar w = new IntVar(other, "w", -4, -4);
    w.addDom(-2, -2);
    other.impose(new ElementInteger(j, new int[] {Integer.MAX_VALUE, -4, 3}, w, -3));
    assertThat(other.consistency()).isTrue();
    assertThat(j.value()).isEqualTo(-1);
    assertThat(w.value()).isEqualTo(-4);
  }

  @Test
  void diffnCountsRectanglesOfAWideWindowInLong() {
    // the energy check bounded the number of rectangles that fit in the window by
    // (width / minWidth) * (height / minHeight) in int, which wrapped to a negative count for a
    // window of 268435455 by 268435456 / 4, so a lone rectangle failed
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -268435456, -268435456);
    IntVar x1 = new IntVar(store, "x1", 32768, 32768);
    x1.addDom(268435454, 268435454);
    IntVar y0 = new IntVar(store, "y0", -268435456, -268435456);
    IntVar y1 = new IntVar(store, "y1", -536870910, -536870910);
    IntVar zero = new IntVar(store, "zero", 0, 0);
    IntVar one = new IntVar(store, "one", 1, 1);
    IntVar h1 = new IntVar(store, "h1", 4, 4);
    h1.addDom(268435456, 268435456);
    store.impose(
        Diffn.builder()
            .origin1(new IntVar[] {x0, x1})
            .origin2(new IntVar[] {y0, y1})
            .length1(new IntVar[] {zero, one})
            .length2(new IntVar[] {zero, h1})
            .strict(true)
            .build());
    // the point (x0, y0) lies left of every placement of the second rectangle
    assertThat(countSolutions(store, new IntVar[] {x1, h1}, new Random(1))).isEqualTo(4);
  }

  /** Removes every level above the root and returns to it, as a search does at its end. */
  private static void backToRoot(Store store) {
    for (int l = store.level; l > 0; l--) {
      store.removeLevel(l);
      store.setLevel(l - 1);
    }
  }

  /**
   * Alldistinct imposed again after the level of its first imposition was removed (as
   * LcgSolver.lend and release do) kept the failure that the first imposition found on the narrower
   * domains, and failed although x1 can take 0, 1 or 2.
   */
  @Test
  void alldistinctImposedAgainForgetsTheFailureOfTheFirstImposition() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 3, 3);
    IntVar x1 = new IntVar(store, "x1", 0, 3);
    Alldistinct c = new Alldistinct(new IntVar[] {x0, x1});
    store.setLevel(1);
    x1.domain.in(1, x1, 3, 3);
    store.impose(c);
    assertThat(store.consistency()).isFalse();
    backToRoot(store);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    assertThat(x1.dom().toString()).isEqualTo("{0..2}");
  }

  /**
   * Geost made before a variable of an object was grounded threw NullPointerException at
   * imposition: impose() reported the ground variable to queueVariable before it had made the stamp
   * of grounded variables.
   */
  @Test
  void geostImposedAfterAVariableIsGroundedCountsTheSolutions() {
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < 2; i++) {
      objects.add(
          new GeostObject(
              i,
              new IntVar[] {x[i]},
              new IntVar(store, 0, 0),
              new IntVar(store, 0, 0),
              new IntVar(store, 1, 1),
              new IntVar(store, 1, 1)));
    }
    Geost geost =
        new Geost(
            objects,
            List.of(new NonOverlapping(objects, new int[] {0, 1})),
            List.of(new Shape(0, new int[] {0}, new int[] {1})));
    x[0].domain.in(0, x[0], 0, 0);
    store.impose(geost);
    assertThat(store.consistency()).isTrue();
    assertThat(noOfAllSolutions(store, x)).isEqualTo(1);
  }

  /**
   * Knapsack imposed again kept the failure found by an earlier imposition on narrower domains,
   * which also made queueVariable ignore every change, so the constraint imposed again on the root
   * domains pruned nothing and accepted q = 1 with capacity 0 and profit 0.
   */
  @Test
  void knapsackImposedAgainForgetsTheFailureOfTheFirstImposition() {
    Store store = new Store();
    IntVar q = new IntVar(store, "q", 0, 2);
    IntVar capacity = new IntVar(store, "capacity", 0, 10);
    IntVar profit = new IntVar(store, "profit", 0, 10);
    Knapsack c = new Knapsack(new int[] {1}, new int[] {2}, new IntVar[] {q}, capacity, profit);
    store.setLevel(1);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    backToRoot(store);
    store.setLevel(1);
    q.domain.in(1, q, 0, 0);
    profit.domain.in(1, profit, 1, 2);
    store.impose(c);
    assertThat(store.consistency()).isFalse();
    backToRoot(store);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    assertThat(capacity.dom().toString()).isEqualTo("{0..4}");
    store.setLevel(1);
    q.domain.in(1, q, 1, 1);
    capacity.domain.in(1, capacity, 0, 0);
    profit.domain.in(1, profit, 0, 0);
    assertThat(store.consistency()).isFalse();
  }

  /** SoftGCC over x0 in 1..2 and x1 in 1..3 with hard and soft counters of the values 0 and 1. */
  private static IntVar[] softGccRaisedLevelModel(Store store) {
    IntVar[] x = {new IntVar(store, "x0", 1, 2), new IntVar(store, "x1", 1, 3)};
    IntVar h0 = new IntVar(store, "h0", 0, 0);
    h0.addDom(2, 2);
    IntVar[] hard = {h0, new IntVar(store, "h1", 0, 2)};
    IntVar[] soft = {new IntVar(store, "s0", 0, 2), new IntVar(store, "s1", 1, 1)};
    IntVar cost = new IntVar(store, "cost", 0, 4);
    store.imposeDecomposition(
        new SoftGCC(x, hard, new int[] {0, 1}, soft, cost, ViolationMeasure.VALUE_BASED));
    return new IntVar[] {x[0], x[1], hard[0], hard[1], soft[0], soft[1], cost};
  }

  /**
   * NetworkFlow (here of SoftGCC) processed at level 2 a change made at level 1, as the store
   * raised its level before the consistency (Store.raiseLevelBeforeConsistency). Removing level 2
   * restored the arc from the domains of level 1 and nothing restored it when level 1 was removed,
   * so the search lost solutions.
   */
  @Test
  void networkFlowRestoresArcsOfChangesSeenOneLevelUp() {
    Store reference = new Store();
    int expected = noOfAllSolutions(reference, softGccRaisedLevelModel(reference));

    Store store = new Store();
    IntVar[] vars = softGccRaisedLevelModel(store);
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    vars[3].domain.in(1, vars[3], 0, 1);
    // the changes of level 1 reach the constraint first at level 2, as when the store raised its
    // level before consistency
    store.setLevel(2);
    assertThat(store.consistency()).isTrue();
    backToRoot(store);
    assertThat(noOfAllSolutions(store, vars)).isEqualTo(expected);
  }

  /**
   * Three objects in one dimension and time: shapes 0 (length 1) and 1 (length 3). Returns the
   * variables origin, shape, start, duration, end of each object.
   */
  private static IntVar[] geostLateLevelModel(Store store) {
    IntVar[][] o = {
      {
        new IntVar(store, "x0", 1, 1),
        new IntVar(store, "s0", 0, 0),
        new IntVar(store, "t0", 0, 0),
        new IntVar(store, "d0", 1, 1),
        new IntVar(store, "e0", 0, 3)
      },
      {
        new IntVar(store, "x1", 2, 4),
        new IntVar(store, "s1", 1, 1),
        new IntVar(store, "t1", 0, 0),
        new IntVar(store, "d1", 1, 2),
        new IntVar(store, "e1", 2, 4)
      },
      {
        new IntVar(store, "x2", 1, 2),
        new IntVar(store, "s2", 0, 1),
        new IntVar(store, "t2", 0, 1),
        new IntVar(store, "d2", 1, 1),
        new IntVar(store, "e2", 2, 6)
      }
    };
    o[2][3].addDom(3, 3);
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < 3; i++) {
      objects.add(new GeostObject(i, new IntVar[] {o[i][0]}, o[i][1], o[i][2], o[i][3], o[i][4]));
    }
    store.impose(
        new Geost(
            objects,
            List.of(new NonOverlapping(objects, new int[] {0, 1})),
            List.of(
                new Shape(0, new int[] {0}, new int[] {1}),
                new Shape(1, new int[] {0}, new int[] {3}))));
    return Arrays.stream(o).flatMap(Arrays::stream).toArray(IntVar[]::new);
  }

  /**
   * Geost first saw a change of level 1 in a consistency at level 2. Removing level 2 restored the
   * objects from the domains of level 1 and removing level 1 then left them there, so the start of
   * object 2 lost the value 0.
   */
  @Test
  void geostRestoresObjectsOfChangesSeenOneLevelUp() {
    Store reference = new Store();
    IntVar[] r = geostLateLevelModel(reference);
    r[11].domain.in(0, r[11], 0, 0);
    int expected = noOfAllSolutions(reference, r);

    Store store = new Store();
    IntVar[] v = geostLateLevelModel(store);
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    v[5].domain.in(1, v[5], 2, 2);
    store.setLevel(2);
    v[11].domain.in(2, v[11], 1, 1);
    store.consistency();
    backToRoot(store);
    v[11].domain.in(0, v[11], 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(noOfAllSolutions(store, v)).isEqualTo(expected);
  }

  private static LinearBool watchedLinearBool(Store store, IntVar[] b) {
    for (int k = 0; k < b.length; k++) {
      b[k] = new IntVar(store, "b" + k, k == 2 ? 1 : 0, 1);
    }
    LinearBool linear = new LinearBool(b, new int[] {-5, -4, 4, -3, 2, 1}, "==", -3);
    linear.setWatchMinLength(0);
    return linear;
  }

  /**
   * A watched LinearBool removed at the root and imposed again (LcgSolver encodes a counter, then
   * release and lend impose it again) registered its watches a second time: every false literal
   * took its weight off the slack twice, and the sum failed with b0 = b3 = 1 although b0 = b2 = b3
   * = b5 = 1 with b1 = b4 = 0 has the sum -3.
   */
  @Test
  void watchedLinearBoolImposedAgainCountsEachLiteralOnce() {
    for (int level = 0; level < 2; level++) {
      Store store = new Store();
      IntVar[] b = new IntVar[6];
      LinearBool linear = watchedLinearBool(store, b);
      store.impose(linear);
      assertThat(linear.isWatched()).isTrue();
      assertThat(store.consistency()).isTrue();
      linear.removeConstraint();
      store.setLevel(level);
      store.clearEntailed(linear);
      store.impose(linear);
      store.setLevel(level + 1);
      b[0].domain.in(level + 1, b[0], 1, 1);
      store.setLevel(level + 2);
      b[3].domain.in(level + 2, b[3], 1, 1);
      assertThat(store.consistency()).as("imposed again at level " + level).isTrue();
      assertThat(noOfAllSolutions(store, b)).as("imposed again at level " + level).isEqualTo(1);
    }
  }

  /**
   * AllDifferentLists imposed again after its removal at the root (LcgSolver.lend) kept the rows
   * fixed by the first imposition, and found row 1 = (0, 0) a duplicate of itself.
   */
  @Test
  void allDifferentListsImposedAgainStartsFromNoRow() {
    Store store = new Store();
    IntVar[][] x = {
      {new IntVar(store, "a0", 0, 0), new IntVar(store, "a1", 0, 2)},
      {new IntVar(store, "b0", 0, 2), new IntVar(store, "b1", 0, 2)},
      {new IntVar(store, "c0", 1, 2), new IntVar(store, "c1", 1, 2)},
      {new IntVar(store, "d0", 2, 2), new IntVar(store, "d1", 0, 2)}
    };
    x[0][1].domain.in(0, x[0][1], 2, 2);
    x[1][0].domain.in(0, x[1][0], 0, 0);
    AllDifferentLists c = new AllDifferentLists(x);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    c.removeConstraint();
    x[1][1].domain.in(0, x[1][1], 0, 0);
    x[3][1].domain.in(0, x[3][1], 0, 0);
    store.setLevel(1);
    store.clearEntailed(c);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    assertThat(noOfAllSolutions(store, x)).isEqualTo(4);
  }

  /**
   * ExtensionalSupportVa and ExtensionalConflictVa dropped their tuples at the first imposition,
   * keeping only those valid in the domains of that level: imposed again below it (as
   * LcgSolver.lend and release do after the store backtracked) they threw a NullPointerException.
   */
  @Test
  void extensionalVaImposedAgainBelowItsLevelKeepsEveryTuple() {
    int[][] tuples = {{0, 0}, {1, 2}, {2, 1}};
    for (boolean support : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 2);
      IntVar y = new IntVar(store, "y", 0, 2);
      IntVar[] list = {x, y};
      Constraint c =
          support
              ? new ExtensionalSupportVa(list, tuples)
              : new ExtensionalConflictVa(list, tuples);
      store.setLevel(1);
      x.domain.in(1, x, 0, 0);
      store.impose(c);
      assertThat(store.consistency()).isTrue();
      backToRoot(store);
      store.impose(c);
      assertThat(store.consistency()).isTrue();
      assertThat(noOfAllSolutions(store, list)).as("support " + support).isEqualTo(support ? 3 : 6);
    }
  }

  /**
   * ExtensionalSupportStr removed at the root and imposed again one level up (LcgSolver.lend) kept
   * the tuple list of its first imposition with fresh time stamps, and removing that level before a
   * consistency call threw an ArrayIndexOutOfBoundsException.
   */
  @Test
  void extensionalSupportStrLentAboveTheRootRebuildsItsTuples() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 2);
    IntVar y = new IntVar(store, "y", 0, 2);
    IntVar[] list = {x, y};
    ExtensionalSupportStr c = new ExtensionalSupportStr(list, new int[][] {{0, 0}, {1, 2}, {2, 1}});
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    c.removeConstraint();
    store.setLevel(1);
    store.clearEntailed(c);
    store.impose(c);
    x.domain.in(1, x, 1, 2);
    backToRoot(store);
    store.clearEntailed(c);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    assertThat(noOfAllSolutions(store, list)).isEqualTo(3);
  }

  /**
   * ConjunctionSum imposed again after its removal at the root (LcgSolver.release) kept the terms
   * activated by the first imposition on its stack and ran past the end of it.
   */
  @Test
  void conjunctionSumImposedAgainStartsFromNoActiveTerm() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 2);
    IntVar x2 = new IntVar(store, "x2", 0, 0);
    IntVar sum = new IntVar(store, "sum", 0, 8);
    ConjunctionSum c =
        new ConjunctionSum(
            new IntVar[][] {{x2, x0}},
            new int[][] {{0, 1}},
            new boolean[][] {{true, false}},
            new int[] {2},
            sum);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    c.removeConstraint();
    x0.domain.in(0, x0, 2, 2);
    store.clearEntailed(c);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    assertThat(sum.min()).isEqualTo(2);
  }

  private static IntVar[] unaryStarts(Store store) {
    return new IntVar[] {
      new IntVar(store, "s0", 0, 3), new IntVar(store, "s1", 0, 3), new IntVar(store, "s2", 0, 3)
    };
  }

  private static IntVar[] ones(Store store, int n) {
    IntVar[] v = new IntVar[n];
    for (int i = 0; i < n; i++) {
      v[i] = new IntVar(store, "one" + i, 1, 1);
    }
    return v;
  }

  /**
   * The cumulative constraints kept a time stamp made in the constructor (CumulativeBasic with
   * constant tasks, MultiCumulative) or at the first consistency call (CumulativeUnary): imposed
   * above the root and imposed again after that level was removed, as LcgSolver.lend does each
   * slice, they read a time stamp with no value and threw an ArrayIndexOutOfBoundsException.
   */
  @Test
  void cumulativeImposedAgainBelowItsLevelStartsFromAllTasks() {
    Store reference = new Store();
    IntVar[] r = unaryStarts(reference);
    reference.impose(
        new Cumulative(
            r,
            new IntVar[] {
              new IntVar(reference, "d0", 1, 1),
              new IntVar(reference, "d1", 1, 1),
              new IntVar(reference, "d2", 2, 2)
            },
            ones(reference, 3),
            new IntVar(reference, "limit", 1, 1)));
    int expected = noOfAllSolutions(reference, r);
    assertThat(expected).isPositive();
    for (int kind = 0; kind < 3; kind++) {
      Store store = new Store();
      IntVar[] s = unaryStarts(store);
      IntVar[] d = {
        new IntVar(store, "d0", 1, 1), new IntVar(store, "d1", 1, 1), new IntVar(store, "d2", 2, 2)
      };
      IntVar limit = new IntVar(store, "limit", 1, 1);
      store.setLevel(1);
      Constraint c =
          switch (kind) {
            case 0 -> new CumulativeUnary(s, d, ones(store, 3), limit, true);
            case 1 -> new CumulativeBasic(s, d, ones(store, 3), limit);
            default ->
                new MultiCumulative(
                    s, new int[] {1, 1, 2}, new int[][] {{1, 1, 1}}, new IntVar[] {limit});
          };
      store.impose(c);
      s[2].domain.in(1, s[2], 0, 1);
      assertThat(store.consistency()).isTrue();
      backToRoot(store);
      store.impose(c);
      assertThat(store.consistency()).as("kind " + kind).isTrue();
      assertThat(noOfAllSolutions(store, s)).as("kind " + kind).isEqualTo(expected);
    }
  }

  /**
   * CostRegular and MultiCostRegular imposed again after their removal at the root (LcgSolver
   * release and lend) built a new graph but kept the flag that its paths were computed, so the
   * first consistency call read paths of zero cost and failed with x2 = 1 although x = (1, 0, 1, 0)
   * costs 1 + 2 + 2 + 0 = 5.
   */
  @Test
  void costRegularImposedAgainComputesItsPaths() {
    int[][][] costs = {{{2, 1, 2}}, {{2, 2, 0}}, {{0, 2, 0}}, {{-1, 0, 0}}};
    int[][] transition = {{0, 0, -1}};
    for (boolean multi : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar[] x = new IntVar[4];
      for (int i = 0; i < 4; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 2);
      }
      IntVar cost = new IntVar(store, "cost", -4, 8);
      Constraint c =
          multi
              ? new MultiCostRegular(
                  x, transition, 0, 0, new int[] {0}, new int[][][][] {costs}, new IntVar[] {cost})
              : new CostRegular(x, transition, 0, 0, new int[] {0}, costs, cost);
      store.impose(c);
      assertThat(store.consistency()).isTrue();
      c.removeConstraint();
      x[2].domain.in(0, x[2], 1, 1);
      store.clearEntailed(c);
      store.impose(c);
      assertThat(store.consistency()).as("multi " + multi).isTrue();
      // x2 = 1 and the others in {0, 1}: 8 sequences, each with a cost between -4 and 8
      assertThat(noOfAllSolutions(store, x)).as("multi " + multi).isEqualTo(8);
    }
  }

  /**
   * LexOrder imposed again after its removal at the root (LcgSolver.release, with the constraint as
   * clauses) did not run the work of its first consistency call again, which sets the positions it
   * compares, and never compared its vectors: 192 solutions for 84.
   */
  @Test
  void lexOrderImposedAgainStartsFromItsFirstConsistency() {
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 3), new IntVar(store, "x1", 1, 3)};
    IntVar[] y = {new IntVar(store, "y0", 0, 3), new IntVar(store, "y1", 0, 3)};
    LexOrder lex = new LexOrder(x, y, true);
    store.impose(lex);
    assertThat(store.consistency()).isTrue();
    lex.removeConstraint();
    store.clearEntailed(lex);
    store.impose(lex);
    assertThat(store.consistency()).isTrue();
    int expected = 0;
    for (int a = 0; a <= 3; a++) {
      for (int b = 1; b <= 3; b++) {
        for (int c = 0; c <= 3; c++) {
          for (int d = 0; d <= 3; d++) {
            expected += a < c || a == c && b < d ? 1 : 0;
          }
        }
      }
    }
    assertThat(noOfAllSolutions(store, x, y)).isEqualTo(expected);
  }

  /**
   * A layered graph constraint imposed again after its removal at the root (LcgSolver.release)
   * builds a new graph but did not run its first consistency work, which removes the values that
   * label no edge, so Regular accepted x = (1, 2) for the words 11 and 22.
   */
  @Test
  void regularImposedAgainPrunesItsNewGraph() {
    Fsm fsm = new Fsm();
    FsmState[] q = new FsmState[4];
    for (int i = 0; i < q.length; i++) {
      q[i] = new FsmState();
      fsm.allStates.add(q[i]);
    }
    fsm.initState = q[0];
    fsm.finalStates.add(q[3]);
    q[0].addTransition(new FsmTransition(new IntervalDomain(1, 1), q[1]));
    q[0].addTransition(new FsmTransition(new IntervalDomain(2, 2), q[2]));
    q[1].addTransition(new FsmTransition(new IntervalDomain(1, 1), q[3]));
    q[2].addTransition(new FsmTransition(new IntervalDomain(2, 2), q[3]));
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 1, 2), new IntVar(store, "x1", 1, 2)};
    Regular regular = new Regular(fsm, x);
    store.impose(regular);
    assertThat(store.consistency()).isTrue();
    regular.removeConstraint();
    x[0].domain.in(0, x[0], 1, 1);
    x[1].domain.in(0, x[1], 2, 2);
    store.clearEntailed(regular);
    store.impose(regular);
    assertThat(store.consistency()).isFalse();
  }

  /**
   * XorSystem imposed above the root and imposed again at the root after that level was removed
   * kept the state of its first consistency call: its rows were no longer checked, and a row that
   * cancels out to 0 = 1 (b0 xor b0 = 1) no longer failed, so the search accepted b1 = 1.
   */
  @Test
  void xorSystemImposedAgainBelowItsLevelChecksItsRows() {
    Store store = new Store();
    IntVar b0 = new IntVar(store, "b0", 0, 1);
    IntVar b1 = new IntVar(store, "b1", 0, 1);
    XorSystem c = new XorSystem(new IntVar[][] {{b0, b0}, {b1}}, new int[] {1, 1});
    store.setLevel(1);
    store.impose(c);
    assertThat(store.consistency()).isFalse();
    backToRoot(store);
    store.impose(c);
    assertThat(store.consistency()).isFalse();
  }

  /**
   * Each copy of a NetworkFlow (made by the LCG explanation checker, replay and minimality) gave
   * its domain structures the domains array of the network's definition, which a structure reorders
   * as it grounds arcs: a later copy paired the domains with other arcs and accepted y1 = y2 = 1 at
   * the cost 0 of a soft all different.
   */
  @Test
  void networkFlowCopiesKeepTheirDomainStructures() {
    Store store = new Store();
    IntVar[] y = new IntVar[3];
    for (int i = 0; i < y.length; i++) {
      y[i] = new IntVar(store, "y" + i, 1, 3);
    }
    IntVar d = new IntVar(store, "d", 0, 3);
    NetworkFlow flow = null;
    for (Constraint k :
        new SoftAlldifferent(y, d, ViolationMeasure.DECOMPOSITION_BASED).decompose(store)) {
      if (k instanceof NetworkFlow f) {
        flow = f;
      }
    }
    assertThat(flow).isNotNull();
    // the maxima of y0, y1 and y2, the range of d, and the solutions of each copy
    int[][] cases = {
      {2, 2, 1, 0, 0, 0}, {2, 2, 1, 0, 1, 3}, {3, 3, 3, 0, 0, 6}, {3, 3, 3, 0, 3, 27}
    };
    for (int round = 0; round < 3; round++) {
      for (int[] k : cases) {
        Store scratch = new Store();
        Map<Var, Var> copies = new IdentityHashMap<>();
        for (int i = 0; i < y.length; i++) {
          copies.put(y[i], new IntVar(scratch, y[i].id(), 1, k[i]));
        }
        copies.put(d, new IntVar(scratch, "d", k[3], k[4]));
        scratch.impose(
            flow.copy(
                new VarMap() {
                  @Override
                  public Store target() {
                    return scratch;
                  }

                  @Override
                  @SuppressWarnings("unchecked")
                  public <V extends Var> V get(V v) {
                    return (V) copies.get(v);
                  }
                }));
        assertThat(noOfAllSolutions(scratch, copies.values().toArray(new IntVar[0])))
            .as("round " + round + " case " + Arrays.toString(k))
            .isEqualTo(k[5]);
      }
    }
  }

  /**
   * NetworkFlow imposed above the root ignored the removal of the level of its imposition, so the
   * arcs its propagation deleted and modified at that level stayed out of the network: imposed
   * again at the root, a soft all different lost the solutions that used them.
   */
  @Test
  void networkFlowImposedAgainBelowItsLevelStartsFromItsWholeNetwork() {
    Store store = new Store();
    IntervalDomain gap = new IntervalDomain(0, 1);
    gap.unionAdapt(3, 3);
    IntervalDomain costs = new IntervalDomain(1, 1);
    costs.unionAdapt(3, 4);
    costs.unionAdapt(6, 6);
    IntVar[] x = {
      new IntVar(store, "x0", gap.cloneLight()),
      new IntVar(store, "x1", 0, 3),
      new IntVar(store, "x2", 2, 3),
      new IntVar(store, "x3", gap.cloneLight())
    };
    IntVar cost = new IntVar(store, "cost", costs);
    List<Constraint> network =
        new SoftAlldifferent(x, cost, ViolationMeasure.DECOMPOSITION_BASED).decompose(store);
    store.setLevel(1);
    for (Constraint c : network) {
      store.impose(c);
    }
    cost.domain.in(1, cost, 6, 6);
    x[3].domain.in(1, x[3], 1, 3);
    x[0].domain.in(1, x[0], 1, 1);
    store.consistency();
    backToRoot(store);
    for (Constraint c : network) {
      store.impose(c);
    }
    cost.domain.in(0, cost, 1, 1);
    x[3].domain.in(0, x[3], 0, 0);
    assertThat(store.consistency()).isTrue();
    // x3 = 0 and exactly one pair of equal values
    assertThat(noOfAllSolutions(store, x)).isEqualTo(15);
  }

  /**
   * Every Lex decomposition of more than two vectors named its Booleans lt_0_0, eq_0_0, ..., so a
   * second one in the same store gave them the ids of the first one's: the store's checks refused
   * them, and without the checks the first one's Booleans were hidden from the store's variables.
   */
  @Test
  void twoLexDecompositionsInOneStoreKeepTheirVariablesApart() {
    Store single = new Store();
    IntVar[][] y = new IntVar[3][2];
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 2; j++) {
        y[i][j] = new IntVar(single, "y" + i + "_" + j, 0, 1);
      }
    }
    single.imposeDecomposition(new Lex(y, true));
    long booleans =
        single.variablesHashMap.values().stream().filter(BooleanVar.class::isInstance).count();
    // the chains a < b < c of the four 0/1 vectors of length 2
    assertThat(noOfAllSolutions(single, y)).isEqualTo(4);

    Store store = new Store();
    IntVar[][] x = new IntVar[6][2];
    for (int i = 0; i < 6; i++) {
      for (int j = 0; j < 2; j++) {
        x[i][j] = new IntVar(store, "x" + i + "_" + j, 0, 1);
      }
    }
    store.imposeDecomposition(new Lex(new IntVar[][] {x[0], x[1], x[2]}, true));
    store.imposeDecomposition(new Lex(new IntVar[][] {x[3], x[4], x[5]}, true));
    assertThat(
            store.variablesHashMap.values().stream().filter(BooleanVar.class::isInstance).count())
        .isEqualTo(2 * booleans);
    assertThat(noOfAllSolutions(store, x)).isEqualTo(16);
  }

  // Two Boolean variables of the API with one name: the second one took the name in the store's map
  // of variables, which is also the only list of its Boolean variables, so Store.getConstraints(),
  // local search, presolve and LCG did not see the first one. Local search then reported p = 0,
  // q = 1, r = 0 as a solution, although p != r. With jacop.asserts.enabled the second variable
  // was refused instead.
  @Test
  void booleanVariablesWithOneNameAreBothInTheStore() {
    Store store = new Store();
    BooleanVar p = new BooleanVar(store, "b");
    BooleanVar q = new BooleanVar(store, "b");
    BooleanVar r = new BooleanVar(store, "r");
    IntVar[] x = {p, q, r};
    XneqY pr = new XneqY(p, r);
    store.impose(pr);
    store.impose(new LinearInt(x, new int[] {1, 1, 1}, ">=", 2));
    store.impose(new XneqY(q, r));
    assertThat(store.consistency()).isTrue();
    assertThat(store.variablesHashMap.values()).contains(p, q, r);
    assertThat(store.getConstraints()).contains(pr);
    assertThat(store.findVariable("b")).isSameAs(q);

    LocalSearch ls =
        LocalSearch.builder(store).order(x).timeLimit(Duration.ofSeconds(2)).seed(7).build();
    assertThat(ls.solve()).isEqualTo(LocalSearch.Status.SATISFIED);
    assertThat(ls.getSolution(x)).containsExactly(1, 1, 0);
  }

  // A BooleanVar over 0..2 was refused only under jacop.asserts.enabled; without it the store took
  // b = 2, which the Boolean constraints do not expect.
  @Test
  void booleanVariableRefusesValuesOutsideZeroOne() {
    Store store = new Store();
    assertThatThrownBy(() -> new BooleanVar(store, "b", 0, 2))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new BooleanVar(store, -1, 0))
        .isInstanceOf(IllegalArgumentException.class);
    assertThat(new BooleanVar(store, "c", 1, 1).value()).isEqualTo(1);
  }

  // A present task of CumulativeOptional using more than the limit was not refuted while its
  // start was open: the profile only sees compulsory parts. It now fails, an open task with a
  // positive duration is made absent, a present one without duration gets duration 0, and a
  // present one that runs gets its use bounded by the limit (as CumulativeBasic does).
  @Test
  void cumulativeOptionalTaskAboveTheLimit() {
    Store store = new Store();
    IntVar[] s = {new IntVar(store, "s0", 0, 3), new IntVar(store, "s1", 0, 3)};
    IntVar[] d = {new IntVar(store, "d0", 1, 1), new IntVar(store, "d1", 1, 1)};
    IntVar[] r = {new IntVar(store, "r0", 2, 2), new IntVar(store, "r1", 2, 2)};
    IntVar[] o = {new IntVar(store, "o0", 0, 1), new IntVar(store, "o1", 1, 1)};
    store.impose(new CumulativeOptional(s, d, r, new IntVar(store, "b", 1, 1), o));
    assertThat(store.consistency()).isFalse();

    store = new Store();
    s = new IntVar[] {new IntVar(store, "s0", 0, 3), new IntVar(store, "s1", 0, 3)};
    d = new IntVar[] {new IntVar(store, "d0", 1, 2), new IntVar(store, "d1", 0, 2)};
    IntVar[] r2 = {new IntVar(store, "r0", 2, 3), new IntVar(store, "r1", 2, 3)};
    IntVar d2 = new IntVar(store, "d2", 1, 2);
    IntVar r3 = new IntVar(store, "r2", 0, 3);
    IntVar[] o3 = {new IntVar(store, "o0", 0, 1), new IntVar(store, "o1", 1, 1)};
    IntVar o2 = new IntVar(store, "o2", 1, 1);
    store.impose(
        new CumulativeOptional(
            new IntVar[] {s[0], s[1], new IntVar(store, "s2", 0, 3)},
            new IntVar[] {d[0], d[1], d2},
            new IntVar[] {r2[0], r2[1], r3},
            new IntVar(store, "b", 1, 1),
            new IntVar[] {o3[0], o3[1], o2}));
    assertThat(store.consistency()).isTrue();
    assertThat(o3[0].max()).isZero();
    assertThat(d[1].max()).isZero();
    assertThat(r3.max()).isEqualTo(1);
  }

  // Decompositions named their variables Q0, W0, N0, bxMin, x_position, ... with fixed names. Two
  // decompositions in one store, or a variable of the model with such a name, gave two variables
  // one id: findVariable("Q0") returned the decomposition's variable instead of the model's, and
  // the model's one was kept under a key that is not its id.
  @Test
  void decompositionsInOneStoreGiveTheirVariablesIdsOfTheirOwn() {
    Store store = new Store();
    IntVar q0 = new IntVar(store, "Q0", 0, 1);
    IntVar w0 = new IntVar(store, "W0", 0, 1);
    IntVar bxMin = new IntVar(store, "bxMin", 0, 0);
    IntVar[] a = {new IntVar(store, "a0", 0, 1), new IntVar(store, "a1", 0, 1)};
    IntVar[] b = {new IntVar(store, "b0", 0, 1), new IntVar(store, "b1", 0, 1)};
    IntVar[] c = {new IntVar(store, "c0", 0, 1), new IntVar(store, "c1", 0, 1)};
    IntVar[] d = {new IntVar(store, "d0", 0, 1), new IntVar(store, "d1", 0, 1)};
    IntVar[] s = {
      new IntVar(store, "s0", 1, 3), new IntVar(store, "s1", 1, 3), new IntVar(store, "s2", 1, 3)
    };
    IntVar[] t = {
      new IntVar(store, "t0", 1, 3), new IntVar(store, "t1", 1, 3), new IntVar(store, "t2", 1, 3)
    };
    IntVar s0position = new IntVar(store, "s0_position", 0, 0);

    // words over {0, 1} with a 1 at the end
    FsmState[] state = {new FsmState(), new FsmState()};
    Fsm fsm = new Fsm();
    fsm.allStates.add(state[0]);
    fsm.allStates.add(state[1]);
    fsm.initState = state[0];
    fsm.finalStates.add(state[1]);
    for (FsmState from : state) {
      from.addTransition(new FsmTransition(new IntervalDomain(0, 0), state[0]));
      from.addTransition(new FsmTransition(new IntervalDomain(1, 1), state[1]));
    }
    store.imposeDecomposition(new Regular(fsm, a));
    store.imposeDecomposition(new Regular(fsm, b));

    // the cost is the number of ones, at most 1
    int[][] transition = {{0, 0}};
    int[][] costs = {{0, 1}};
    IntVar costC = new IntVar(store, "costC", 0, 1);
    IntVar costD = new IntVar(store, "costD", 0, 1);
    store.imposeDecomposition(new CostRegular(c, transition, 0, 0, new int[] {0}, costs, costC));
    store.imposeDecomposition(new CostRegular(d, transition, 0, 0, new int[] {0}, costs, costD));

    // two unit squares in a 2 x 1 strip, twice
    IntVar[][] squares = new IntVar[4][];
    for (int i = 0; i < 4; i++) {
      squares[i] =
          new IntVar[] {
            new IntVar(store, "x" + i, 0, 1),
            new IntVar(store, "y" + i, 0, 0),
            new IntVar(store, "lx" + i, 1, 1),
            new IntVar(store, "ly" + i, 1, 1)
          };
    }
    store.imposeDecomposition(new Diffn(new IntVar[][] {squares[0], squares[1]}));
    store.imposeDecomposition(new Diffn(new IntVar[][] {squares[2], squares[3]}));

    for (Constraint k : Subcircuit.decomposition(store, s, new IntVar[3])) {
      store.impose(k);
    }
    for (Constraint k : Subcircuit.decomposition(store, t, new IntVar[3])) {
      store.impose(k);
    }

    store.variablesHashMap.forEach((key, v) -> assertThat(v.id()).as(key).isEqualTo(key));
    assertThat(store.findVariable("Q0")).isSameAs(q0);
    assertThat(store.findVariable("W0")).isSameAs(w0);
    assertThat(store.findVariable("bxMin")).isSameAs(bxMin);
    assertThat(store.findVariable("s0_position")).isSameAs(s0position);

    IntVar[] x = {squares[0][0], squares[1][0], squares[2][0], squares[3][0]};
    // Regular 2 * 2, CostRegular 3 * 3 with the costs, Diffn 2 * 2
    assertThat(noOfAllSolutions(store, a, b, c, d, new IntVar[] {costC, costD}, x))
        .isEqualTo(2 * 2 * 3 * 3 * 2 * 2);
  }

  @Test
  public void distanceAtTheEndOfTheIntegers() {
    // |x - y| = 2 at IntDomain.MIN_INT: y - 2 lies below MIN_INT, and the complement of that range
    // in the check of SmallDenseDomain.in made an interval with min above max
    Store store = new Store();
    IntVar x = new IntVar(store, "x", IntDomain.MIN_INT, IntDomain.MIN_INT + 2);
    IntVar y = new IntVar(store, "y", IntDomain.MIN_INT, IntDomain.MIN_INT + 4);
    IntVar z = new IntVar(store, "z", 2, 2);
    store.impose(new Distance(x, y, z));
    assertThat(store.consistency()).isTrue();
    // (MIN, MIN + 2), (MIN + 1, MIN + 3), (MIN + 2, MIN), (MIN + 2, MIN + 4)
    assertThat(noOfAllSolutions(store, new IntVar[] {x, y})).isEqualTo(4);
  }

  @Test
  public void valuesAtTheEndsOfJavaIntegersInBuiltDomains() {
    // a value list holding Integer.MAX_VALUE (a parameter of a FlatZinc count_values, gcc or
    // value_precede_chain): unionAdapt and union compared max + 1 with the next value, which
    // overflowed and gave the domain {2147483647, 1}; CountValues then failed when x = 1, 0
    IntervalDomain built = new IntervalDomain();
    built.unionAdapt(Integer.MAX_VALUE);
    built.unionAdapt(1);
    built.unionAdapt(Integer.MIN_VALUE);
    assertThat(built.checkInvariants()).isNull();
    assertThat(built.toString()).isEqualTo("{-2147483648, 1, 2147483647}");
    IntDomain union = new IntervalDomain(Integer.MAX_VALUE, Integer.MAX_VALUE).union(1);
    assertThat(union.checkInvariants()).isNull();
    assertThat(union.min()).isEqualTo(1);
    union = new IntervalDomain(2147483645, Integer.MAX_VALUE).union(-536870909, -536870909);
    assertThat(union.checkInvariants()).isNull();
    union =
        new IntervalDomain(Integer.MAX_VALUE, Integer.MAX_VALUE).union(new IntervalDomain(1, 2));
    assertThat(union.checkInvariants()).isNull();

    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 3);
    }
    IntVar none = new IntVar(store, "none", 0, 0);
    IntVar ones = new IntVar(store, "ones", 3, 3);
    store.impose(new CountValues(x, new IntVar[] {none, ones}, new int[] {Integer.MAX_VALUE, 1}));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    x[1].domain.in(1, x[1], 1, 1);
    assertThat(store.consistency()).isTrue();
    store.setLevel(2);
    x[0].domain.in(2, x[0], 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(x[2].value()).isEqualTo(1);

    // 1 follows a 0 and the value 2^31 - 1, which no variable takes, constrains nothing
    Store chain = new Store();
    IntVar[] y = new IntVar[4];
    for (int i = 0; i < y.length; i++) {
      y[i] = new IntVar(chain, "y" + i, 0, 3);
    }
    chain.impose(new SeqPrecedeChain(y, new int[] {0, 1, Integer.MAX_VALUE}));
    assertThat(noOfAllSolutions(chain, y)).isEqualTo(136);
  }

  @Test
  public void smallDenseDomainInAValueSetBeyondTheIntegers() {
    // a set of values reaching 2^31 - 1, such as the counted values of CountValues, narrowed a
    // small dense domain at MIN_INT with distances beyond an int: ArrayIndexOutOfBoundsException
    Store store = new Store();
    IntVar v = new IntVar(store, "v", IntDomain.MIN_INT, IntDomain.MIN_INT + 3);
    IntervalDomain set = new IntervalDomain(IntDomain.MIN_INT + 1, IntDomain.MIN_INT + 2);
    set.unionAdapt(2147483645, Integer.MAX_VALUE);
    v.domain.in(0, v, set);
    assertThat(v.dom().toString()).isEqualTo("{-536870909..-536870908}");
    IntVar w = new IntVar(store, "w", IntDomain.MIN_INT, IntDomain.MIN_INT + 3);
    assertThatThrownBy(() -> w.domain.in(0, w, new IntervalDomain(2147483645, Integer.MAX_VALUE)))
        .isInstanceOf(FailException.class);

    Store count = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(count, "x" + i, IntDomain.MIN_INT, IntDomain.MIN_INT + 3);
    }
    IntVar top = new IntVar(count, "top", 0, 3);
    IntVar low = new IntVar(count, "low", 2, 2);
    IntVar zero = new IntVar(count, "zero", 0, 3);
    count.impose(
        new CountValues(
            x, new IntVar[] {top, low, zero}, new int[] {Integer.MAX_VALUE, IntDomain.MIN_INT, 0}));
    // two x are MIN_INT and the third one is none of the counted values: 3 * 3 solutions
    assertThat(noOfAllSolutions(count, x, new IntVar[] {top, low, zero})).isEqualTo(9);
  }

  @Test
  public void sequenceBoundsBeyondTheWindow() {
    // a bound of AmongSeq beyond 0..q, as far as Integer.MIN_VALUE, overflowed the weights of its
    // difference constraints, and the model with at most one 1 in each pair failed
    int[][] bounds = {{Integer.MIN_VALUE, 1, 216}, {1, Integer.MAX_VALUE, 40}, {-5, 7, 256}};
    for (int[] b : bounds) {
      Store store = new Store();
      IntVar[] x = new IntVar[4];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 3);
      }
      store.impose(new AmongSeq(x, new IntervalDomain(1, 1), 2, b[0], b[1]));
      assertThat(noOfAllSolutions(store, x)).as("%d..%d", b[0], b[1]).isEqualTo(b[2]);
    }
  }

  @Test
  public void argMaxAndArgMinAtTheEndsOfTheIntegers() {
    // the bounds of ArgMax started at MIN_INT (of ArgMin at MAX_INT) with a strict comparison: when
    // every variable could be MIN_INT no position was found, and the index was pruned to 0, which
    // lost the solution with all variables at MIN_INT
    for (boolean max : new boolean[] {true, false}) {
      Store store = new Store();
      int low = max ? IntDomain.MIN_INT : IntDomain.MAX_INT - 3;
      IntVar[] x = new IntVar[3];
      for (int i = 0; i < x.length; i++) {
        x[i] = new IntVar(store, "x" + i, low, low + 3);
      }
      IntVar index = new IntVar(store, "index", 1, 4);
      store.impose(max ? new ArgMax(x, index) : new ArgMin(x, index));
      // the index of the first extremum is a function of x: one solution per tuple
      assertThat(noOfAllSolutions(store, x, new IntVar[] {index})).as("max %b", max).isEqualTo(64);
    }
  }

  @Test
  void cumulativeUnaryWhoseFirstCallWasUndoneMakesItsTrailAgain() {
    // the trail of the tasks left out was made at the first consistency call, at level 1: once
    // that level was removed it held no value, and the next call read position -1
    Store store = new Store();
    int n = 3;
    IntVar[] s = new IntVar[n];
    IntVar[] d = new IntVar[n];
    IntVar[] r = new IntVar[n];
    for (int i = 0; i < n; i++) {
      s[i] = new IntVar(store, "s" + i, 0, 6);
      d[i] = new IntVar(store, "d" + i, 2, 2);
      r[i] = new IntVar(store, "r" + i, 1, 1);
    }
    store.impose(new CumulativeUnary(s, d, r, new IntVar(store, "one", 1, 1), true));
    store.setLevel(1);
    s[0].domain.in(1, s[0], 0, 0);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(1);
    store.setLevel(0);
    // the reference: three tasks of length 2 in 0..8 that do not overlap
    int expected = 0;
    for (int a = 0; a <= 6; a++) {
      for (int b = 0; b <= 6; b++) {
        for (int c = 0; c <= 6; c++) {
          if (Math.abs(a - b) >= 2 && Math.abs(a - c) >= 2 && Math.abs(b - c) >= 2) {
            expected++;
          }
        }
      }
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    assertThat(search.labeling(store, new SimpleSelect<>(s, null, new IndomainMin<>()))).isTrue();
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(expected);
  }

  @Test
  void exactCoverWhoseFirstConsistencyCallWasUndoneKeepsItsSolutions() {
    // the first call pushed the fixed options and forced the elements of one option at a level
    // above the root; removing that level undid them, and the flag of the first call kept them from
    // being made again: elements left uncovered, or the counts out of step with the domains
    Random random = new Random(20261126);
    for (int t = 0; t < 300; t++) {
      int n = 2 + random.nextInt(4);
      int k = 2 + random.nextInt(6);
      int[][] sets = new int[k][];
      for (int o = 0; o < k; o++) {
        sets[o] = random.ints(0, n).distinct().limit(1 + random.nextInt(n)).sorted().toArray();
      }
      int expected = 0;
      for (int m = 0; m < 1 << k; m++) {
        int[] covered = new int[n];
        for (int o = 0; o < k; o++) {
          if ((m >> o & 1) == 1) {
            for (int e : sets[o]) {
              covered[e]++;
            }
          }
        }
        expected += Arrays.stream(covered).allMatch(c -> c == 1) ? 1 : 0;
      }
      Store store = new Store();
      IntVar[] x = new IntVar[k];
      for (int o = 0; o < k; o++) {
        x[o] = new IntVar(store, "o" + o, 0, 1);
      }
      store.impose(new ExactCover(x, sets, n));
      // the first call after a decision at level 2, both levels removed
      store.setLevel(1);
      store.setLevel(2);
      IntVar d = x[random.nextInt(k)];
      d.domain.in(2, d, random.nextInt(2), d.max());
      store.consistency();
      store.removeLevel(2);
      store.removeLevel(1);
      store.setLevel(0);
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));
      assertThat(search.getSolutionListener().solutionsNo())
          .as("instance %d", t)
          .isEqualTo(expected);
    }
  }

  // 1-D geost over objects with x[i] in lo[i]..hi[i] and kinds 0..shapes.length - 1, each shape a
  // list of {offset, length} boxes, optionally within the area [area[0], area[1]): the number of
  // solutions found by search and, as the second element, by brute force in long arithmetic
  private static long[] geostLineCounts(int[] lo, int[] hi, int[][][] shapeBoxes, int[] area) {
    Store store = new Store();
    List<Shape> shapes = new ArrayList<>();
    for (int s = 0; s < shapeBoxes.length; s++) {
      List<Dbox> boxes = new ArrayList<>();
      for (int[] b : shapeBoxes[s]) {
        boxes.add(new Dbox(new int[] {b[0]}, new int[] {b[1]}));
      }
      shapes.add(new Shape(s, boxes));
    }
    List<GeostObject> objects = new ArrayList<>();
    IntVar[] vars = new IntVar[2 * lo.length];
    for (int i = 0; i < lo.length; i++) {
      vars[2 * i] = new IntVar(store, "x" + i, lo[i], hi[i]);
      vars[2 * i + 1] = new IntVar(store, "k" + i, 0, shapeBoxes.length - 1);
      objects.add(
          new GeostObject(
              i,
              new IntVar[] {vars[2 * i]},
              vars[2 * i + 1],
              new IntVar(store, 0, 0),
              new IntVar(store, 1, 1),
              new IntVar(store, 1, 1)));
    }
    List<ExternalConstraint> constraints = new ArrayList<>();
    constraints.add(new NonOverlapping(objects, new int[] {0, 1}));
    if (area != null) {
      constraints.add(
          new InArea(new Dbox(new int[] {area[0]}, new int[] {area[1] - area[0]}), null));
    }
    // the reference is enumerated before the constraint prunes the domains
    long expected =
        bruteForce(
                vars,
                t -> {
                  for (int i = 0; i < lo.length; i++) {
                    for (int[] b : shapeBoxes[t[2 * i + 1]]) {
                      long from = (long) t[2 * i] + b[0];
                      if (area != null && (from < area[0] || from + b[1] > area[1])) {
                        return false;
                      }
                      for (int j = i + 1; j < lo.length; j++) {
                        for (int[] c : shapeBoxes[t[2 * j + 1]]) {
                          long other = (long) t[2 * j] + c[0];
                          if (from < other + c[1] && other < from + b[1]) {
                            return false;
                          }
                        }
                      }
                    }
                  }
                  return true;
                })
            .size();
    store.impose(new Geost(objects, constraints, shapes));
    long found = 0;
    if (store.consistency()) {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      if (search.labeling(store, new SimpleSelect<>(vars, null, new IndomainMin<>()))) {
        found = search.getSolutionListener().solutionsNo();
      }
    }
    return new long[] {found, expected};
  }

  @Test
  void geostPlacesAnObjectAtTheEndsOfTheIntegerRange() {
    // pruneMin and pruneMax answered IntDomain.MAX_INT and MIN_INT for "no feasible position",
    // so an object whose only position was MAX_INT or MIN_INT had its shapes removed: FlatZinc
    // geost with an origin at MIN_INT was unsatisfiable
    int[][][] shapes = {{{0, 1}}, {{0, 2}}};
    for (int end : new int[] {IntDomain.MIN_INT, IntDomain.MAX_INT}) {
      int near = end < 0 ? end + 3 : end - 4;
      long[] counts =
          geostLineCounts(new int[] {end, near}, new int[] {end, near + 1}, shapes, null);
      assertThat(counts[0]).as("end %d", end).isEqualTo(counts[1]).isEqualTo(8);
    }
  }

  @Test
  void geostKeepsShapesWithHolesApartNearTheEndOfTheIntegerRange() {
    // the frame of an object whose shape has holes was computed at 4 times its coordinates,
    // which left the integers for boxes reaching beyond MAX_INT + 2 or below MIN_INT - 1: cells
    // -1 and 2..4 of objects at MAX_INT - 2 and MAX_INT overlap at MAX_INT + 2, and were accepted
    int[][][] shapes = {{{-1, 1}, {2, 3}}};
    int top = IntDomain.MAX_INT;
    long[] counts =
        geostLineCounts(new int[] {top - 9, top - 9}, new int[] {top, top}, shapes, null);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(20);
    int bottom = IntDomain.MIN_INT;
    shapes = new int[][][] {{{-3, 3}, {0, 1}}};
    counts =
        geostLineCounts(
            new int[] {bottom, bottom}, new int[] {bottom + 9, bottom + 9}, shapes, null);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(42);
    // the holes of a shape far from the origin were computed at 4 times its offsets
    shapes = new int[][][] {{{600_000_000, 1}, {600_000_003, 1}}};
    counts =
        geostLineCounts(
            new int[] {bottom, bottom}, new int[] {bottom + 5, bottom + 5}, shapes, null);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(24);
  }

  @Test
  void geostKeepsAnAreaForBoxesBeyondTheEndOfTheIntegerRange() {
    // an allowed area gave IntDomain.MIN_INT and MAX_INT as its extreme infeasible points, so it
    // was filtered out for an object whose boxes all lie beyond MAX_INT: the box of height 2 at
    // y + 2 left the area y < MAX_INT + 3 at y = MAX_INT
    int top = IntDomain.MAX_INT;
    for (int low = top - 1; low <= top; low++) {
      Store store = new Store();
      IntVar y = new IntVar(store, "y", low, top);
      List<GeostObject> objects =
          List.of(
              new GeostObject(
                  0,
                  new IntVar[] {new IntVar(store, "x", 0, 0), y},
                  new IntVar(store, 0, 0),
                  new IntVar(store, 0, 0),
                  new IntVar(store, 1, 1),
                  new IntVar(store, 1, 1)));
      Dbox area = new Dbox(new int[] {-5, top - 3}, new int[] {10, 6});
      store.impose(
          new Geost(
              objects,
              List.of(new NonOverlapping(objects, new int[] {0, 1, 2}), new InArea(area, null)),
              List.of(new Shape(0, new int[] {0, 2}, new int[] {1, 2}))));
      if (low == top) {
        assertThat(store.consistency()).isFalse();
      } else {
        assertThat(store.consistency()).isTrue();
        assertThat(y.dom().toString()).isEqualTo(String.valueOf(top - 1));
      }
    }
  }

  @Test
  void networkFlowFindsTheFlowsBesideAnArcOfLargeNegativeWeight() {
    // 1 -> 2 -> 3 with weights a, b in 0..3 and 1 -> 3 with weight w; one unit from 1 to 3 at a
    // cost in 0..30, so only the path through 2 is a solution: 16 of them. The artificial arcs of
    // the network simplex cost 100000, less than the arc of weight -200000, and the optimum kept
    // flow on them: the network was infeasible
    for (int w : new int[] {-200_000, IntDomain.MIN_INT, IntDomain.MAX_INT}) {
      Store store = new Store();
      NetworkBuilder net = new NetworkBuilder();
      Node[] node = {net.addNode("n1", 1), net.addNode("n2", 0), net.addNode("n3", -1)};
      IntVar[] flow = new IntVar[3];
      IntVar[] weight = new IntVar[2];
      for (int i = 0; i < 3; i++) {
        flow[i] = new IntVar(store, "f" + i, 0, 3);
      }
      for (int i = 0; i < 2; i++) {
        weight[i] = new IntVar(store, "w" + i, 0, 3);
      }
      net.addArc(node[0], node[1], weight[0], flow[0]);
      net.addArc(node[1], node[2], weight[1], flow[1]);
      net.addArc(node[0], node[2], w, flow[2]);
      IntVar cost = new IntVar(store, "cost", 0, 30);
      net.setCostVariable(cost);
      store.impose(new NetworkFlow(net));
      assertThat(store.consistency()).as("w = %d", w).isTrue();
      assertThat(noOfAllSolutions(store, flow, weight, new IntVar[] {cost}))
          .as("w = %d", w)
          .isEqualTo(16);
    }
  }

  // solutions of a network flow with flows 0..fmax, arcs {from, to, weight min, weight max} and
  // the cost in low..high, found by search and, as the second element, in long arithmetic
  private long[] networkFlowCounts(int[] balance, int[][] arcs, int fmax, int low, int high) {
    Store store = new Store();
    NetworkBuilder net = new NetworkBuilder();
    Node[] node = new Node[balance.length];
    for (int i = 0; i < balance.length; i++) {
      node[i] = net.addNode("n" + i, balance[i]);
    }
    IntVar[] vars = new IntVar[2 * arcs.length + 1];
    for (int i = 0; i < arcs.length; i++) {
      vars[2 * i] = new IntVar(store, "f" + i, 0, fmax);
      vars[2 * i + 1] = new IntVar(store, "w" + i, arcs[i][2], arcs[i][3]);
      net.addArc(node[arcs[i][0]], node[arcs[i][1]], vars[2 * i + 1], vars[2 * i]);
    }
    IntVar cost = new IntVar(store, "cost", low, high);
    vars[2 * arcs.length] = cost;
    net.setCostVariable(cost);
    // the cost is a function of the flows and weights, and its domain may be wide
    long expected =
        bruteForce(
                Arrays.copyOf(vars, 2 * arcs.length),
                t -> {
                  long[] out = new long[balance.length];
                  long sum = 0;
                  for (int i = 0; i < arcs.length; i++) {
                    out[arcs[i][0]] += t[2 * i];
                    out[arcs[i][1]] -= t[2 * i];
                    sum += (long) t[2 * i] * t[2 * i + 1];
                  }
                  for (int i = 0; i < balance.length; i++) {
                    if (out[i] != balance[i]) {
                      return false;
                    }
                  }
                  return sum >= low && sum <= high;
                })
            .size();
    store.impose(new NetworkFlow(net));
    return new long[] {noOfAllSolutionsNoRecord(store, vars), expected};
  }

  @Test
  void networkFlowComputesCostsBeyondTheIntegersInLong() {
    // the cost of a ground flow below MIN_INT was cast to int, which wrapped it into the domain
    // of the cost: 126 solutions instead of 4; the slack between the cost bound and an optimum
    // below MIN_INT was clamped to Integer.MAX_VALUE, and the bound of a weight wrapped
    int m = IntDomain.MAX_INT;
    int[][] arcs = {
      {1, 0, 3, 4}, {1, 0, -m, -m}, {0, 1, 100_000, 100_001}, {1, 0, -m, -m}, {0, 1, -m / 2, -m / 2}
    };
    long[] counts = networkFlowCounts(new int[] {0, 0}, arcs, 2, -30, 30);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(4);
    arcs =
        new int[][] {
          {2, 0, 1_000_000, 1_000_000},
          {1, 2, -m - 1, -m - 1},
          {1, 3, -m, -m + 1},
          {3, 0, 100_000_000, 100_000_000},
          {3, 1, -m - 1, -m - 1}
        };
    counts = networkFlowCounts(new int[] {-1, 1, 0, 0}, arcs, 2, -30, 30);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(0);
    arcs =
        new int[][] {
          {1, 0, m, m},
          {0, 1, -m, -m},
          {1, 0, -100_000_000, -100_000_000},
          {1, 0, 2, 2},
          {0, 1, -m - 1, -m}
        };
    counts = networkFlowCounts(new int[] {2, -2}, arcs, 2, -m - 1, m);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(0);
  }

  @Test
  void stockingCostComputesTheCostOfAProducedOrderInLong() {
    // due - x of a produced order wrapped in int for a due date near Integer.MAX_VALUE (or an x
    // below MIN_INT, a FlatZinc constant): the cost of order 0 at -5, due at 2^31 - 1, became
    // negative and assignments of cost 2^31 + 4 were accepted with cost 0..30
    for (int x0 : new int[] {-5, 0, 3}) {
      Store store = new Store();
      IntVar[] x = {
        new IntVar(store, "x0", x0, x0),
        new IntVar(store, "x1", 0, 3),
        new IntVar(store, "x2", 0, 3)
      };
      IntVar cost = new IntVar(store, "cost", 0, 30);
      store.impose(
          new StockingCost(x, new int[] {Integer.MAX_VALUE, 2, 3}, new int[] {1, 1, 1}, cost, 1));
      assertThat(store.consistency() && noOfAllSolutions(store, x, new IntVar[] {cost}) > 0)
          .as("x0 = %d", x0)
          .isFalse();
    }
  }

  @Test
  void amongVarCountsValuesOfSetsSpanningTheIntegerRange() {
    // the counts per value of the set were kept in arrays as long as the span of the values, about
    // 13 GB for a set holding IntDomain.MIN_INT and IntDomain.MAX_INT; they are now as long as the
    // number of values. Solution count by brute force.
    int[][] doms = {
      {-1, 0, 1}, {0, 1, IntDomain.MAX_INT}, {IntDomain.MIN_INT, 1, IntDomain.MAX_INT}, {0, 2}
    };
    int expected = 0;
    for (int x0 : doms[0]) {
      for (int x1 : doms[1]) {
        for (int s : doms[2]) {
          int count = (x0 == s ? 1 : 0) + (x1 == s ? 1 : 0);
          for (int n : doms[3]) {
            expected += count == n ? 1 : 0;
          }
        }
      }
    }
    Store store = new Store();
    IntVar[] v = new IntVar[doms.length];
    for (int i = 0; i < doms.length; i++) {
      v[i] = new IntVar(store, "v" + i, new IntervalDomain());
      for (int value : doms[i]) {
        v[i].addDom(value, value);
      }
    }
    store.impose(new AmongVar(new IntVar[] {v[0], v[1]}, new IntVar[] {v[2]}, v[3]));
    assertThat(countInOrder(store, v)).isEqualTo(expected);
  }

  /**
   * Solutions of org.jacop.constraints.Cumulative (with profile, limit as a capacity) over the
   * intervals min[k]..max[k] of n starts, n durations, n resources and the limit, and the
   * brute-force count: every task within the limit, and the load at no time above it.
   */
  private static int[] profileCumulativeCounts(int n, int[] min, int[] max, boolean edgeFinding) {
    int expected = 0;
    int[] value = min.clone();
    while (true) {
      boolean ok = true;
      for (int i = 0; i < n; i++) {
        ok &= value[2 * n + i] <= value[3 * n];
      }
      for (int i = 0; i < n && ok; i++) {
        // the load is highest at the start of some task
        long load = 0;
        for (int j = 0; j < n; j++) {
          if (value[j] <= value[i] && value[i] < (long) value[j] + value[n + j]) {
            load += value[2 * n + j];
          }
        }
        ok = load <= value[3 * n];
      }
      expected += ok ? 1 : 0;
      int k = 0;
      while (k < value.length && ++value[k] > max[k]) {
        value[k] = min[k];
        k++;
      }
      if (k == value.length) {
        break;
      }
    }
    Store store = new Store();
    IntVar[] v = new IntVar[3 * n + 1];
    for (int k = 0; k < v.length; k++) {
      v[k] = new IntVar(store, "v" + k, min[k], max[k]);
    }
    store.impose(
        new org.jacop.constraints.Cumulative(
            Arrays.copyOfRange(v, 0, n),
            Arrays.copyOfRange(v, n, 2 * n),
            Arrays.copyOfRange(v, 2 * n, 3 * n),
            v[3 * n],
            edgeFinding,
            true,
            false));
    return new int[] {expected, countInOrder(store, v)};
  }

  @Test
  void profileCumulativeKeepsTasksThatStartBeforeZero() {
    // the profile took a piece starting at -1 for an empty one and the task with no compulsory
    // part for one using [-1, ...): it lost load at -1 and pruned tasks of negative start that fit
    int[][][] instances = {
      {{-2, -3, -2, 1, 1, 1, 0, 1, 0, 2}, {-1, -1, 0, 2, 1, 2, 1, 2, 1, 2}},
      {{-6, -6, -2, 1, 1, 2, 0, 0, 1, 1}, {-6, -5, -1, 2, 1, 3, 1, 0, 2, 1}},
      {{-2, -2, -4, 2, 2, 0, 1, 2, 2, 2}, {0, -1, -3, 2, 2, 1, 1, 3, 3, 3}},
      {{-1, 1, 1, 1}, {-1, 1, 1, 1}},
      {{-2, 5, 1, 1}, {-2, 5, 1, 1}}
    };
    for (int[][] instance : instances) {
      int n = (instance[0].length - 1) / 3;
      for (boolean edgeFinding : new boolean[] {true, false}) {
        int[] counts = profileCumulativeCounts(n, instance[0], instance[1], edgeFinding);
        assertThat(counts[1])
            .as(
                "%s..%s, edge finding %s",
                Arrays.toString(instance[0]), Arrays.toString(instance[1]), edgeFinding)
            .isEqualTo(counts[0]);
      }
    }
  }

  @Test
  void edgeFindingCumulativeComputesTheAreaOfLongTasksInLong() {
    // the area of the tasks that edge finding tries to fit was summed in int: a task of duration
    // 536870908 and resource 8 overflowed and the single solution was lost
    int[][][] instances = {
      {{-2, -536870908, 1, 536870908, 2, 8, 10}, {-2, -536870908, 1, 536870908, 2, 8, 10}},
      {{-2, -10, 1, 10, 2, 536870907, 536870909}, {-2, -10, 1, 10, 2, 536870907, 536870909}},
      {{-2, -536870908, 1, 536870908, 1, 8, 10}, {0, -536870906, 1, 536870908, 2, 8, 10}}
    };
    for (int[][] instance : instances) {
      int[] counts = profileCumulativeCounts(2, instance[0], instance[1], true);
      assertThat(counts[1])
          .as("%s..%s", Arrays.toString(instance[0]), Arrays.toString(instance[1]))
          .isEqualTo(counts[0]);
    }
  }

  @Test
  void diffnPrunesAnOriginWhoseExcludedValuesReachTheEndOfTheIntegerRange() {
    // the sweep removed the origins from a start up to the date of an end, and that date is one
    // past IntDomain.MAX_INT for a rectangle ending there: the domain built for the pruning was
    // malformed and the search threw. Every rectangle has its origin at (x, x); the first two are
    // the same 1 x 2 rectangle, so no x is a solution, as the brute force says.
    int top = IntDomain.MAX_INT;
    long expected = 0;
    for (long v = top - 2; v <= top; v++) {
      // rectangles 0 and 1 overlap unless one ends before the other starts in some dimension
      boolean apart = v + 1 <= v || v + 2 <= v;
      expected += apart ? 1 : 0;
    }
    Store store = new Store();
    IntVar x = new IntVar(store, "x", top - 2, top);
    IntVar one = new IntVar(store, 1, 1);
    IntVar two = new IntVar(store, 2, 2);
    store.impose(
        new Diffn(new IntVar[][] {{x, x, one, two}, {x, x, one, two}, {x, x, one, one}}, true));
    assertThat(countInOrder(store, x)).isEqualTo((int) expected);
  }

  @Test
  void convexAllocationEvaluatesTheCostOfAVariableWiderThanItsTable() {
    // the cost of a variable whose initial domain is too wide to be tabulated was evaluated by a
    // call to the same method, which recursed until the stack overflowed
    ConvexCost[] f = {ConvexCost.abs(1, 1, -2), ConvexCost.square(1, 1, 0)};
    long expected = 0;
    for (int a = 0; a <= 70_000; a++) {
      for (int b = 0; b <= 2; b++) {
        for (int c = 0; c <= 3; c++) {
          expected += a + b == 3 && c >= f[0].value(a) + f[1].value(b) ? 1 : 0;
        }
      }
    }
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 70_000);
    IntVar b = new IntVar(store, "b", 0, 2);
    IntVar total = new IntVar(store, "total", 3, 3);
    IntVar cost = new IntVar(store, "cost", 0, 3);
    store.impose(new ConvexAllocation(new IntVar[] {a, b}, f, total, cost));
    assertThat(countInOrder(store, a, b, cost)).isEqualTo((int) expected);
  }

  @Test
  void diff2AndDisjointPruneAnOriginWhoseForbiddenIntervalEndsBeyondTheIntegerRange() {
    // a forbidden interval of the origins ending one past IntDomain.MAX_INT (a rectangle ending at
    // MAX_INT + 1) gave the domain MIN_INT..a plus MAX_INT + 1..MAX_INT: the narrowed domain was
    // malformed and the search threw ArrayIndexOutOfBoundsException. Three rectangles near the top
    // of the range; Diff2 lets rectangles of zero length overlap, Disjoint does not.
    // the first instance hits the narrowing by obligatory rectangles, the second the profile
    int[][][] instances = {
      {
        {0, 536870905, 0, 1, 536870908, 536870906, 1, 1, 536870908, 536870906, 1, 2},
        {0, 536870907, 1, 1, 536870909, 536870908, 1, 1, 536870909, 536870906, 1, 2}
      },
      {
        {3, 536870907, 0, 1, 536870907, 536870907, 1, 2, 536870906, 536870907, 2, 2},
        {5, 536870907, 0, 1, 536870909, 536870909, 2, 3, 536870907, 536870909, 3, 2}
      }
    };
    for (int q = 0; q < 2 * instances.length; q++) {
      boolean disjoint = q % 2 == 1;
      int[] min = instances[q / 2][0];
      int[] max = instances[q / 2][1];
      Store store = new Store();
      IntVar[] x = new IntVar[12];
      for (int i = 0; i < 12; i++) {
        x[i] = new IntVar(store, "v" + i, min[i], max[i]);
      }
      IntVar[][] rect = {
        Arrays.copyOfRange(x, 0, 4), Arrays.copyOfRange(x, 4, 8), Arrays.copyOfRange(x, 8, 12)
      };
      long expected =
          bruteForce(
                  x,
                  t -> {
                    for (int a = 0; a < 3; a++) {
                      for (int b = a + 1; b < 3; b++) {
                        boolean apart = false;
                        boolean empty = false;
                        for (int k = 0; k < 2; k++) {
                          apart |=
                              (long) t[4 * a + k] + t[4 * a + 2 + k] <= t[4 * b + k]
                                  || (long) t[4 * b + k] + t[4 * b + 2 + k] <= t[4 * a + k];
                          empty |= t[4 * a + 2 + k] == 0 || t[4 * b + 2 + k] == 0;
                        }
                        if (!apart && (disjoint || !empty)) {
                          return false;
                        }
                      }
                    }
                    return true;
                  })
              .size();
      boolean profile = q / 2 == 1;
      store.impose(disjoint ? new Disjoint(rect, profile) : new Diff2(rect, profile));
      assertThat(countInOrder(store, x)).as("instance %d", q).isEqualTo((int) expected);
    }
  }

  /**
   * Makes the first consistency call of the constraints imposed so far at level 2, after a random
   * bound at levels 1 and 2, and removes both levels, as a search that raises a level before it
   * propagates does.
   */
  private static void firstCallAboveTheRoot(Store store, IntVar[] vars, Random random) {
    for (int level = 1; level <= 2; level++) {
      store.setLevel(level);
      IntVar x = vars[random.nextInt(vars.length)];
      int v = x.min() + random.nextInt(x.max() - x.min() + 1);
      if (random.nextBoolean()) {
        x.domain.inMin(level, x, v);
      } else {
        x.domain.inMax(level, x, v);
      }
    }
    store.consistency();
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);
  }

  @Test
  void aConstraintWhoseFirstCallWasUndoneRunsAgainThoughNothingWakesIt() {
    // removing the level of a first call above the root left the constraints unqueued: In, which
    // prunes once and is woken by no event, a constraint over variables fixed at imposition, and a
    // constraint still queued behind a failure at that level never ran again, and the search
    // accepted the values they rule out
    Random random = new Random(20261126);
    for (int t = 0; t < 300; t++) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", -3, 6);
      IntVar y = new IntVar(store, "y", -3, 6);
      int a = random.nextInt(2);
      int b = random.nextInt(2);
      IntVar f = new IntVar(store, "f", a, a);
      IntVar g = new IntVar(store, "g", b, b);
      IntervalDomain allowed = new IntervalDomain();
      for (int v = -3; v <= 6; v++) {
        if (random.nextInt(3) == 0) {
          allowed.unionAdapt(v, v);
        }
      }
      IntVar[] vars = {x, y, f, g};
      int expected =
          bruteForce(vars, s -> s[0] <= s[1] && allowed.contains(s[1]) && s[2] != s[3]).size();
      store.impose(new XlteqY(x, y));
      store.impose(new In(y, allowed));
      store.impose(new XneqY(f, g));
      firstCallAboveTheRoot(store, new IntVar[] {x, y}, random);
      assertThat(countInOrder(store, vars)).as("instance %d", t).isEqualTo(expected);
    }
  }

  @Test
  void restartSearchWithAHookKeepsThePruningOfAConstraintThatPrunesOnce() {
    // each run of a restart search with a hook makes its first consistency call at a level of its
    // own, removed when the run ends: In(x, {5, 7}) was undone with it and, woken by no event,
    // never
    // ran again, so the second run took x = 0 as a better solution
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 9);
    IntVar y = new IntVar(store, "y", 0, 9);
    IntervalDomain allowed = new IntervalDomain(5, 5);
    allowed.unionAdapt(7, 7);
    store.impose(new In(x, allowed));
    store.impose(new XplusYeqC(x, y, 9));
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    SelectChoicePoint<IntVar> select =
        new SimpleSelect<>(new IntVar[] {y, x}, null, new IndomainMax<>());
    RestartSearch<IntVar> restarts =
        new RestartSearch<>(store, search, select, new ConstantCalculator(100), x);
    restarts.setRestartHook(
        new RestartHook() {
          @Override
          public void restart(Store s, int status) {}

          @Override
          public void solution() {}

          @Override
          public boolean completeMarked() {
            return false;
          }
        });
    restarts.setRestartsLimit(5);
    assertThat(restarts.labeling()).isTrue();
    assertThat(restarts.getIntCost()).isEqualTo(5);
  }

  @Test
  void xorSystemWhoseFirstCallWasUndoneChecksEveryRowAgain() {
    // the first call checks every row; a row it checked at a level then removed, such as an empty
    // row of parity 1 (xor(b, b) = 1), was not checked again and the search found solutions
    Random random = new Random(20261126);
    for (int t = 0; t < 300; t++) {
      Store store = new Store();
      int n = 3 + random.nextInt(4);
      IntVar[] b = new IntVar[n];
      for (int i = 0; i < n; i++) {
        b[i] = new IntVar(store, "b" + i, 0, 1);
      }
      int rows = 1 + random.nextInt(3);
      int[][] index = new int[rows][];
      IntVar[][] vars = new IntVar[rows][];
      int[] parity = new int[rows];
      for (int r = 0; r < rows; r++) {
        index[r] = random.ints(1 + random.nextInt(Math.min(4, n)), 0, n).toArray();
        vars[r] = Arrays.stream(index[r]).mapToObj(i -> b[i]).toArray(IntVar[]::new);
        parity[r] = random.nextInt(2);
      }
      int expected =
          bruteForce(
                  b,
                  s -> {
                    for (int r = 0; r < rows; r++) {
                      if (Arrays.stream(index[r]).map(i -> s[i]).sum() % 2 != parity[r]) {
                        return false;
                      }
                    }
                    return true;
                  })
              .size();
      store.impose(new XorSystem(vars, parity));
      firstCallAboveTheRoot(store, b, random);
      assertThat(countInOrder(store, b)).as("instance %d", t).isEqualTo(expected);
    }
  }

  @Test
  void tableCoverWhoseFirstCallWasUndoneReadsEveryDomainAgain() {
    // the first call kills the tuples out of the domains and checks every element; when its level
    // was removed the tuples came back alive and the flag kept the call from being made again, so
    // a value no tuple supports any more was kept
    Random random = new Random(20261126);
    for (int t = 0; t < 300; t++) {
      Store store = new Store();
      int groups = 2 + random.nextInt(2);
      IntVar[][] g = new IntVar[groups][];
      int[][][] tuples = new int[groups][][];
      for (int i = 0; i < groups; i++) {
        int size = 1 + random.nextInt(2);
        g[i] = new IntVar[size];
        for (int l = 0; l < size; l++) {
          g[i][l] = new IntVar(store, "g" + i + "_" + l, 0, 4);
        }
        tuples[i] = new int[1 + random.nextInt(5)][size];
        for (int[] tuple : tuples[i]) {
          for (int l = 0; l < size; l++) {
            tuple[l] = random.nextInt(5);
          }
        }
      }
      IntVar[] all = Arrays.stream(g).flatMap(Arrays::stream).toArray(IntVar[]::new);
      int expected =
          bruteForce(
                  all,
                  s -> {
                    if (Arrays.stream(s).distinct().count() != s.length) {
                      return false;
                    }
                    int at = 0;
                    for (int i = 0; i < groups; i++) {
                      int from = at;
                      if (Arrays.stream(tuples[i])
                          .noneMatch(
                              tu ->
                                  Arrays.equals(
                                      tu, Arrays.copyOfRange(s, from, from + tu.length)))) {
                        return false;
                      }
                      at += g[i].length;
                    }
                    return true;
                  })
              .size();
      store.impose(new TableCover(g, tuples, false));
      firstCallAboveTheRoot(store, all, random);
      assertThat(countInOrder(store, all)).as("instance %d", t).isEqualTo(expected);
    }
  }

  @Test
  void networkFlowWhoseFirstCallWasUndoneRestoresItsArcsAtEveryLevel() {
    // the variables queued by the imposition, processed by a first call at level 2, set the arcs
    // there from the domains of level 2; removing level 2 restored them from the domains of level
    // 1, and nothing restored them when level 1 went, so the search lost solutions
    Random random = new Random(20261126);
    for (int t = 0; t < 400; t++) {
      Store store = new Store();
      boolean varWeight = random.nextBoolean();
      int nodes = 3 + random.nextInt(2);
      int arcs = 3 + random.nextInt(3);
      int[] from = new int[arcs];
      int[] to = new int[arcs];
      int[] weight = new int[arcs];
      for (int k = 0; k < arcs; k++) {
        from[k] = random.nextInt(nodes);
        to[k] = (from[k] + 1 + random.nextInt(nodes - 1)) % nodes;
        weight[k] = random.nextInt(5) - 1;
      }
      int[] balance = new int[nodes];
      balance[0] = random.nextInt(3);
      balance[1 + random.nextInt(nodes - 1)] -= balance[0];
      IntVar[] x = new IntVar[arcs];
      for (int k = 0; k < arcs; k++) {
        x[k] = new IntVar(store, "f" + k, 0, 3);
      }
      IntVar w = new IntVar(store, "w", varWeight ? -1 : 0, varWeight ? 2 : 0);
      IntVar cost = new IntVar(store, "cost", -4, 12);
      NetworkBuilder net = new NetworkBuilder();
      Node[] node = new Node[nodes];
      for (int i = 0; i < nodes; i++) {
        node[i] = net.addNode("n" + i, balance[i]);
      }
      for (int k = 0; k < arcs; k++) {
        if (varWeight && k == 0) {
          net.addArc(node[from[k]], node[to[k]], w, x[k]);
        } else {
          net.addArc(node[from[k]], node[to[k]], weight[k], x[k]);
        }
      }
      net.setCostVariable(cost);
      IntVar[] vars = Arrays.copyOf(x, arcs + 2);
      vars[arcs] = w;
      vars[arcs + 1] = cost;
      int expected =
          bruteForce(
                  vars,
                  s -> {
                    int[] out = new int[nodes];
                    long total = 0;
                    for (int k = 0; k < arcs; k++) {
                      out[from[k]] += s[k];
                      out[to[k]] -= s[k];
                      total += (long) (varWeight && k == 0 ? s[arcs] : weight[k]) * s[k];
                    }
                    return Arrays.equals(out, balance) && total == s[arcs + 1];
                  })
              .size();
      store.impose(new NetworkFlow(net));
      firstCallAboveTheRoot(store, vars, random);
      assertThat(countInOrder(store, vars)).as("instance %d", t).isEqualTo(expected);
    }
  }

  @Test
  void geostWhoseFirstCallWasUndoneChecksEveryObjectAgain() {
    // every object is queued at construction and checked by the first call; an object fixed at
    // imposition is never queued by a change, so when the level of the first call was removed two
    // fixed overlapping squares were never checked again and the search found a solution
    for (int a = 0; a < 3; a++) {
      for (int b = 0; b < 3; b++) {
        Store store = new Store();
        List<Shape> shapes = List.of(new Shape(0, new int[] {0, 0}, new int[] {2, 2}));
        IntVar[] x = {
          new IntVar(store, "x0", a, a),
          new IntVar(store, "y0", 0, 0),
          new IntVar(store, "x1", b, b),
          new IntVar(store, "y1", 1, 1)
        };
        List<GeostObject> objects = new ArrayList<>();
        for (int i = 0; i < 2; i++) {
          objects.add(
              new GeostObject(
                  i,
                  new IntVar[] {x[2 * i], x[2 * i + 1]},
                  new IntVar(store, 0, 0),
                  new IntVar(store, 0, 0),
                  new IntVar(store, 1, 1),
                  new IntVar(store, 1, 1)));
        }
        store.impose(
            new Geost(objects, List.of(new NonOverlapping(objects, new int[] {0, 1})), shapes));
        store.setLevel(1);
        store.consistency();
        store.removeLevel(1);
        store.setLevel(0);
        // the squares of side 2 at (a, 0) and (b, 1) overlap unless they are 2 apart
        assertThat(countInOrder(store, x))
            .as("a = %d, b = %d", a, b)
            .isEqualTo(Math.abs(a - b) >= 2 ? 1 : 0);
      }
    }
  }

  @Test
  void arcTimesWhoseFirstCallWasUndoneChecksEveryNodeAgain() {
    // the first call removes the successors that a node's earliest time cannot reach; later calls
    // look only at the nodes whose times changed, so when its level was removed a successor ruled
    // out by fixed times came back for good
    Random random = new Random(20261126);
    for (int t = 0; t < 300; t++) {
      Store store = new Store();
      int n = 3;
      IntVar[] x = new IntVar[n];
      IntVar[] time = new IntVar[n];
      for (int v = 0; v < n; v++) {
        x[v] = new IntVar(store, "x" + v, 1, n);
        int fixed = random.nextInt(5);
        time[v] =
            random.nextBoolean()
                ? new IntVar(store, "t" + v, fixed, fixed)
                : new IntVar(store, "t" + v, 0, 4);
      }
      long[][] lag = new long[n][n];
      for (int v = 0; v < n; v++) {
        for (int w = 0; w < n; w++) {
          lag[v][w] = random.nextInt(4) - 1;
        }
      }
      IntVar[] vars = Arrays.copyOf(x, 2 * n);
      System.arraycopy(time, 0, vars, n, n);
      int expected =
          bruteForce(
                  vars,
                  s -> {
                    for (int v = 0; v < n; v++) {
                      int w = s[v] - 1;
                      if (s[n + w] < s[n + v] + lag[v][w]) {
                        return false;
                      }
                    }
                    return true;
                  })
              .size();
      store.impose(new ArcTimes(x, 1, time, lag));
      firstCallAboveTheRoot(store, vars, random);
      assertThat(countInOrder(store, vars)).as("instance %d", t).isEqualTo(expected);
    }
  }

  @Test
  void paretoFrontOfAModelNotPropagatedAtTheRootKeepsAConstraintThatPrunesOnce() {
    // each subproblem of MultiObjective makes its first consistency call at a level of its own,
    // removed when it ends: In(x, {3, 6}) ran in the first subproblem only, and a failure of a
    // later call dropped it from the queue again, so the front held points with x out of {3, 6}
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 9);
    IntVar y = new IntVar(store, "y", 0, 9);
    IntervalDomain allowed = new IntervalDomain(3, 3);
    allowed.unionAdapt(6, 6);
    store.impose(new In(x, allowed));
    store.impose(new XplusYgtC(x, y, 8));
    IntVar[] v = {x, y};
    MultiObjective<int[]> pareto =
        new MultiObjective<>(
            new MultiObjective.DepthFirst<>(
                store, new SimpleSelect<>(v, null, new IndomainMin<>()), v, v),
            false,
            false);
    assertThat(pareto.pareto()).isEqualTo(MultiObjective.Status.OPTIMAL);
    assertThat(pareto.front()).containsExactlyInAnyOrder(new int[] {3, 6}, new int[] {6, 3});
  }

  // ConsistencyChecker counted nodes where a second call of SequenceMdd pruned more: arcs removed
  // by
  // a pass change the diagram of the next one, and the store does not wake the constraint for its
  // own pruning; SequenceMdd now repeats its pass until it prunes nothing
  @Test
  void sequenceMddReachesItsFixpointInOneCall() {
    int none = org.jacop.constraints.SequenceMdd.NONE;
    Random random = new Random(7);
    int notAtFixpoint = 0;
    for (int t = 0; t < 400; t++) {
      Store store = new Store();
      int n = 3 + random.nextInt(2);
      IntVar[] arcs = new IntVar[n];
      IntVar[] in = new IntVar[n];
      IntVar[] out = new IntVar[n];
      for (int i = 0; i < n; i++) {
        arcs[i] = new IntVar(store, "a" + i, 0, n - 1);
        in[i] = new IntVar(store, "in" + i, 0, 6);
        out[i] = new IntVar(store, "out" + i, 0, 6);
        for (IntVar v : new IntVar[] {in[i], out[i]}) {
          if (random.nextBoolean()) {
            v.domain.inComplement(0, v, random.nextInt(7));
          }
        }
      }
      int[][] travel = new int[n][n];
      for (int[] row : travel) {
        for (int j = 0; j < n; j++) {
          row[j] = random.nextInt(5) == 0 ? none : random.nextInt(3);
        }
      }
      int[] delta = new int[n];
      for (int j = 0; j < n; j++) {
        delta[j] = random.nextInt(5) == 0 ? none : random.nextInt(2);
      }
      org.jacop.constraints.SequenceMdd c =
          new org.jacop.constraints.SequenceMdd(
              arcs, random.nextBoolean(), 0, in, out, travel, delta, 0, 1 + random.nextInt(3));
      store.impose(c);
      if (!store.consistency()) {
        continue;
      }
      List<Var> vars = new ArrayList<>(Arrays.asList(arcs));
      vars.addAll(Arrays.asList(in));
      vars.addAll(Arrays.asList(out));
      String before = vars.toString();
      try {
        c.consistency(store);
      } catch (FailException _) {
        notAtFixpoint++;
        continue;
      }
      if (!before.equals(vars.toString())) {
        notAtFixpoint++;
      }
    }
    assertThat(notAtFixpoint).isZero();
  }

  @Test
  void constraintImposedInAConsistencyListenerLeavesTheSearchLevelsIntact() {
    // Alldistinct asks the store to raise its level before its first consistency; imposed with
    // consistency at a leaf of a search, the store raised the level under the search, which then
    // made its next decisions at that level and never removed them: x1 = 0 came back after
    // x1 != 0 and the rejected leaf (0, 0) was found as a solution
    Store store = new Store();
    IntVar[] x = new IntVar[2];
    for (int i = 0; i < 2; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 2);
    }
    boolean[] imposed = {false};
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setConsistencyListener(
        new ConsistencyListener() {
          @Override
          public boolean executeAfterConsistency(boolean consistent) {
            if (!consistent || imposed[0] || Arrays.stream(x).anyMatch(v -> !v.singleton())) {
              return consistent;
            }
            imposed[0] = true;
            try {
              store.imposeWithConsistency(new Alldistinct(x));
            } catch (FailException e) {
              return false;
            }
            return true;
          }

          @Override
          public void setChildrenListeners(ConsistencyListener[] children) {}

          @Override
          public void setChildrenListeners(ConsistencyListener child) {}
        });
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(true);
    search.setAssignSolution(false);
    search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));
    Set<String> found = new HashSet<>();
    for (int i = 1; i <= search.getSolutionListener().solutionsNo(); i++) {
      found.add(
          Arrays.stream(search.getSolutionListener().getSolution(i))
              .map(d -> String.valueOf(((IntDomain) d).value()))
              .collect(Collectors.joining(",")));
    }
    assertThat(imposed[0]).isTrue();
    // every tuple but the rejected leaf (0, 0), each once
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(8);
    assertThat(found).hasSize(8).doesNotContain("0,0");
    assertThat(store.level).isZero();
    for (IntVar v : x) {
      assertThat(v.dom().eq(new IntervalDomain(0, 2))).as(v.toString()).isTrue();
    }
  }

  @Test
  void diff2ImposedAboveTheRootChecksRectanglesFixedBeforeTheNextLevel() {
    // imposed in a search without a consistency (as from a ConsistencyListener), Diff2 queued all
    // its variables; the decision of the next level cleared that queue, so the two rectangles fixed
    // earlier were skipped as checked and their overlap was accepted
    Store store = new Store();
    IntVar[][] r = new IntVar[3][4];
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 4; j++) {
        r[i][j] = new IntVar(store, "r" + i + j, j < 2 ? 0 : 1, j < 2 ? 3 : 1);
      }
    }
    store.setLevel(1);
    for (int i = 0; i < 2; i++) {
      for (int j = 0; j < 2; j++) {
        r[i][j].domain.in(1, r[i][j], 0, 0);
      }
    }
    assertThat(store.consistency()).isTrue();
    store.setLevel(2);
    store.impose(new Diff2(r));
    store.setLevel(3);
    r[2][0].domain.in(3, r[2][0], 3, 3);
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void diffnRedoingAnUndoneFirstConsistencyChecksRectanglesFixedEarlier() {
    // imposed in a search over two overlapping rectangles fixed earlier, Diffn failed at its first
    // consistency one level up; removing that level cleared its changed rectangles, so the first
    // consistency redone at the same level skipped both as checked and accepted the overlap
    Store store = new Store();
    IntVar[][] r = new IntVar[3][4];
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 4; j++) {
        r[i][j] = new IntVar(store, "r" + i + j, j < 2 ? 0 : 1, j < 2 ? 3 : 1);
      }
    }
    store.setLevel(1);
    for (int i = 0; i < 2; i++) {
      for (int j = 0; j < 2; j++) {
        r[i][j].domain.in(1, r[i][j], 0, 0);
      }
    }
    assertThat(store.consistency()).isTrue();
    store.setLevel(2);
    store.impose(new Diffn(r, true));
    store.setLevel(3);
    r[2][0].domain.in(3, r[2][0], 3, 3);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(3);
    store.setLevel(3);
    r[2][0].domain.in(3, r[2][0], 2, 2);
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void geostRedoingAnUndoneFirstConsistencyCountsAGroundedVariableOnce() {
    // the store queues every variable again when it redoes a first consistency whose level was
    // removed; Geost counted the variable just fixed at that level a second time, so object 1
    // looked ground with y open and the search lost solutions
    Store store = new Store();
    IntVar[][] p = new IntVar[3][2];
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < 3; i++) {
      for (int d = 0; d < 2; d++) {
        p[i][d] = new IntVar(store, "p" + i + d, 0, 1);
      }
      objects.add(
          new GeostObject(
              i,
              p[i],
              new IntVar(store, "s" + i, 0, 0),
              new IntVar(store, "t" + i, 0, 0),
              new IntVar(store, "d" + i, 1, 1),
              new IntVar(store, "e" + i, 1, 1)));
    }
    store.setLevel(1);
    p[0][0].domain.in(1, p[0][0], 0, 0);
    store.impose(
        new Geost(
            objects,
            List.of(new NonOverlapping(objects, new int[] {0, 1, 2})),
            List.of(new Shape(0, new int[] {0, 0}, new int[] {1, 1}))));
    store.setLevel(2);
    p[1][0].domain.in(2, p[1][0], 1, 1);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(2);
    store.setLevel(2);
    p[1][0].domain.in(2, p[1][0], 0, 0);
    assertThat(store.consistency()).isTrue();
    // objects 0 and 1 take the two cells of column 0, object 2 either cell of column 1
    IntVar[] all = Arrays.stream(p).flatMap(Arrays::stream).toArray(IntVar[]::new);
    assertThat(noOfAllSolutions(store, all)).isEqualTo(4);
  }

  @Test
  void childSearchRecordsItsSolutionsWithTheMasterSolutionNumbers() {
    // a child search recording its solutions wrote the master's number one past the end of its
    // array (an exception at its first solution), and a child that did not record them overwrote
    // the count of a master that did, which then copied past the end of its arrays
    for (boolean masterRecords : new boolean[] {false, true}) {
      for (boolean childRecords : new boolean[] {false, true}) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", 0, 2);
        IntVar y = new IntVar(store, "y", 0, 1);
        DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
        DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
        master.setPrintInfo(false);
        child.setPrintInfo(false);
        child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
        master.addChildSearch(child);
        master.getSolutionListener().searchAll(true);
        child.getSolutionListener().searchAll(true);
        master.getSolutionListener().recordSolutions(masterRecords);
        child.getSolutionListener().recordSolutions(childRecords);
        assertThat(
                master.labeling(
                    store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>())))
            .isTrue();
        assertThat(child.getSolutionListener().solutionsNo()).isEqualTo(6);
        assertThat(x.singleton() && y.singleton()).isTrue();
        if (masterRecords) {
          assertThat(master.getSolutionListener().solutionsNo()).isEqualTo(3);
        }
        if (masterRecords && childRecords) {
          for (int i = 1; i <= 6; i++) {
            int parent = child.getSolutionListener().getParentSolution(i);
            assertThat(parent).isEqualTo((i - 1) / 2);
            assertThat(
                    ((IntDomain) master.getSolutionListener().getSolution(parent + 1)[0]).value())
                .isEqualTo((i - 1) / 2);
          }
        }
      }
    }
  }

  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchStoppedAtItsSolutionLimitLeavesTheStoreAtItsLevel() {
    // the solution limit stopped the searches below where they found the solution, and the
    // priority search removed only its own level, so the store stayed at the level of that leaf
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 2);
    IntVar y = new IntVar(store, "y", 0, 2);
    IntVar u = new IntVar(store, "u", 0, 1);
    IntVar v = new IntVar(store, "v", 0, 1);
    store.impose(new XneqY(x, y));
    DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
    searches[0] = new DepthFirstSearch<>();
    searches[0].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {x, y}, null, new IndomainMax<>()));
    searches[1] = new DepthFirstSearch<>();
    searches[1].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {u, v}, null, new IndomainMax<>()));
    for (DepthFirstSearch<IntVar> search : searches) {
      search.setPrintInfo(false);
    }
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {x, u}, new SmallestDomain<>(), searches);
    priority.setPrintInfo(false);
    assertThat(priority.labeling(store)).isTrue();
    assertThat(store.level).isZero();
    assertThat(List.of(x.value(), y.value(), u.value(), v.value())).containsExactly(2, 1, 1, 1);
  }

  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchKeepsTheAssignedSolutionOfAConstraintThatRaisesTheLevel() {
    // Alldistinct asks the search to raise the level before the first consistency; the priority
    // search assigned the solution in that level and then removed it, so y was left open
    for (boolean all : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 2);
      IntVar y = new IntVar(store, "y", 0, 2);
      IntVar u = new IntVar(store, "u", 0, 1);
      IntVar v = new IntVar(store, "v", 0, 1);
      store.impose(new Alldistinct(new IntVar[] {x, y}));
      DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
      searches[0] = new DepthFirstSearch<>();
      searches[0].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {x, y}, null, new IndomainMin<>()));
      searches[1] = new DepthFirstSearch<>();
      searches[1].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {u, v}, null, new IndomainMin<>()));
      for (DepthFirstSearch<IntVar> search : searches) {
        search.setPrintInfo(false);
      }
      PrioritySearch<IntVar> priority =
          new PrioritySearch<>(new IntVar[] {x, u}, new SmallestDomain<>(), searches);
      priority.setPrintInfo(false);
      if (all) {
        priority.setSolutionLimit(Integer.MAX_VALUE);
      }
      assertThat(priority.labeling(store)).isTrue();
      assertThat(x.singleton() && y.singleton() && u.singleton() && v.singleton()).isTrue();
      assertThat(x.value()).isNotEqualTo(y.value());
      // the same as a depth-first search over the same variables
      Store reference = new Store();
      IntVar rx = new IntVar(reference, "x", 0, 2);
      IntVar ry = new IntVar(reference, "y", 0, 2);
      reference.impose(new Alldistinct(new IntVar[] {rx, ry}));
      DepthFirstSearch<IntVar> dfs = new DepthFirstSearch<>();
      dfs.setPrintInfo(false);
      assertThat(
              dfs.labeling(
                  reference, new SimpleSelect<>(new IntVar[] {rx, ry}, null, new IndomainMin<>())))
          .isTrue();
      assertThat(store.level).isEqualTo(reference.level);
    }
  }

  @Test
  void masterSearchAssignsTheLastSolutionOfAnOptimizingChildSearchThatRecordsThem() {
    // the child search finds several better solutions under one solution of the master; the
    // master assigned the one a binary search met first, not the last and best one
    for (boolean masterRecords : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 1);
      IntVar y = new IntVar(store, "y", 0, 3);
      IntVar cost = new IntVar(store, "cost", -4, 3);
      store.impose(new LinearInt(new IntVar[] {y, x, cost}, new int[] {1, -4, -1}, "==", 0));
      DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
      DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
      master.setPrintInfo(false);
      child.setPrintInfo(false);
      child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMax<>()));
      master.addChildSearch(child);
      master.getSolutionListener().recordSolutions(masterRecords);
      child.getSolutionListener().recordSolutions(true);
      assertThat(
              master.labeling(
                  store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()), cost))
          .isTrue();
      assertThat(master.getCostValue()).isEqualTo(-4);
      assertThat(child.getSolutionListener().solutionsNo()).isEqualTo(8);
      assertThat(List.of(x.value(), y.value(), cost.value())).containsExactly(1, 0, -4);
    }
  }

  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchAssignsTheSolutionOfAChildSearchThatRecordsItsSolutions() {
    // the child search of a priority search numbered its solutions by the listener of the linking
    // search, so no child solution matched the priority search's and the child's variables were
    // left open after the search
    for (boolean optimize : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 1);
      IntVar y = new IntVar(store, "y", 0, 1);
      IntVar z = new IntVar(store, "z", 0, 2);
      IntVar cost = new IntVar(store, "cost", -10, 10);
      store.impose(new LinearInt(new IntVar[] {x, y, z, cost}, new int[] {1, 2, -1, -1}, "==", 0));
      DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
      searches[0] = new DepthFirstSearch<>();
      searches[0].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMax<>()));
      searches[1] = new DepthFirstSearch<>();
      searches[1].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMax<>()));
      DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
      child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {z}, null, new IndomainMin<>()));
      child.getSolutionListener().searchAll(true);
      child.getSolutionListener().recordSolutions(true);
      for (DepthFirstSearch<IntVar> search : List.of(searches[0], searches[1], child)) {
        search.setPrintInfo(false);
      }
      PrioritySearch<IntVar> priority =
          new PrioritySearch<>(new IntVar[] {x, y}, new SmallestDomain<>(), searches);
      priority.setPrintInfo(false);
      priority.addChildSearch(child);
      boolean found;
      if (optimize) {
        found = priority.labeling(store, cost);
      } else {
        priority.setSolutionLimit(Integer.MAX_VALUE);
        found = priority.labeling(store);
      }
      assertThat(found).isTrue();
      assertThat(child.getSolutionListener().solutionsNo()).isEqualTo(optimize ? 6 : 12);
      // the last solution: x = 0 and y = 0 last, and z = 2 the last (and best) under them
      assertThat(List.of(x.value(), y.value(), z.value(), cost.value()))
          .containsExactly(0, 0, 2, -2);
    }
  }

  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchReportsNoSolutionWhenItsChildSearchFails() {
    // when the child search found no solution for the last assignment of the priority search, the
    // priority search still reported that assignment as a solution and assigned it at the end
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar sum = new IntVar(store, "sum", 0, 2);
    IntVar a = new IntVar(store, "a", 0, 1);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar c = new IntVar(store, "c", 0, 2);
    store.impose(new XplusYeqZ(x, y, sum));
    // c != 2 when x = y = 1, and then a, b and c cannot differ, which only the search finds
    store.impose(new XneqY(c, sum));
    store.impose(new XneqY(a, b));
    store.impose(new XneqY(b, c));
    store.impose(new XneqY(a, c));
    DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
    searches[0] = new DepthFirstSearch<>();
    searches[0].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()));
    searches[1] = new DepthFirstSearch<>();
    searches[1].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    child.setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {a, b, c}, null, new IndomainMin<>()));
    for (DepthFirstSearch<IntVar> search : List.of(searches[0], searches[1], child)) {
      search.setPrintInfo(false);
    }
    PrioritySearch<IntVar> priority = new PrioritySearch<>(new IntVar[] {x, y}, null, searches);
    priority.setPrintInfo(false);
    priority.addChildSearch(child);
    priority.setSolutionLimit(Integer.MAX_VALUE);
    assertThat(priority.labeling(store)).isTrue();
    assertThat(priority.getSolutionListener().solutionsNo()).isEqualTo(3);
    assertThat(List.of(x.value(), y.value(), a.value(), b.value(), c.value()))
        .containsExactly(1, 0, 0, 1, 2);
  }

  // With sub_circuit_scc_pruning=false only the dominator pruning checks the circuit, and it is
  // skipped after calls that prune nothing: a skipped call accepted two cycles, x = [2, 1, 4, 3].
  @Test
  void subcircuitWithDominatorPruningOnlyFindsExactlyTheBruteForceSolutions() {
    Random random = new Random(43);
    for (int run = 0; run < 400; run++) {
      Store store = new Store();
      IntVar[] x = randomSubcircuitVars(store, 1 + random.nextInt(6), random);
      String instance = "run " + run + " subcircuit " + domainsOf(x);
      Set<String> expected =
          bruteForce(x, SingleConstraintTest::isSubcircuit).stream()
              .map(Arrays::toString)
              .collect(Collectors.toSet());
      System.setProperty("sub_circuit_scc_pruning", "false");
      try {
        store.impose(new Subcircuit(x));
      } finally {
        System.clearProperty("sub_circuit_scc_pruning");
      }

      Set<String> found = new HashSet<>();
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.setSolutionListener(
          new SimpleSolutionListener<>() {
            @Override
            public boolean executeAfterSolution(Search<IntVar> s, SelectChoicePoint<IntVar> sel) {
              found.add(Arrays.toString(Arrays.stream(x).mapToInt(IntVar::value).toArray()));
              return super.executeAfterSolution(s, sel);
            }
          });
      search.getSolutionListener().searchAll(true);
      search.labeling(store, new SimpleSelect<>(x, null, new IndomainRandom<>(run)));
      assertThat(found).as(instance).isEqualTo(expected);
    }
  }

  // Values reads its difference graph once more at its first call below the root, from the root
  // domains: the root domain of a view of y = 2*w was read from the view's domain, which holds the
  // current values of w, so a decision w = 2 linked p and q of q = p + y for good and lost the six
  // solutions with w = 0 and p = q.
  @Test
  void valuesReadsTheRootDomainOfAViewThroughItsBase() {
    for (boolean view : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar w = new IntVar(store, "w", 0, 2);
      IntVar y = view ? new AffineView(store, "y", w, 2, 0) : new IntVar(store, "y", 0, 4);
      if (!view) {
        store.impose(new XmulCeqZ(w, 2, y));
      }
      IntVar p = new IntVar(store, "p", 0, 5);
      IntVar q = new IntVar(store, "q", 0, 9);
      IntVar n = new IntVar(store, "n", 1, 2);
      store.impose(new XplusYeqZ(p, y, q));
      store.impose(new Values(new IntVar[] {p, q}, n));
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      search.labeling(
          store, new SimpleSelect<>(new IntVar[] {w, p, q, n}, null, new IndomainMax<>()));
      assertThat(search.getSolutionListener().solutionsNo()).as("view " + view).isEqualTo(18);
    }
  }

  // Knapsack kept the critical item and the optimal profit of the relaxation computed by a
  // consistency that failed one level up: after the backtrack a direct second consistency call
  // bounded the profit by the capacity 7 of the failed level and removed the solution 1, 1, 2 of
  // capacity 8 and profit 7.
  @Test
  void knapsackRecomputesTheRelaxationAfterABacktrackedFailure() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 1);
    IntVar x1 = new IntVar(store, "x1", 1, 1);
    IntVar x2 = new IntVar(store, "x2", 0, 2);
    IntVar capacity = new IntVar(store, "capacity", 4, 8);
    capacity.domain.inComplement(0, capacity, 6);
    IntVar profit = new IntVar(store, "profit", 5, 10);
    Knapsack knapsack =
        new Knapsack(
                new int[] {2, 3, 1},
                new int[] {3, 1, 2},
                new IntVar[] {x0, x1, x2},
                capacity,
                profit)
            .dynamicProgramming(false);
    store.impose(knapsack);
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    capacity.domain.in(1, capacity, 7, 7);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(1);
    store.setLevel(0);
    store.setLevel(1);
    knapsack.consistency(store);
    assertThat(store.consistency()).isTrue();
    assertThat(profit.domain.contains(7)).as(profit.toString()).isTrue();
  }

  // A no-good that lists one variable with two values always holds and impose leaves it out, but a
  // direct consistency call read its watches, which impose never set: IllegalStateException with a
  // fixed x, NullPointerException otherwise.
  @Test
  void noGoodListingAVariableWithTwoValuesTakesADirectConsistencyCall() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 1, 3);
    NoGood noGood = new NoGood(new IntVar[] {x, y, y}, new int[] {0, 1, 0});
    store.impose(noGood);
    assertThat(store.consistency()).isTrue();
    noGood.consistency(store);
    x.domain.in(0, x, 0, 0);
    assertThat(store.consistency()).isTrue();
    noGood.consistency(store);
    assertThat(x.dom().toString()).isEqualTo("0");
    assertThat(y.dom().toString()).isEqualTo("{1..3}");
  }

  // NetworkFlow restores an arc changed at a higher level for changes of a lower one (a late arc)
  // from the domain of its variable when a level is removed. s0 narrowed at level 3 without a
  // consistency, then an empty level 4 removed: the restore moved the flow of s0 out of its arc
  // without registering the nodes left unbalanced, so the network failed at h0 = 1, which has six
  // solutions as without the walk.
  @Test
  void networkFlowRepairsTheBalancesOfAnArcRestoredFromANarrowedDomain() {
    for (boolean walk : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar[] x = {
        new IntVar(store, "x0", 0, 2),
        new IntVar(store, "x1", 0, 1),
        new IntVar(store, "h0", 0, 2),
        new IntVar(store, "h1", 0, 2),
        new IntVar(store, "h2", 1, 2),
        new IntVar(store, "s0", 0, 2),
        new IntVar(store, "s1", 0, 0),
        new IntVar(store, "s2", 0, 2),
        new IntVar(store, "cost", 0, 4)
      };
      x[8].domain.inComplement(0, x[8], 3);
      store.imposeDecomposition(
          new SoftGCC(
              new IntVar[] {x[0], x[1]},
              new IntVar[] {x[2], x[3], x[4]},
              new IntVar[] {x[5], x[6], x[7]},
              x[8],
              ViolationMeasure.VALUE_BASED));
      store.setLevel(1);
      assertThat(store.consistency()).isTrue();
      if (walk) {
        x[5].domain.in(1, x[5], 0, 1);
        store.setLevel(2);
        assertThat(store.consistency()).isTrue();
        store.setLevel(3);
        x[8].domain.in(3, x[8], 2, 4);
        x[5].domain.in(3, x[5], 0, 0);
        store.setLevel(4);
        store.removeLevel(4);
        store.setLevel(3);
        store.removeLevel(3);
        store.setLevel(2);
      } else {
        x[5].domain.in(1, x[5], 0, 1);
        store.setLevel(2);
        assertThat(store.consistency()).isTrue();
      }
      store.setLevel(3);
      x[2].domain.in(3, x[2], 1, 1);
      assertThat(store.consistency()).as("after the walk " + walk).isTrue();
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(false);
      search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));
      assertThat(search.getSolutionListener().solutionsNo())
          .as("after the walk " + walk)
          .isEqualTo(6);
    }
  }

  @Test
  void elementVariableKeepsTheSharedEmptyDomainEmpty() {
    // a position whose variable shares no value with the rest of the value domain had as its
    // supports the empty domain an intersection of a small dense and an interval domain returns,
    // SmallDenseDomain.emptyDomain, which moving a support there then changed for every domain
    Store store = new Store();
    IntVar index = new IntVar(store, "i", 1, 4);
    IntVar value = new IntVar(store, "v", 1, 2);
    IntVar x0 = new IntVar(store, "x0", 2, 2);
    IntVar x1 = new IntVar(store, "x1", 3, 3);
    IntervalDomain d2 = new IntervalDomain(1, 1);
    d2.unionAdapt(3, 4);
    IntervalDomain d3 = new IntervalDomain(1, 1);
    d3.unionAdapt(3, 3);
    IntVar x2 = new IntVar(store, "x2", d2);
    IntVar x3 = new IntVar(store, "x3", d3);
    store.impose(new ElementVariable(index, new IntVar[] {x0, x1, x2, x3}, value));
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.labeling(
        store,
        new SimpleSelect<>(
            new IntVar[] {index, x3, x0, x1, value, x2}, null, new IndomainRandom<>(46)));
    // i = 1: 6 solutions, i = 3: 2, i = 4: 3
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(11);
    assertThat(SmallDenseDomain.emptyDomain.isEmpty()).isTrue();
    assertThat(new SmallDenseDomain(5, 6).intersect(new IntervalDomain(10, 10)).isEmpty()).isTrue();
  }

  @Test
  void binaryBitTableOverARefilledTupleArrayTakesItsNewPairs() {
    // the bit-sets were shared by the identity of the tuple array: a second table given the same
    // array filled with other pairs took the bit-sets of the first pairs
    int[][] tuples = {{1, 1}, {2, 2}};
    Store first = new Store();
    IntVar x = new IntVar(first, "x", 1, 3);
    IntVar y = new IntVar(first, "y", 1, 3);
    first.impose(new BinaryBitTable(x, y, tuples));
    assertThat(first.consistency()).isTrue();
    tuples[0][1] = 2;
    tuples[1][1] = 1;
    Store second = new Store();
    IntVar u = new IntVar(second, "u", 1, 3);
    IntVar w = new IntVar(second, "w", 1, 3);
    second.impose(new BinaryBitTable(u, w, tuples));
    assertThat(second.consistency()).isTrue();
    second.setLevel(1);
    u.domain.in(1, u, 1, 1);
    assertThat(second.consistency()).isTrue();
    assertThat(w.value()).isEqualTo(2);
  }

  @Test
  void sequenceMddLinksNoDepartureWithoutATimeByItsStepTravel() {
    // node 1 has no departure time, so the arc 1 -> 2 links no times; with a step travel on that
    // arc the backward pass still asked for a departure that reaches 2 by its arrival 1 and failed,
    // although 0 -> 1 -> 2 -> 0 with in1 = 4 is a solution (without steps the arc was unlinked)
    Store store = new Store();
    int n = 3;
    IntVar[] arcs = new IntVar[n];
    for (int i = 0; i < n; i++) {
      // the circuit 0 -> 1 -> 2 -> 0
      arcs[i] = new IntVar(store, "a" + i, (i + 1) % n, (i + 1) % n);
    }
    IntVar[] in = {
      new IntVar(store, "in0", 0, 9), new IntVar(store, "in1", 0, 9), new IntVar(store, "in2", 1, 1)
    };
    IntVar[] out = {new IntVar(store, "out0", 0, 9), null, new IntVar(store, "out2", 0, 9)};
    int[][][] steps = new int[n][n][];
    steps[0][1] = new int[] {4};
    steps[1][2] = new int[] {3, 4, 2};
    steps[2][0] = new int[] {0};
    int none = org.jacop.constraints.SequenceMdd.NONE;
    store.impose(
        new org.jacop.constraints.SequenceMdd(
            arcs, false, 0, in, out, steps, 3, new int[] {none, none, none}, 0, 2));
    assertThat(store.consistency()).isTrue();
    assertThat(in[1].min()).isEqualTo(4);
  }

  @Test
  void regularStopsAtTheImposeDeadline() {
    // building the layered graph of a regular constraint over 10,000 positions took 7 s and did
    // not look at the time-out; past the store's impose deadline the impose now fails, and a
    // later impose without a deadline builds the graph as before
    Fsm fsm = new Fsm();
    FsmState a = new FsmState();
    FsmState b = new FsmState();
    fsm.allStates.add(a);
    fsm.allStates.add(b);
    fsm.initState = a;
    fsm.finalStates.add(a);
    fsm.finalStates.add(b);
    a.addTransition(new FsmTransition(new IntervalDomain(1, 1), b));
    b.addTransition(new FsmTransition(new IntervalDomain(2, 2), a));
    Store store = new Store();
    IntVar[] x = new IntVar[6];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 2);
    }
    store.setImposeDeadline(1);
    assertThat(store.imposeDeadlinePassed()).isTrue();
    assertThatThrownBy(() -> store.impose(new Regular(fsm, x))).isInstanceOf(FailException.class);
    store.setImposeDeadline(0);
    store.impose(new Regular(fsm, x));
    assertThat(store.consistency()).isTrue();
    assertThat(x[0].singleton(1) && x[1].singleton(2) && x[5].singleton(2)).isTrue();
  }

  @Test
  void sharedRegularGraphsAreReleasedWithTheirAutomaton() throws InterruptedException {
    // the static cache of shared graphs is keyed weakly by the automaton, but each graph held its
    // key: every graph built in a JVM stayed (24 MB per run of 50 regular constraints in process)
    java.lang.ref.WeakReference<Fsm> released = sharedRegularImposed();
    for (int i = 0; i < 50 && released.get() != null; i++) {
      System.gc();
      Thread.sleep(10);
    }
    assertThat(released.get()).isNull();
  }

  private static java.lang.ref.WeakReference<Fsm> sharedRegularImposed() {
    Fsm fsm = new Fsm();
    FsmState a = new FsmState();
    FsmState b = new FsmState();
    fsm.allStates.add(a);
    fsm.allStates.add(b);
    fsm.initState = a;
    fsm.finalStates.add(b);
    a.addTransition(new FsmTransition(new IntervalDomain(1, 2), b));
    b.addTransition(new FsmTransition(new IntervalDomain(1, 1), a));
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 2);
    }
    store.impose(new Regular(fsm, x).shareGraph());
    assertThat(store.consistency()).isTrue();
    return new java.lang.ref.WeakReference<>(fsm);
  }

  @Test
  void spreadWithANegativeCostBoundFailsAtOnce() {
    // narrow() lowered the root of the cost bound while root * root > cost.max(), which a negative
    // cost.max() keeps true until the square overflows: about 3e9 steps, a second per propagation
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          for (int k = 0; k < 20; k++) {
            Store store = new Store();
            IntVar[] x = {new IntVar(store, "x0", 0, 3), new IntVar(store, "x1", 0, 3)};
            IntVar cost = new IntVar(store, "cost", -50, -1);
            store.impose(new Spread(x, 2, 3, 3, cost));
            assertThat(store.consistency()).isFalse();
          }
        });
  }

  @Test
  void divReachesTheBoundsOfAWideDivisorAtOnce() {
    // x div y = z with y over JaCoP's range: the bounds of y were searched from its ends 128
    // divisors per call, so the fixpoint took millions of calls, about a second per propagation
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          for (int k = 0; k < 10; k++) {
            Store store = new Store();
            IntVar x = new IntVar(store, "x", -536870909, 300000000);
            IntVar y = new IntVar(store, "y", -536870909, 536870909);
            IntVar z = new IntVar(store, "z", 1, 1);
            store.impose(new XdivYeqZ(x, y, z));
            assertThat(store.consistency()).isTrue();
            assertThat(y.min()).isEqualTo(-536870909);
            assertThat(y.max()).isEqualTo(300000000);
            store.impose(new XeqC(x, -536870909));
            assertThat(store.consistency()).isTrue();
            assertThat(y.max()).isEqualTo(-268435455);
          }
        });
  }

  @Test
  void amongVarCountsWideDomainsPerSegment() {
    // AmongVar over var int: the counts were kept per value of the union of the y domains, arrays
    // of 2^30 entries, and every value was visited at each call
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          Store store = new Store();
          IntVar x1 = new IntVar(store, "x1", 7, 7);
          IntVar x2 = new IntVar(store, "x2", -536870909, 536870909);
          IntVar y = new IntVar(store, "y", -536870909, 536870909);
          IntVar n = new IntVar(store, "n", 0, 0);
          store.impose(new AmongVar(new IntVar[] {x1, x2}, new IntVar[] {y}, n));
          assertThat(store.consistency()).isTrue();
          assertThat(y.domain.contains(7)).isFalse();
          assertThat(y.getSize()).isEqualTo(1073741818);

          Store wide = new Store();
          IntVar[] x = new IntVar[3];
          for (int i = 0; i < x.length; i++) {
            x[i] = new IntVar(wide, "x" + i, -536870909, 536870909);
          }
          IntVar z = new IntVar(wide, "z", -536870909, 536870909);
          IntVar m = new IntVar(wide, "m", 1, 2);
          wide.impose(new AmongVar(x, new IntVar[] {z}, m));
          assertThat(wide.consistency()).isTrue();
          wide.impose(new XeqC(x[0], 3));
          wide.impose(new XeqC(z, 3));
          assertThat(wide.consistency()).isTrue();
          assertThat(m.domain.contains(1)).isTrue();
        });
  }

  @Test
  void allDifferentListsOpensAWideRowByTheFixedRows() {
    // a row left with one var int: its candidate values were listed from the domain, 2^30 of them
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          Store store = new Store();
          IntVar a1 = new IntVar(store, "a1", 5, 5);
          IntVar a2 = new IntVar(store, "a2", -536870909, 536870909);
          IntVar b1 = new IntVar(store, "b1", 5, 5);
          IntVar b2 = new IntVar(store, "b2", 7, 7);
          IntVar c1 = new IntVar(store, "c1", 6, 6);
          IntVar c2 = new IntVar(store, "c2", 8, 8);
          store.impose(new AllDifferentLists(new IntVar[][] {{a1, a2}, {b1, b2}, {c1, c2}}));
          assertThat(store.consistency()).isTrue();
          assertThat(a2.domain.contains(7)).isFalse();
          assertThat(a2.domain.contains(8)).isTrue();
          assertThat(a2.getSize()).isEqualTo(1073741818);
        });
  }

  @Test
  void valuesMatchesWideVariablesWithoutTheirValues() {
    // nvalue over var int: the value graph of the matching had one edge per value of each domain
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          Store store = new Store();
          IntVar a = new IntVar(store, "a", -536870909, 536870909);
          IntVar b = new IntVar(store, "b", 1, 1);
          IntVar c = new IntVar(store, "c", 1, 1);
          IntVar count = new IntVar(store, "count", 1, 3);
          store.impose(new Values(new IntVar[] {a, b, c}, count));
          assertThat(store.consistency()).isTrue();
          assertThat(count.max()).isEqualTo(2);
          store.impose(new XeqC(count, 1));
          assertThat(store.consistency()).isTrue();
          assertThat(a.singleton(1)).isTrue();
        });
  }

  @Test
  void sameAndUsedByOverWideDomainsPruneToTheOtherListUntilTheNetworkFits() {
    // var int lists: the flow network had a node per value and an arc per value of each domain
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          for (boolean usedBy : new boolean[] {false, true}) {
            Store store = new Store();
            IntVar a = new IntVar(store, "a", -536870909, 536870909);
            IntVar b = new IntVar(store, "b", -536870909, 536870909);
            IntVar c = new IntVar(store, "c", -536870909, 536870909);
            IntVar d = new IntVar(store, "d", -536870909, 536870909);
            IntVar[] x = {a, b};
            IntVar[] y = {c, d};
            store.impose(usedBy ? new UsedBy(x, y) : new Same(x, y));
            assertThat(store.consistency()).isTrue();
            store.impose(new XeqC(a, 3));
            store.impose(new XeqC(b, 5));
            assertThat(store.consistency()).isTrue();
            assertThat(c.getSize() == 2 && c.domain.contains(3) && c.domain.contains(5)).isTrue();
            store.impose(new XneqC(c, 5));
            assertThat(store.consistency()).isTrue();
            assertThat(c.singleton(3)).isTrue();
            assertThat(d.singleton(5)).isTrue();
          }
        });
  }

  @Test
  void softAlldifferentOverWideDomainsCountsWithoutTheFlowNetwork() {
    // var int variables: the flow network had a node per value of the union of the domains
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          for (ViolationMeasure measure :
              new ViolationMeasure[] {
                ViolationMeasure.VARIABLE_BASED, ViolationMeasure.DECOMPOSITION_BASED
              }) {
            Store store = new Store();
            IntVar[] x = new IntVar[3];
            for (int i = 0; i < x.length; i++) {
              x[i] = new IntVar(store, "x" + i, -536870909, 536870909);
            }
            IntVar cost = new IntVar(store, "cost", 0, 3);
            store.imposeDecompositionWithConsistency(new SoftAlldifferent(x, cost, measure));
            assertThat(store.consistency()).isTrue();
            store.impose(new XeqC(x[0], 5));
            store.impose(new XeqC(x[1], 5));
            assertThat(store.consistency()).isTrue();
            assertThat(cost.min()).isEqualTo(1);
            store.impose(new XeqC(x[2], 5));
            assertThat(store.consistency()).isTrue();
            assertThat(cost.singleton(measure == ViolationMeasure.VARIABLE_BASED ? 2 : 3)).isTrue();
          }
        });
  }

  @Test
  void alldifferentMatchesWideVariablesWithoutTheirValues() {
    // the matching check of Alldifferent and AlldifferentExcept listed every value of a var int
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          for (boolean except : new boolean[] {false, true}) {
            Store store = new Store();
            IntVar[] x = new IntVar[5];
            for (int i = 0; i < 3; i++) {
              x[i] = new IntVar(store, "x" + i, -536870909, 536870909);
            }
            x[3] = new IntVar(store, "x3", 1, 2);
            x[4] = new IntVar(store, "x4", 1, 2);
            IntVar[] y = {
              new IntVar(store, "y0", -536870909, 536870909), new IntVar(store, "y1", 1, 2)
            };
            IntVar[] all = {x[0], x[1], x[2], x[3], x[4], y[0], y[1]};
            store.impose(
                except ? new AlldifferentExcept(all, new IntervalDomain()) : new Alldifferent(all));
            // three variables over 1..2 have no matching
            assertThat(store.consistency()).isFalse();
          }
        });
  }

  @Test
  void knapsackDpGateCountsTheValuesOfEachQuantity() {
    // a layer costs (c + 1) cells per value of its quantity below c / weight, while the gate
    // counted (n + 1) * (c + 1); the first adaptive call also overflowed its work estimate
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          for (boolean adaptive : new boolean[] {false, true}) {
            Store store = new Store();
            int wide = adaptive ? -536870909 : 0;
            IntVar[] q = {
              new IntVar(store, "q0", wide, 536870909), new IntVar(store, "q1", wide, 536870909)
            };
            IntVar capacity = new IntVar(store, "capacity", -536870909, 536870909);
            IntVar profit = new IntVar(store, "profit", -536870909, 536870909);
            store.impose(
                new KnapsackDP(new int[] {2, 3}, new int[] {3, 4}, q, capacity, profit)
                    .adaptive(adaptive));
            assertThat(store.consistency()).isTrue();
            store.setLevel(store.level + 1);
            q[0].domain.in(store.level, q[0], 0, 66_666);
            q[1].domain.in(store.level, q[1], 0, 50_000);
            capacity.domain.in(store.level, capacity, 0, 200_000);
            assertThat(store.consistency()).isTrue();
            assertThat(q[0].max()).isEqualTo(66_666);
          }
        });
  }

  @Test
  void smallDenseDomainTakesSaturatedBoundsBelowItsWindow() {
    // x * 10 over x down to -536870909 has the lower bound Integer.MIN_VALUE (saturated), and
    // in(MIN_VALUE, 4040) on the small dense domain of z overflowed the offset from its minimum:
    // z lost 4000..4031 and with them x = 400..403
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -536870909, 404);
    IntVar z = new IntVar(store, "z", 4000, 4060);
    assertThat(z.domain).isInstanceOf(SmallDenseDomain.class);
    store.impose(new XmulCeqZ(x, 10, z));
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(400);
    assertThat(z.min()).isEqualTo(4000);
    assertThat(z.domain.isIntersecting(Integer.MIN_VALUE, 4000)).isTrue();
    assertThat(z.domain.nextValue(Integer.MAX_VALUE - 1)).isEqualTo(Integer.MAX_VALUE - 1);
    assertThat(z.domain.previousValue(Integer.MIN_VALUE)).isEqualTo(Integer.MIN_VALUE);

    // isIntersecting(MIN_VALUE, ...) said false, so a reified x * 1000 = 324000 was taken false
    // although x = 324 satisfies it
    store = new Store();
    IntVar y = new IntVar(store, "y");
    y.addDom(-536870909, -536870909);
    y.addDom(324, 324);
    y.addDom(405, 405);
    IntVar c = new IntVar(store, "c", 324000, 324000);
    BooleanVar b = new BooleanVar(store, "b");
    store.impose(new Reified(new XmulCeqZ(y, 1000, c), b));
    assertThat(store.consistency()).isTrue();
    assertThat(b.singleton()).isFalse();
    store.setLevel(store.level + 1);
    y.domain.in(store.level, y, 324, 324);
    assertThat(store.consistency()).isTrue();
    assertThat(b.value()).isEqualTo(1);
  }

  @Test
  void binpackingCardinalityRulesWithOnlyZeroWeightItems() {
    // the group rules of the cardinality reasoning divided their work limit by the number of
    // items of positive weight: with zero weights only (the surrogate dimension of two
    // bin_packing constraints over the same bins) consistency threw ArithmeticException
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 3);
    IntVar[] load = {
      new IntVar(store, "l1", 0, 4), new IntVar(store, "l2", 0, 4), new IntVar(store, "l3", 0, 4)
    };
    store.impose(
        new Binpacking(new IntVar[] {x}, load, new int[] {0}, 1).cardinalityReasoning(true));
    assertThat(store.consistency()).isTrue();
    assertThat(x.getSize()).isEqualTo(3);
    assertThat(load[0].max()).isEqualTo(0);
  }

  @Test
  void searchAfterSearchWithFailedRootFailsToo() {
    // a search whose root propagation failed removed only the level it set above the root, and
    // that cleared the store's failure: a second search on the store found no failing
    // propagation left and reported x = 1, y = 1 as a solution of x != y
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 1, 1);
    IntVar y = new IntVar(store, "y", 1, 1);
    IntVar z = new IntVar(store, "z", 0, 2);
    store.impose(new XneqY(x, y));
    IntVar[] vars = {x, y, z};
    for (int run = 0; run < 2; run++) {
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      assertThat(search.labeling(store, new InputOrderSelect<>(store, vars, new IndomainMin<>())))
          .isFalse();
      assertThat(store.level).isZero();
    }
  }

  @Test
  void returnSolutionGivesTheValuesOfTheSolution() {
    // returnSolution read solutions[variable][solution] instead of solutions[solution][variable]:
    // it gave the values of other solutions or threw ArrayIndexOutOfBoundsException, and without
    // recording it read a slot that was never written
    for (boolean record : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 1, 2);
      IntVar y = new IntVar(store, "y", 5, 7);
      IntVar[] vars = {x, y};
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.setAssignSolution(false);
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(record);
      assertThat(search.labeling(store, new InputOrderSelect<>(store, vars, new IndomainMin<>())))
          .isTrue();
      SimpleSolutionListener<IntVar> listener =
          (SimpleSolutionListener<IntVar>) search.getSolutionListener();
      assertThat(listener.solutionsNo()).isEqualTo(6);
      if (record) {
        assertThat(solutionValues(store, listener.returnSolution(1), vars)).containsExactly(1, 6);
      }
      // the last solution
      assertThat(solutionValues(store, listener.returnSolution(), vars)).containsExactly(2, 7);
    }
  }

  private static int[] solutionValues(Store store, PrimitiveConstraint[] solution, IntVar[] vars) {
    store.setLevel(store.level + 1);
    for (PrimitiveConstraint c : solution) {
      store.impose(c);
    }
    assertThat(store.consistency()).isTrue();
    int[] values = Arrays.stream(vars).mapToInt(IntVar::value).toArray();
    store.removeLevel(store.level);
    store.setLevel(store.level - 1);
    return values;
  }

  /**
   * ExtensionalConflictVa sought a support for every value of every variable at each execution,
   * which took about 20 s on two variables of a billion values each; a value that no forbidden
   * tuple holds is supported by any tuple of the other domains.
   */
  @Test
  void extensionalConflictOnWideDomainsChecksOnlyForbiddenValues() {
    int limit = 536870909;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -limit, limit);
    IntVar y = new IntVar(store, "y", -limit, limit);
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          store.impose(
              new ExtensionalConflictVa(new IntVar[] {x, y}, new int[][] {{0, 0}, {1, 2}}));
          assertThat(store.consistency()).isTrue();
          store.setLevel(1);
          x.domain.in(1, x, 0, 0);
          assertThat(store.consistency()).isTrue();
          assertThat(y.domain.contains(0)).isFalse();
          assertThat(y.getSize()).isEqualTo(2 * limit);
          store.removeLevel(1);
          store.setLevel(0);
          store.setLevel(1);
          y.domain.in(1, y, 2, 2);
          assertThat(store.consistency()).isTrue();
          assertThat(x.domain.contains(1)).isFalse();
          assertThat(x.getSize()).isEqualTo(2 * limit);
        });
  }

  /**
   * The diagram of ExtensionalSupportMdd built from a table holds a slot for every value of the
   * widest domain per tuple and variable, and that count wrapped past the int range into a
   * NegativeArraySizeException. A diagram larger than an array is now an IllegalArgumentException.
   */
  @Test
  void extensionalSupportMddOnTooWideDomainsIsAnArgumentError() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 10_000_000);
    IntVar y = new IntVar(store, "y", 0, 10_000_000);
    int[][] table = new int[200][];
    for (int i = 0; i < table.length; i++) {
      table[i] = new int[] {i, i + 1};
    }
    assertThatThrownBy(() -> new ExtensionalSupportMdd(new IntVar[] {x, y}, table))
        .isInstanceOf(IllegalArgumentException.class);
  }

  // DifferenceCycles.impose made new arrays for the active conditional arcs but kept their count,
  // so a second imposition with more than eight active arcs threw ArrayIndexOutOfBoundsException
  @Test
  void differenceCyclesSecondImpositionKeepsItsActiveArcs() {
    Store store = new Store();
    int n = 12;
    IntVar[] x = new IntVar[n];
    IntVar[] b = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 100);
      b[i] = new IntVar(store, "b" + i, 0, 1);
    }
    IntVar[] xs = new IntVar[n];
    IntVar[] ys = new IntVar[n];
    int[] c = new int[n];
    int[] v = new int[n];
    for (int i = 0; i < n; i++) {
      // b[i] = 1 -> x[i + 1] - x[i] <= -1: all of them make a cycle of weight -n
      xs[i] = x[(i + 1) % n];
      ys[i] = x[i];
      c[i] = -1;
      v[i] = 1;
    }
    DifferenceCycles d = new DifferenceCycles(xs, ys, c, b, v);
    store.impose(d);
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    for (int i = 0; i < n - 1; i++) {
      b[i].domain.in(1, b[i], 1, 1);
    }
    assertThat(store.consistency()).isTrue();
    store.setLevel(2);
    store.impose(d);
    assertThat(store.consistency()).isTrue();
    store.setLevel(3);
    b[n - 1].domain.in(3, b[n - 1], 1, 1);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(3);
    store.setLevel(2);
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);
    assertThat(store.consistency()).isTrue();
  }

  // NetworkFlow: a variable changed at one level without a consistency call there stays queued
  // when a level above it is removed, so that the network does not keep a capacity of a deeper
  // level
  @Test
  void networkFlowKeepsChangesQueuedBelowARemovedLevel() {
    Store store = new Store();
    IntVar[] f = networkFlowQueuedChanges(store);
    assertThat(store.consistency()).isTrue();
    // f4 = 1 at level 1, given up before any consistency
    store.setLevel(1);
    f[4].domain.in(1, f[4], 1, 1);
    store.removeLevel(1);
    store.setLevel(0);
    // f4 in 1..2 at level 1, no consistency; a level 2 opened and removed above it
    store.setLevel(1);
    f[4].domain.in(1, f[4], 1, 2);
    store.setLevel(2);
    store.removeLevel(2);
    store.setLevel(1);
    store.setLevel(2);
    f[4].domain.in(2, f[4], 2, 2);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);

    Store fresh = new Store();
    IntVar[] g = networkFlowQueuedChanges(fresh);
    int expected = noOfAllSolutions(fresh, g);
    assertThat(expected).isPositive();
    // the solution f = (0, 0, 3, 0, 3), cost 12, was lost
    assertThat(noOfAllSolutions(store, f)).isEqualTo(expected);
  }

  private static IntVar[] networkFlowQueuedChanges(Store store) {
    IntVar[] f = {
      new IntVar(store, "f0", 0, 3),
      new IntVar(store, "f1", 0, 3),
      new IntVar(store, "f2", 0, 3),
      new IntVar(store, "f3", 0, 0),
      new IntVar(store, "f4", 1, 3),
      new IntVar(store, "cost", -3, 12)
    };
    f[3].addDom(2, 2);
    NetworkBuilder net = new NetworkBuilder();
    Node[] n = {net.addNode("n0", 0), net.addNode("n1", 0), net.addNode("n2", 0)};
    net.addArc(n[1], n[0], 0, f[0]);
    net.addArc(n[2], n[0], 2, f[1]);
    net.addArc(n[0], n[1], 1, f[2]);
    net.addArc(n[2], n[0], 3, f[3]);
    net.addArc(n[1], n[0], 3, f[4]);
    net.setCostVariable(f[5]);
    store.impose(new NetworkFlow(net));
    return f;
  }

  // GlobalCardinality imposed again (LcgSolver.lend pattern) after its domains changed while it was
  // out of the store kept a value list of its former imposition and failed on a solution
  @Test
  void globalCardinalitySecondImpositionReadsTheCurrentDomains() {
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 1);
    x0.addDom(3, 3);
    IntVar x1 = new IntVar(store, "x1", 0, 2);
    GlobalCardinality g =
        new GlobalCardinality(
            new IntVar[] {x0, x1}, new int[] {0, 1}, new int[] {0, 0}, new int[] {0, 1});
    store.impose(g);
    assertThat(store.consistency()).isTrue();
    g.removeConstraint();
    x1.domain.inComplement(0, x1, 2);
    // imposed at level 2 over x0 = 1, x1 = 1: value 1 taken twice, a right failure
    store.setLevel(1);
    x0.domain.in(1, x0, 1, 1);
    store.setLevel(2);
    store.clearEntailed(g);
    g.impose(store);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);
    // imposed again over x0 = 3, x1 = 1, a solution
    store.setLevel(1);
    x0.domain.in(1, x0, 3, 3);
    store.setLevel(2);
    store.clearEntailed(g);
    g.impose(store);
    assertThat(store.consistency()).isTrue();
  }

  /**
   * EnergyPrecedence keeps the precedences its rule uses, picked when it is built by the smallest
   * durations, and holds only when they hold. Its copy built it again over the variables of the
   * copy: over narrower durations (the LCG explanation checker copies over the root domains and the
   * atoms of a reason) the precedences were dropped, and the copy accepted assignments that the
   * constraint rejects, which the checker reported as wrong explanations.
   */
  @Test
  void energyPrecedenceCopyOverNarrowerDurationsKeepsThePrecedences() {
    Store store = new Store();
    IntVar[] s = {new IntVar(store, "s0", 0, 5), new IntVar(store, "s1", 0, 5)};
    IntVar[] d = {new IntVar(store, "d0", 2, 3), new IntVar(store, "d1", 2, 3)};
    IntVar[] h = {new IntVar(store, "h0", 0, 0), new IntVar(store, "h1", 0, 0)};
    IntVar limit = new IntVar(store, "limit", 1, 1);
    IntVar end = new IntVar(store, "end", 0, 10);
    EnergyPrecedence rule =
        new EnergyPrecedence(s, d, h, limit, s, new IntVar[] {end, end}, new int[] {2, 2});
    assertThat(rule.toString()).contains("s0 + 2 <= end").contains("s1 + 2 <= end");
    // s0 + 2 <= end is broken, with the durations at 3
    int[] values = {4, 0, 3, 3, 0, 0, 1, 5};
    IntVar[] vars = {s[0], s[1], d[0], d[1], h[0], h[1], limit, end};
    Store other = new Store();
    Map<Var, Var> copies = new HashMap<>();
    for (int k = 0; k < vars.length; k++) {
      copies.put(vars[k], new IntVar(other, vars[k].id(), values[k], values[k]));
    }
    VarMap map =
        new VarMap() {
          @Override
          public Store target() {
            return other;
          }

          @Override
          @SuppressWarnings("unchecked")
          public <V extends Var> V get(V v) {
            return (V) copies.get(v);
          }
        };
    EnergyPrecedence copy = rule.copy(map);
    assertThat(copy.toString()).contains("s0 + 2 <= end").contains("s1 + 2 <= end");
    other.impose(copy);
    assertThat(other.consistency()).isFalse();
  }

  /**
   * A cost network bound whose first propagation is under a decision: the reparametrisation took
   * the values the decision removed as absent, and the contributions evaluated then were not
   * evaluated again when the decision was undone, so the bound stayed at 5 instead of 0.
   */
  @Test
  void costNetworkBoundFirstPropagatedUnderADecisionHoldsAfterTheBacktrack() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar z = new IntVar(store, "z", 0, 10);
    CostNetwork network = new CostNetwork(new int[][] {{0, 1}, {0, 1}});
    network.addUnary(0, 0, 0);
    network.addUnary(0, 1, 5);
    store.impose(new CostNetworkBound(z, false, new IntVar[] {x, y}, network));
    // the first propagation under x = 1, then back to the root
    store.setLevel(1);
    x.domain.in(1, x, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isEqualTo(5);
    store.removeLevel(1);
    store.setLevel(0);
    // x = 0 costs nothing: no decision on y may raise the bound
    store.setLevel(1);
    y.domain.in(1, y, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isZero();
    store.removeLevel(1);
    store.setLevel(0);
    store.setLevel(1);
    x.domain.in(1, x, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isZero();
  }

  /**
   * The same over a variable spanning more than 64 values, whose LazyBitSetDomain is changed in
   * place and has no previous domain: the reparametrisation took x as pruned by x >= 50 for its
   * root domain, made x < 50 forbidden for good and failed x = 0 after the backtrack.
   */
  @Test
  void costNetworkBoundFirstPropagatedUnderADecisionReadsTheRootOfADomainChangedInPlace() {
    Store store = new Store();
    int[] values = IntStream.rangeClosed(0, 100).toArray();
    IntVar x = new IntVar(store, "x", 0, 100);
    IntVar z = new IntVar(store, "z", 0, 1000);
    CostNetwork network = new CostNetwork(new int[][] {values});
    for (int a = 0; a < values.length; a++) {
      network.addUnary(0, a, a);
    }
    store.impose(new CostNetworkBound(z, false, new IntVar[] {x}, network));
    store.setLevel(1);
    x.domain.inMin(1, x, 50);
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isEqualTo(50);
    store.removeLevel(1);
    store.setLevel(0);
    store.setLevel(1);
    x.domain.in(1, x, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(z.min()).isZero();
  }

  /**
   * A conjunction sum first propagated under the decisions that make its term hold, then
   * backtracked to the level of the decisions: the store owes it a first run there, but it did not
   * queue its variables again, so the term the removed level had activated stayed inactive and the
   * sum kept its lower bound 0 instead of 2.
   */
  @Test
  void conjunctionSumFirstPropagatedAboveItsDecisionsKeepsTheirTermAfterTheBacktrack() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar s = new IntVar(store, "s", 0, 5);
    store.impose(
        new ConjunctionSum(
            new IntVar[][] {{x, y}},
            new int[][] {{1, 1}},
            new boolean[][] {{true, true}},
            new int[] {2},
            s));
    store.setLevel(1);
    x.domain.in(1, x, 1, 1);
    y.domain.in(1, y, 1, 1);
    store.setLevel(2);
    assertThat(store.consistency()).isTrue();
    assertThat(s.min()).isEqualTo(2);
    store.removeLevel(2);
    store.setLevel(1);
    assertThat(store.consistency()).isTrue();
    assertThat(s.min()).isEqualTo(2);
  }

  /**
   * A network flow imposed at the root and first propagated under two levels of decisions: the
   * first try fails in another constraint before the network runs, and the removal of that level
   * dropped the level of the changes still queued for it. The run that followed took the change of
   * level 1 as one of level 2, so the arcs it modified were not restored below level 1 and the root
   * lost solutions.
   */
  @Test
  void networkFlowKeepsTheLevelOfChangesQueuedBeforeAFailureAboveThem() {
    Store store = new Store();
    IntVar[] x = softGccAfterFailureModel(store);
    IntVar p = (IntVar) store.findVariable("p");
    IntVar q = (IntVar) store.findVariable("q");
    store.setLevel(1);
    x[4].domain.inComplement(1, x[4], 0);
    x[0].domain.in(1, x[0], 2, 2);
    store.setLevel(2);
    store.setLevel(3);
    p.domain.in(3, p, 0, 0);
    q.domain.in(3, q, 0, 0);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(3);
    store.setLevel(2);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);

    Store fresh = new Store();
    IntVar[] y = softGccAfterFailureModel(fresh);
    assertThat(countSolutions(store, x, new Random(1)))
        .isEqualTo(countSolutions(fresh, y, new Random(1)))
        .isEqualTo(107);
  }

  private static IntVar[] softGccAfterFailureModel(Store store) {
    int[][] d = {
      {0, 1, 2}, {0, 2}, {1, 2, 3}, {0, 1, 2, 3}, {0, 1, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 3, 4, 6}
    };
    IntVar[] x = new IntVar[d.length];
    // a constraint that runs before the network and fails at level 3
    store.impose(new XneqY(new IntVar(store, "p", 0, 1), new IntVar(store, "q", 0, 1)));
    for (int i = 0; i < d.length; i++) {
      IntervalDomain dom = new IntervalDomain();
      for (int v : d[i]) {
        dom.unionAdapt(v, v);
      }
      x[i] = new IntVar(store, "x" + i, dom);
    }
    store.imposeDecomposition(
        new SoftGCC(
            new IntVar[] {x[0], x[1], x[2]},
            new IntVar[] {x[3], x[4]},
            new int[] {2, 3},
            new IntVar[] {x[5], x[6]},
            x[7],
            ViolationMeasure.VALUE_BASED));
    return x;
  }

  @Test
  void arithmeticFlowKeepsTheConstantTermOfAnEquation() {
    // x + y - z + 2 = 0: the network gave its equation node the balance of - 2 and its source the
    // balance of - 2, so the flow had no solution
    Store store = new Store();
    IntVar[] x = arithmeticWithConstantModel(store, false);
    int expected = bruteForce(x, t -> t[0] + t[1] - t[2] + 2 == 0).size();
    assertThat(expected).isEqualTo(10);
    assertThat(countSolutions(store, x, new Random(1))).isEqualTo(expected);
  }

  private static IntVar[] arithmeticWithConstantModel(Store store, boolean primitive) {
    IntVar[] x = {
      new IntVar(store, "x", 0, 3), new IntVar(store, "y", 0, 3), new IntVar(store, "z", 0, 5)
    };
    Arithmetic arithmetic = new Arithmetic();
    arithmetic.addEquation(x, new int[] {1, 1, -1}, 2);
    if (primitive) {
      arithmetic.primitiveDecomposition(store).forEach(store::impose);
    } else {
      store.imposeDecomposition(arithmetic);
    }
    return x;
  }

  @Test
  void arithmeticPrimitiveDecompositionKeepsTheConstantTermOfAnEquation() {
    // the rows took the constant term for the weight of a variable without a store (an exception)
    Store store = new Store();
    IntVar[] x = arithmeticWithConstantModel(store, true);
    int expected = bruteForce(x, t -> t[0] + t[1] - t[2] + 2 == 0).size();
    assertThat(expected).isEqualTo(10);
    assertThat(countSolutions(store, x, new Random(1))).isEqualTo(expected);
  }

  @Test
  void restartNogoodsKeepTheFixedVariablesOfAFailedFirstRun() {
    // x and z fixed at level 1, y at level 2: the first propagation (at level 2) failed on y and
    // dropped the entries of x and z, so back at level 1 the nogood x = 1 and z = 0 held unseen
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar z = new IntVar(store, "z", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar w = new IntVar(store, "w", 0, 1);
    RestartNoGoods nogoods = new RestartNoGoods(store, 10, 3);
    store.impose(nogoods);
    nogoods.add(new IntVar[] {x, z}, new int[] {1, 0}, 2);
    nogoods.add(new IntVar[] {y, w}, new int[] {1, 1}, 2);
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    x.domain.in(1, x, 1, 1);
    z.domain.in(1, z, 0, 0);
    w.domain.in(1, w, 1, 1);
    store.setLevel(2);
    y.domain.in(2, y, 1, 1);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(2);
    store.setLevel(1);
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void networkFlowImposedAgainLowerTakesTheDomainsThere() {
    // imposed at level 1 after x2 = 1 and x3 <= 1 there, first run (failing) at level 2: removing
    // level 2 set the arcs back to the domains of level 1, and the same object imposed again at the
    // root kept those capacities, so the root failed although x = (0, 0, 2, 0, 4), the only
    // solution, is one
    Store store = new Store();
    IntVar[] x = {
      new IntVar(store, "x0", 0, 3),
      new IntVar(store, "x1", 0, 3),
      new IntVar(store, "x2", 1, 2),
      new IntVar(store, "x3", 0, 2),
      new IntVar(store, "cost", 0, 14)
    };
    NetworkBuilder net = new NetworkBuilder();
    Node[] sources = {net.addNode("s0", 0), net.addNode("s1", 2)};
    Node[] sinks = {net.addNode("t0", -2), net.addNode("t1", 0)};
    int[] weight = {0, 1, 2, 0};
    for (int k = 0; k < 4; k++) {
      net.addArc(sources[k / 2], sinks[k % 2], weight[k], x[k]);
    }
    net.setCostVariable(x[4]);
    NetworkFlow flow = net.build();
    store.setLevel(1);
    x[2].domain.in(1, x[2], 1, 1);
    x[3].domain.in(1, x[3], 0, 1);
    store.impose(flow);
    store.setLevel(2);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);
    store.impose(flow);
    assertThat(store.consistency()).isTrue();
    assertThat(countSolutions(store, x, new Random(1))).isEqualTo(1);
  }

  @Test
  void mddSupportSearchImposedAgainLowerSizesItsArraysForTheNewGraph() {
    // first imposed at level 2 with x = 0 (a graph of one value), imposed again at the root (a
    // graph of three values): the support search kept the arrays of the first graph and threw
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1, 3);
    x.domain.inComplement(0, x, 1);
    x.domain.inComplement(0, x, 2);
    ExtensionalSupportMdd mdd =
        new ExtensionalSupportMdd(new IntVar[] {x}, new int[][] {{3}, {2}, {0}, {-1}});
    mdd.setPropagation(ExtensionalSupportMdd.Propagation.SUPPORT_SEARCH);
    store.setLevel(1);
    store.setLevel(2);
    x.domain.in(2, x, 0, 0);
    store.impose(mdd);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);
    store.impose(mdd);
    assertThat(store.consistency()).isTrue();
    assertThat(countSolutions(store, new IntVar[] {x}, new Random(1))).isEqualTo(3);
  }

  /** Objects of shapes ids s (a range) at (x[2i], x[2i + 1]) that must not overlap. */
  private static Geost geostOfUnitObjects(Store store, IntVar[] x, IntVar[] s, List<Shape> shapes) {
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < s.length; i++) {
      objects.add(
          new GeostObject(
              i,
              new IntVar[] {x[2 * i], x[2 * i + 1]},
              s[i],
              new IntVar(store, "t" + i, 0, 0),
              new IntVar(store, "d" + i, 1, 1),
              new IntVar(store, "e" + i, 1, 1)));
    }
    return new Geost(objects, List.of(new NonOverlapping(objects, new int[] {0, 1})), shapes);
  }

  @Test
  void geostImposedAgainLowerForgetsTheVariablesGroundedAboveItsFirstImposition() {
    // imposed at level 1, where object 1 is fixed at (0, 0), propagated at level 3, removed with
    // level 1 and imposed again at the root: object 1 still counted its variables as grounded and
    // was taken as fixed, which lost the solutions with a1 = 1 (8 by brute force)
    Store store = new Store();
    List<Shape> shapes = List.of(new Shape(0, new int[] {0, 0}, new int[] {1, 2}));
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < 4; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    IntVar[] s = {new IntVar(store, "s0", 0, 0), new IntVar(store, "s1", 0, 0)};
    Geost geost = geostOfUnitObjects(store, x, s, shapes);
    store.setLevel(1);
    x[3].domain.in(1, x[3], 0, 0);
    x[2].domain.in(1, x[2], 0, 0);
    store.impose(geost);
    store.setLevel(3);
    assertThat(store.consistency()).isTrue();
    for (int level = 3; level > 0; level--) {
      store.removeLevel(level);
      store.setLevel(level - 1);
    }
    store.impose(geost);
    assertThat(store.consistency()).isTrue();
    assertThat(countSolutions(store, x, new Random(1))).isEqualTo(8);
  }

  @Test
  void geostImposedAgainLowerBuildsFramesForShapesOpenThere() {
    // imposed at level 1, where the shape of object 1 is fixed, and again at the root, where it is
    // open: the non-overlapping constraint kept the frame of a fixed shape made at level 1 for
    // object 1, which lost solutions (20 by brute force)
    Store store = new Store();
    List<Shape> shapes =
        List.of(
            new Shape(0, new int[] {0, 0}, new int[] {1, 2}),
            new Shape(1, new int[] {0, 0}, new int[] {2, 1}));
    IntVar[] x = new IntVar[6];
    for (int i = 0; i < 6; i++) {
      x[i] = new IntVar(store, "x" + i, 0, i == 3 ? 2 : 1);
    }
    IntVar[] s = {
      new IntVar(store, "s0", 0, 0), new IntVar(store, "s1", 0, 1), new IntVar(store, "s2", 0, 0)
    };
    Geost geost = geostOfUnitObjects(store, x, s, shapes);
    store.setLevel(1);
    s[1].domain.in(1, s[1], 0, 0);
    store.impose(geost);
    store.setLevel(2);
    x[4].domain.in(2, x[4], 0, 0);
    store.setLevel(3);
    assertThat(store.consistency()).isTrue();
    for (int level = 3; level > 0; level--) {
      store.removeLevel(level);
      store.setLevel(level - 1);
    }
    store.impose(geost);
    assertThat(store.consistency()).isTrue();
    IntVar[] all = Arrays.copyOf(x, 7);
    all[6] = s[1];
    assertThat(countSolutions(store, all, new Random(1))).isEqualTo(20);
  }

  @Test
  void hybridTableImposedAgainLowerExpandsForTheDomainsThere() {
    // y <= x as one tuple with a restriction between columns: imposed at level 1, where x is 0, the
    // table replaced its tuples by their expansion for x = 0, and imposed again at the root it kept
    // that expansion and lost the solutions with x > 0 (10 by brute force)
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x", 0, 3), new IntVar(store, "y", 0, 3)};
    HybridTable table =
        new HybridTable(
            x,
            new Restriction[][] {
              {Restriction.any(), Restriction.column(Restriction.Relation.LE, 0)}
            });
    store.setLevel(1);
    x[0].domain.in(1, x[0], 0, 0);
    store.impose(table);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(1);
    store.setLevel(0);
    store.impose(table);
    assertThat(store.consistency()).isTrue();
    assertThat(countSolutions(store, x, new Random(1))).isEqualTo(10);
  }

  @Test
  void hybridTableImposedAgainLowerKeepsTheTuplesThatStayBetweenColumns() {
    // y <= x - 10, x <= y - 10, (5, 5) and (6, 6): imposed at level 1, where x is 20..21, the first
    // tuple is expanded and the second stays between columns at position 2; imposed again at the
    // root, where x has too many values to expand, the third tuple is at position 2 and the table
    // must not take it for one between columns
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x", 0, 69), new IntVar(store, "y", 0, 69)};
    HybridTable table =
        new HybridTable(
            x,
            new Restriction[][] {
              {Restriction.any(), Restriction.column(Restriction.Relation.LE, 0, -10)},
              {Restriction.column(Restriction.Relation.LE, 1, -10), Restriction.any()},
              {Restriction.eq(5), Restriction.eq(5)},
              {Restriction.eq(6), Restriction.eq(6)}
            });
    store.setLevel(1);
    x[0].domain.in(1, x[0], 20, 21);
    store.impose(table);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(1);
    store.setLevel(0);
    store.impose(table);
    assertThat(store.consistency()).isTrue();
    int expected = 0;
    for (int a = 0; a < 70; a++) {
      for (int b = 0; b < 70; b++) {
        expected += b <= a - 10 || a <= b - 10 || (a == b && (a == 5 || a == 6)) ? 1 : 0;
      }
    }
    assertThat(countSolutions(store, x, new Random(1))).isEqualTo(expected);
  }

  @Test
  void constraintImposedAgainGetsItsFirstRunAfterAFailureAbove() {
    // count(2, [x0, x1]) = c, imposed and run at level 1, then imposed again at the root after
    // level
    // 1 was removed. A failure at level 3 dropped the queue before the count ran; removing level 3
    // must owe it its first run, but its first call still read as undone from the first imposition,
    // so it was not owed and x0 = 1, x1 = 3, c = 2 was accepted
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 3);
    IntVar x1 = new IntVar(store, "x1", 0, 3);
    IntVar c = new IntVar(store, "c", 1, 2);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar z = new IntVar(store, "z", 0, 1);
    Count count = new Count(new IntVar[] {x0, x1}, c, 2);
    store.setLevel(1);
    c.domain.in(1, c, 1, 1);
    store.impose(count);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(1);
    store.setLevel(0);
    store.impose(new XneqY(y, z));
    store.impose(count);
    store.setLevel(1);
    x1.domain.in(1, x1, 3, 3);
    c.domain.in(1, c, 2, 2);
    store.setLevel(2);
    x0.domain.in(2, x0, 1, 1);
    store.setLevel(3);
    y.domain.in(3, y, 1, 1);
    z.domain.in(3, z, 1, 1);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(3);
    store.setLevel(2);
    assertThat(store.consistency()).isFalse();
  }

  // A constraint removed at the root, the root narrowed while it was detached, and the same object
  // imposed again at the given level: its solutions must be those of a fresh copy over the domains
  private static void assertReimposedAsFresh(
      int level, int[][] doms, Function<IntVar[], Constraint> make, Consumer<IntVar[]> narrow) {
    Store store = new Store();
    IntVar[] v = new IntVar[doms.length];
    for (int i = 0; i < v.length; i++) {
      v[i] = new IntVar(store, "v" + i, doms[i][0], doms[i][1]);
    }
    Constraint c = make.apply(v);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    c.removeConstraint();
    narrow.accept(v);
    assertThat(store.consistency()).isTrue();
    Store fresh = new Store();
    IntVar[] w = new IntVar[v.length];
    for (int i = 0; i < v.length; i++) {
      w[i] = new IntVar(fresh, "w" + i, v[i].dom().cloneLight());
    }
    fresh.impose(make.apply(w));
    if (level > 0) {
      store.setLevel(level);
    }
    store.impose(c);
    // the first call at the level of the imposition, as search makes it when the level is not
    // raised before consistency
    int found = store.consistency() ? countAllSolutions(store, v) : 0;
    assertThat(found).isEqualTo(countAllSolutions(fresh, w));
  }

  private static int countAllSolutions(Store store, IntVar[] v) {
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setAssignSolution(false);
    search.getSolutionListener().searchAll(true);
    search.labeling(store, new SimpleSelect<>(v, null, new IndomainMin<>()));
    return search.getSolutionListener().solutionsNo();
  }

  // ArcTimes checked every node only at its first consistency call, also when imposed again after
  // a removal at the root, so a lag violated by fixings made while it was detached went unnoticed
  @Test
  void arcTimesImposedAgainChecksEveryNode() {
    long none = ArcTimes.NO_LAG;
    assertReimposedAsFresh(
        0,
        new int[][] {{1, 2}, {1, 2}, {0, 4}, {0, 4}},
        v ->
            new ArcTimes(
                new IntVar[] {v[0], v[1]},
                1,
                new IntVar[] {v[2], v[3]},
                new long[][] {{none, 2}, null}),
        v -> {
          v[0].domain.in(0, v[0], 2, 2);
          v[2].domain.in(0, v[2], 3, 3);
          v[3].domain.in(0, v[3], 3, 3);
        });
  }

  // Routes set up its paths and the demands of its nodes only at its first consistency call, while
  // impose made a fresh path state, so the same object imposed again after a removal at the root
  // started from no paths and missed arcs fixed while it was detached
  @Test
  void routesImposedAgainBuildsItsPaths() {
    int[][] doms = new int[7][];
    Arrays.fill(doms, new int[] {0, 1});
    for (int level = 0; level < 2; level++) {
      assertReimposedAsFresh(
          level,
          doms,
          v -> new Routes(new int[] {0, 0, 1, 1, 2, 2, 2}, new int[] {1, 2, 1, 2, 0, 1, 2}, v),
          v -> {
            v[2].domain.in(0, v[2], 0, 0);
            v[3].domain.in(0, v[3], 0, 0);
          });
    }
  }

  // Assignment scanned the domains in full only at its first consistency call, so the same object
  // imposed again after a removal at the root missed x1 = 1 and d1 = 0 fixed while it was detached
  @Test
  void assignmentImposedAgainScansItsDomains() {
    for (int level = 0; level < 2; level++) {
      assertReimposedAsFresh(
          level,
          new int[][] {{0, 1}, {0, 1}, {0, 1}, {0, 1}},
          v -> new Assignment(new IntVar[] {v[0], v[1]}, new IntVar[] {v[2], v[3]}),
          v -> {
            v[1].domain.in(0, v[1], 1, 1);
            v[2].domain.in(0, v[2], 1, 1);
            v[3].domain.in(0, v[3], 0, 0);
          });
    }
  }

  // DiffnK skipped the boxes fixed below the current level once it had pruned, also when the same
  // object was imposed again after a removal at the root, so two boxes fixed to overlap while it
  // was detached were never checked
  @Test
  void diffnKImposedAgainChecksTheFixedBoxes() {
    for (boolean strict : new boolean[] {true, false}) {
      assertReimposedAsFresh(
          1,
          new int[][] {{0, 2}, {2, 2}, {0, 2}, {2, 2}},
          v -> new DiffnK(new IntVar[][] {{v[0]}, {v[2]}}, new IntVar[][] {{v[1]}, {v[3]}}, strict),
          v -> {
            v[0].domain.in(0, v[0], 0, 0);
            v[2].domain.in(0, v[2], 1, 1);
          });
    }
  }

  // CostNetworkBound evaluated every contribution only at its first consistency call and then only
  // the variables it was told about, so the same object imposed again after a removal at the root
  // kept the cost of x0 = 1, fixed while it was detached, at its value before
  @Test
  void costNetworkBoundImposedAgainEvaluatesAllContributions() {
    for (int level = 0; level < 2; level++) {
      assertReimposedAsFresh(
          level,
          new int[][] {{0, 1}, {0, 1}, {0, 20}},
          v -> {
            CostNetwork network = new CostNetwork(new int[][] {{0, 1}, {0, 1}});
            network.addUnary(0, 1, 5);
            network.addUnary(1, 1, 3);
            return new CostNetworkBound(v[2], false, new IntVar[] {v[0], v[1]}, network);
          },
          v -> v[0].domain.in(0, v[0], 1, 1));
    }
  }

  // A search constraint removed from a variable and put on it again was not attached: the removed
  // one stayed in the variable's list past the constraints to evaluate and counted as attached, so
  // x = 2 was accepted with y = 2 under x != y (at the same level and after a backtrack)
  @Test
  void searchConstraintPutAgainAfterItsRemovalIsWokenByTheVariable() {
    List<Supplier<IntDomain>> domains =
        List.of(
            () -> new IntervalDomain(0, 3),
            () -> new SmallDenseDomain(0, 3),
            () -> new LazyBitSetDomain(0, 3));
    for (Supplier<IntDomain> domain : domains) {
      for (boolean backtrack : new boolean[] {false, true}) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", domain.get());
        IntVar y = new IntVar(store, "y", 2, 2);
        XneqY c = new XneqY(x, y);
        store.setLevel(1);
        if (backtrack) {
          x.domain.in(1, x, 1, 3);
          store.setLevel(2);
          x.domain.in(2, x, 2, 3);
          x.putSearchConstraint(c);
          store.removeLevel(2);
          store.setLevel(1);
        } else {
          x.putSearchConstraint(c);
          x.removeConstraint(c);
        }
        x.putSearchConstraint(c);
        x.domain.in(1, x, 2, 2);
        assertThat(store.consistency()).as(x.domain.getClass() + " " + backtrack).isFalse();
      }
    }
  }

  // Var.removeConstraint of a search constraint above the level of the variable's domain installed
  // a domain without it and then removed the model constraint from the old domain, which installed
  // another domain over the first one, so the search constraint stayed attached and pruned x
  @Test
  void searchConstraintRemovedAboveTheDomainLevelIsDetached() {
    for (Supplier<IntDomain> domain :
        List.<Supplier<IntDomain>>of(
            () -> new IntervalDomain(0, 3), () -> new SmallDenseDomain(0, 3))) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", domain.get());
      IntVar y = new IntVar(store, "y", 2, 2);
      XneqY c = new XneqY(x, y);
      store.setLevel(1);
      x.putSearchConstraint(c);
      store.setLevel(2);
      x.removeConstraint(c);
      x.domain.in(2, x, 1, 3);
      assertThat(store.consistency()).isTrue();
      assertThat(x.domain.contains(2)).as(x.domain.getClass().toString()).isTrue();
      store.removeLevel(2);
      store.setLevel(1);
      x.domain.in(1, x, 1, 3);
      assertThat(store.consistency()).isTrue();
      assertThat(x.domain.contains(2)).isFalse();
    }
  }

  // A search constraint put on a domain of a deeper level that shared its list with the domain
  // below grew that list in place, and a removal then swapped the new constraint into the part the
  // domain below evaluates: after the backtrack x != y was detached and x = y = 2 accepted
  @Test
  void searchConstraintsOfTheLevelBelowSurviveAPutAndARemovalAbove() {
    for (Supplier<IntDomain> domain :
        List.<Supplier<IntDomain>>of(
            () -> new IntervalDomain(0, 3), () -> new SmallDenseDomain(0, 3))) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", domain.get());
      IntVar y = new IntVar(store, "y", 2, 2);
      IntVar z = new IntVar(store, "z", -5, -5);
      XneqY first = new XneqY(x, y);
      XneqY second = new XneqY(x, z);
      store.setLevel(1);
      x.putSearchConstraint(first);
      store.setLevel(2);
      x.domain.in(2, x, 0, 2);
      x.putSearchConstraint(second);
      x.removeConstraint(first);
      store.removeLevel(2);
      store.setLevel(1);
      x.domain.in(1, x, 2, 2);
      assertThat(store.consistency()).as(x.domain.getClass().toString()).isFalse();
    }
  }

  /**
   * A constraint imposed at the root whose first call ran at a level above it is owed that call
   * again once the level is removed; removed from the store afterwards, it was still called by the
   * next propagation at the root, so that it pruned there after its removal (the reduced cost of a
   * pricing problem of the decomposition bound kept the best cost of an earlier block and failed
   * the next block).
   */
  @Test
  public void aConstraintRemovedAtTheRootIsNotCalledForItsOwedFirstRun() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar y = new IntVar(store, "y", 0, 5);
    XltY c = new XltY(x, y);
    store.impose(c);
    store.setLevel(1);
    assertThat(store.consistency()).isTrue();
    assertThat(x.max()).isEqualTo(4);
    store.removeLevel(1);
    store.setLevel(0);
    c.removeConstraint();
    assertThat(store.consistency()).isTrue();
    assertThat(x.max()).as("a removed constraint prunes nothing").isEqualTo(5);
    assertThat(y.min()).as("a removed constraint prunes nothing").isEqualTo(0);
  }

  /**
   * Limited discrepancy search with limit k explores the leaves reached with at most k right
   * branches: it took a right branch only while fewer than k - 1 were on the path, so that lds(1)
   * was a search without discrepancies and lds(0) the same.
   */
  @Test
  public void ldsAllowsAsManyDiscrepanciesAsItsLimit() {
    for (int k = 0; k <= 5; k++) {
      int expected = 0;
      for (int a = 0; a < 3; a++) {
        for (int b = 0; b < 3; b++) {
          for (int c = 0; c < 3; c++) {
            if (a + b + c <= k) {
              expected++;
            }
          }
        }
      }
      org.jacop.search.Lds<IntVar> lds = new org.jacop.search.Lds<>(k);
      for (int run = 0; run < 2; run++) {
        Store store = new Store();
        IntVar[] x = new IntVar[3];
        for (int i = 0; i < 3; i++) {
          x[i] = new IntVar(store, "x" + i, 0, 2);
        }
        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);
        search.setExitChildListener(lds);
        search.getSolutionListener().searchAll(true);
        search.setAssignSolution(false);
        search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));
        assertThat(search.getSolutionListener().solutionsNo())
            .as("lds(%d), run %d", k, run)
            .isEqualTo(expected);
      }
    }
  }

  /**
   * AmongSeq asked to explain a failure in a state that holds finds no negative cycle and leaves
   * the failure to the generic reason, without printing a debug line to the error stream.
   */
  @Test
  public void amongSeqExplainsNoCycleSilently() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    AmongSeq c = new AmongSeq(x, new IntervalDomain(1, 1), 2, 0, 1);
    AtomicTrail trail = new AtomicTrail(store);
    store.impose(c);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    x[0].domain.in(store.level, x[0], 1, 1);
    assertThat(store.consistency()).isTrue();
    java.io.PrintStream err = System.err;
    java.io.ByteArrayOutputStream captured = new java.io.ByteArrayOutputStream();
    System.setErr(new java.io.PrintStream(captured, true, java.nio.charset.StandardCharsets.UTF_8));
    try {
      assertThat(c.explainFailure(trail, new EntryList())).isFalse();
    } finally {
      System.setErr(err);
    }
    assertThat(captured.toString(java.nio.charset.StandardCharsets.UTF_8)).isEmpty();
  }

  /**
   * Credit search gives each child half of its node's credits and searches below a node with one
   * credit with at most the given number of backtracks: on three 0/1 variables and every leaf a
   * solution, 5 credits and no backtrack visit 000, 001, 010, 100 and 110, 8 credits every leaf,
   * and 1 credit with one backtrack 000 and 001, with a choice on the value as with a choice by a
   * constraint. The depth counter went out of step (a right child that fails and every solution
   * leaf were not taken back) and moved the credits of a right child up before it was explored, so
   * 3 to 9 credits all visited the same 4 leaves.
   */
  @Test
  public void creditSearchSplitsItsCreditsOverTheTree() {
    for (boolean split : new boolean[] {false, true}) {
      assertThat(creditSearchLeaves(5, 0, split))
          .containsExactly("000", "001", "010", "100", "110");
      assertThat(creditSearchLeaves(8, 0, split)).hasSize(8);
      assertThat(creditSearchLeaves(1, 1, split)).containsExactly("000", "001");
      assertThat(creditSearchLeaves(1, 0, split)).containsExactly("000");
    }
  }

  private static List<String> creditSearchLeaves(int credits, int backtracks, boolean split) {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    CreditCalculator<IntVar> credit = new CreditCalculator<>(credits, backtracks, 1000);
    search.setConsistencyListener(credit);
    search.setExitChildListener(credit);
    search.setTimeOutListener(credit);
    List<String> leaves = new ArrayList<>();
    search.setSolutionListener(
        new SimpleSolutionListener<IntVar>() {
          @Override
          public boolean executeAfterSolution(Search<IntVar> s, SelectChoicePoint<IntVar> select) {
            StringBuilder leaf = new StringBuilder();
            for (IntVar v : x) {
              leaf.append(v.value());
            }
            leaves.add(leaf.toString());
            return super.executeAfterSolution(s, select);
          }
        });
    search.getSolutionListener().searchAll(true);
    search.setAssignSolution(false);
    SelectChoicePoint<IntVar> select =
        split
            ? new SplitSelect<>(x, null, new IndomainMin<>())
            : new SimpleSelect<>(x, null, new IndomainMin<>());
    search.labeling(store, select);
    return leaves;
  }

  /**
   * An Lds with a child exit listener tells the child about every right child it leaves: a child
   * Lds(1) below an Lds(5) took back none of its discrepancies, so after the first one it cut every
   * later right branch and the search found 2 solutions instead of the 4 of Lds(1).
   */
  @Test
  public void ldsPassesRightChildrenToItsChildListener() {
    for (boolean split : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar[] x = new IntVar[3];
      for (int i = 0; i < 3; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 2);
      }
      org.jacop.search.Lds<IntVar> outer = new org.jacop.search.Lds<>(5);
      outer.setChildrenListeners(new org.jacop.search.Lds<IntVar>(1));
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.setExitChildListener(outer);
      search.getSolutionListener().searchAll(true);
      search.setAssignSolution(false);
      search.labeling(
          store,
          split
              ? new SplitSelect<>(x, null, new IndomainMin<>())
              : new SimpleSelect<>(x, null, new IndomainMin<>()));
      assertThat(search.getSolutionListener().solutionsNo()).as("split %s", split).isEqualTo(4);
    }
  }

  /**
   * A TraceGenerator keeps the exit child listener of the search it traces as its child and tells
   * it about right children too: an Lds(1) below it took back no discrepancy and the search found 2
   * of the 4 solutions with at most one discrepancy.
   */
  @Test
  public void traceGeneratorPassesRightChildrenToTheListenerItWraps() throws java.io.IOException {
    java.nio.file.Path dir = java.nio.file.Files.createTempDirectory("trace");
    try {
      Store store = new Store();
      IntVar[] x = new IntVar[3];
      for (int i = 0; i < 3; i++) {
        x[i] = new IntVar(store, "x" + i, 0, 2);
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.setExitChildListener(new org.jacop.search.Lds<IntVar>(1));
      search.getSolutionListener().searchAll(true);
      search.setAssignSolution(false);
      org.jacop.search.TraceGenerator<IntVar> trace =
          new org.jacop.search.TraceGenerator<>(
              search,
              new SimpleSelect<>(x, null, new IndomainMin<>()),
              x,
              dir.resolve("tree.xml").toString(),
              dir.resolve("vis.xml").toString());
      search.labeling(store, trace);
      assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(4);
    } finally {
      try (Stream<java.nio.file.Path> files = java.nio.file.Files.list(dir)) {
        for (java.nio.file.Path f : files.toList()) {
          java.nio.file.Files.delete(f);
        }
      }
      java.nio.file.Files.delete(dir);
    }
  }

  // A priority search below a priority search took the cost of a solution as its bound only when
  // its linking search counted solutions, which it never does: the solutions are reported by the
  // enclosing priority search. So the inner searches went on with the old bound and the search
  // ended on cost 1 after finding cost 0.
  @SuppressWarnings("unchecked")
  @Test
  void nestedPrioritySearchKeepsTheCostBound() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 1);
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar c = new IntVar(store, "c", 0, 1);
    IntVar cost = new IntVar(store, "cost", 0, 3);
    store.impose(new LinearInt(new IntVar[] {c, b, cost}, new int[] {1, 1, -1}, "==", 0));
    DepthFirstSearch<IntVar> ab = new DepthFirstSearch<>();
    ab.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {a, b}, null, new IndomainMax<>()));
    PrioritySearch<IntVar> inner =
        new PrioritySearch<>(new IntVar[] {a}, null, new DepthFirstSearch[] {ab});
    DepthFirstSearch<IntVar> sc = new DepthFirstSearch<>();
    sc.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {c}, null, new IndomainMin<>()));
    DepthFirstSearch<IntVar> so = new DepthFirstSearch<>();
    so.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {cost}, null, new IndomainMin<>()));
    PrioritySearch<IntVar> outer =
        new PrioritySearch<>(
            new IntVar[] {a, c, cost}, null, new DepthFirstSearch[] {inner, sc, so});
    List<Integer> costs = new ArrayList<>();
    for (DepthFirstSearch<IntVar> search : List.of(ab, inner, sc, so, outer)) {
      search.setPrintInfo(false);
    }
    outer.setSolutionListener(
        new SimpleSolutionListener<>() {
          @Override
          public boolean executeAfterSolution(
              Search<IntVar> search, SelectChoicePoint<IntVar> select) {
            costs.add(cost.value());
            return super.executeAfterSolution(search, select);
          }
        });
    outer.getSolutionListener().searchAll(true);

    assertThat(outer.labeling(store, cost)).isTrue();
    assertThat(costs).containsExactly(1, 0);
    assertThat(cost.value()).isZero();
  }

  // TransformExtensional crashed on every scope with a solution: it read the null constraint lists
  // of the pruning events no constraint watches (and of a variable without constraints), and cast
  // the Var[] of the solution listener to IntVar[].
  @Test
  void transformExtensionalReplacesTheConstraintsOfItsScopeByTheirSolutions() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 2);
    IntVar y = new IntVar(store, "y", 0, 2);
    IntVar z = new IntVar(store, "z", 0, 1);
    store.impose(new XltY(x, y));
    org.jacop.search.TransformExtensional transform = new org.jacop.search.TransformExtensional();
    transform.variablesTransformationScope.addAll(List.of(x, y, z));
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setAssignSolution(false);
    search.getSolutionListener().searchAll(true);
    search.setInitializeListener(transform);
    assertThat(
            search.labeling(
                store, new SimpleSelect<>(new IntVar[] {x, y, z}, null, new IndomainMin<>())))
        .isTrue();
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(6);
  }

  // TransformExtensional with an empty scope labeled the array [null] and threw.
  @Test
  void transformExtensionalWithAnEmptyScopeLeavesTheModelAsItIs() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 2);
    IntVar y = new IntVar(store, "y", 0, 2);
    store.impose(new XltY(x, y));
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setAssignSolution(false);
    search.getSolutionListener().searchAll(true);
    search.setInitializeListener(new org.jacop.search.TransformExtensional());
    assertThat(
            search.labeling(
                store, new SimpleSelect<>(new IntVar[] {x, y}, null, new IndomainMin<>())))
        .isTrue();
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(3);
  }

  // A child search under a master search, neither recording its solutions, set the master's count
  // to its own, and the master then counted the same solution once more: a master with solution
  // limit k stopped after k - 1 solutions and solutionsNo() was one too many.
  @Test
  void masterSearchWithASolutionLimitFindsThatManySolutions() {
    for (int limit = 1; limit <= 5; limit++) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 3);
      IntVar y = new IntVar(store, "y", 0, 2);
      DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
      master.setPrintInfo(false);
      master.setAssignSolution(false);
      DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
      child.setPrintInfo(false);
      child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
      master.addChildSearch(child);
      master.getSolutionListener().setSolutionLimit(limit);
      master.labeling(store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()));
      // the child finds one y per x, so there are 4 solutions
      int expected = Math.min(limit, 4);
      assertThat(child.getSolutionListener().solutionsNo())
          .as("limit %d", limit)
          .isEqualTo(expected);
      assertThat(master.getSolutionListener().solutionsNo())
          .as("limit %d", limit)
          .isEqualTo(expected);
    }
  }

  // The calculator of a restart search called the search's own consistency listener, and its child
  // listener, and dropped what they returned: a node they refused (a shaving that failed the store)
  // was explored anyway, and the search reported x = 0 although the listener excludes it.
  @Test
  void restartSearchKeepsTheNodesItsConsistencyListenersRefuse() {
    for (boolean asChild : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 2);
      IntVar y = new IntVar(store, "y", 0, 2);
      store.impose(new XneqY(x, y));
      ConsistencyListener refuseZero =
          new ConsistencyListener() {
            @Override
            public boolean executeAfterConsistency(boolean consistent) {
              return consistent && !(x.singleton() && x.value() == 0);
            }

            @Override
            public void setChildrenListeners(ConsistencyListener[] children) {}

            @Override
            public void setChildrenListeners(ConsistencyListener child) {}
          };
      ConstantCalculator calculator = new ConstantCalculator(100);
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      if (asChild) {
        calculator.setChildrenListeners(refuseZero);
      } else {
        search.setConsistencyListener(refuseZero);
      }
      List<Integer> xs = new ArrayList<>();
      search.setSolutionListener(
          new SimpleSolutionListener<IntVar>() {
            @Override
            public boolean executeAfterSolution(
                Search<IntVar> s, SelectChoicePoint<IntVar> select) {
              xs.add(x.value());
              return super.executeAfterSolution(s, select);
            }
          });
      RestartSearch<IntVar> restarts =
          new RestartSearch<>(
              store,
              search,
              new SimpleSelect<>(new IntVar[] {x, y}, null, new IndomainMin<>()),
              calculator);
      assertThat(restarts.labeling()).isTrue();
      assertThat(xs).as("as child %s", asChild).containsExactly(1);
    }
  }

  // Shaving, OneSolution, TransformExtensional, the restart calculators (with an array of children)
  // and SgmpcsCalculator accepted child listeners and never called them. A counting child below
  // each of them now sees the same calls as when it is the search's own listener.
  @Test
  void searchListenersCallTheChildListenersTheyAccept() {
    int[] direct = listenerCalls(null);
    assertThat(direct[0]).isPositive();
    assertThat(direct[1]).isPositive();
    assertThat(direct[2]).isPositive();
    for (String wrapper :
        List.of(
            "Shaving", "OneSolution", "TransformExtensional", "Calculator", "SgmpcsCalculator")) {
      assertThat(listenerCalls(wrapper)).as(wrapper).containsExactly(direct);
    }
  }

  // A restart search with a constant limit and shaving ran forever on this unsatisfiable model:
  // shaving keeps its state from run to run, so the runs cut by the limit took two sizes in turn,
  // and the limit grew only when a run repeated the one just before it. It now grows when a run
  // repeats any run cut since the last solution or growth.
  @Test
  void constantRestartsWithShavingEndOnAnUnsatisfiableModel() {
    Store store = new Store();
    int[][] domains = {
      {0, 1, 2, 3, 4, 5},
      {0, 1, 2, 3, 5},
      {0, 1, 2, 4},
      {0, 2, 3, 4, 5},
      {0, 1, 2, 3, 4, 5},
      {0, 1, 2, 3, 4}
    };
    IntVar[] x = new IntVar[domains.length];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i);
      for (int v : domains[i]) {
        x[i].addDom(v, v);
      }
    }
    Shaving<IntVar> shaving = new Shaving<>();
    shaving.setStore(store);
    shaving.quickShave = false;
    for (Constraint c :
        List.<Constraint>of(
            new XplusYeqZ(x[4], x[3], x[1]),
            new SumInt(new IntVar[] {x[2], x[1]}, "==", x[4]),
            new Alldistinct(new IntVar[] {x[5], x[1], x[4]}))) {
      store.impose(c);
      shaving.addShavingConstraint(c);
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setConsistencyListener(shaving);
    search.setExitChildListener(shaving);
    RestartSearch<IntVar> restarts =
        new RestartSearch<>(
            store,
            search,
            new SimpleSelect<>(x, null, new IndomainMin<>()),
            new ConstantCalculator(5));
    restarts.setTimeOutMilliseconds(5000);
    assertThat(restarts.labeling()).isFalse();
    assertThat(restarts.complete()).isTrue();
  }

  @SuppressWarnings("unchecked")
  private static int[] listenerCalls(String wrapper) {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 2);
    }
    store.impose(new XneqY(x[0], x[1]));
    store.impose(new XplusYeqZ(x[0], x[1], x[2]));
    CountingListener counter = new CountingListener();
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setAssignSolution(false);
    search.setConsistencyListener(counter);
    search.setExitChildListener(counter);
    search.setInitializeListener(counter);
    if ("Shaving".equals(wrapper)) {
      org.jacop.search.Shaving<IntVar> shaving = new org.jacop.search.Shaving<>();
      shaving.setStore(store);
      shaving.setChildrenListeners((ConsistencyListener) counter);
      shaving.setChildrenListeners((org.jacop.search.ExitChildListener<IntVar>) counter);
      search.setConsistencyListener(shaving);
      search.setExitChildListener(shaving);
    } else if ("OneSolution".equals(wrapper)) {
      org.jacop.search.OneSolution<IntVar> one = new org.jacop.search.OneSolution<>();
      one.setChildrenListeners(new ConsistencyListener[] {counter});
      one.setChildrenListeners(new org.jacop.search.InitializeListener[] {counter});
      search.setConsistencyListener(one);
      search.setInitializeListener(one);
    } else if ("TransformExtensional".equals(wrapper)) {
      org.jacop.search.TransformExtensional transform = new org.jacop.search.TransformExtensional();
      transform.setChildrenListeners(counter);
      search.setInitializeListener(transform);
    } else if ("Calculator".equals(wrapper)) {
      ConstantCalculator calculator = new ConstantCalculator(1000);
      calculator.setChildrenListeners(new ConsistencyListener[] {counter});
      search.setConsistencyListener(calculator);
    } else if ("SgmpcsCalculator".equals(wrapper)) {
      org.jacop.search.sgmpcs.SgmpcsCalculator<IntVar> calculator =
          new org.jacop.search.sgmpcs.SgmpcsCalculator<>(1000);
      calculator.setChildrenListeners(new ConsistencyListener[] {counter});
      search.setConsistencyListener(calculator);
    } else if ("FailConstraintsStatistics".equals(wrapper)) {
      org.jacop.search.FailConstraintsStatistics statistics =
          new org.jacop.search.FailConstraintsStatistics(store);
      statistics.setChildrenListeners(counter);
      search.setConsistencyListener(statistics);
    }
    assertThat(search.labeling(store, new SimpleSelect<>(x, null, new IndomainMax<>()))).isTrue();
    return new int[] {counter.consistency, counter.exits, counter.initialize};
  }

  /**
   * A restart search whose runs LDS or credit search cut is not complete: the run ends without the
   * calculator's cut, and complete() claimed that the model has no solution, or that a solution
   * that is not optimal is optimal. The model has a single solution x = 2, y = 0, z = 1, which LDS
   * with at most one discrepancy misses.
   */
  @Test
  public void restartSearchCutByLdsOrCreditIsNotComplete() {
    for (int kind = 0; kind < 4; kind++) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 2);
      IntVar y = new IntVar(store, "y", 0, 1);
      IntVar z = new IntVar(store, "z", 0, 1);
      store.impose(new XneqY(x, y));
      store.impose(new XneqY(x, z));
      store.impose(new XneqY(y, z));
      IntVar cost = kind % 2 == 1 ? new IntVar(store, "cost", -2, 0) : null;
      if (cost != null) {
        store.impose(new XplusYeqZ(x, cost, new IntVar(store, "zero", 0, 0)));
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      if (kind < 2) {
        search.setExitChildListener(new Lds<>(1));
      } else {
        CreditCalculator<IntVar> credit = new CreditCalculator<>(1, 0);
        search.setConsistencyListener(credit);
        search.setExitChildListener(credit);
        search.setTimeOutListener(credit);
        search.setExitListener(credit);
      }
      SelectChoicePoint<IntVar> select =
          new SimpleSelect<>(new IntVar[] {x, y, z}, null, new IndomainMin<>());
      RestartSearch<IntVar> restarts =
          cost == null
              ? new RestartSearch<>(store, search, select, new ConstantCalculator(100))
              : new RestartSearch<>(store, search, select, new ConstantCalculator(100), cost);
      assertThat(restarts.labeling()).as("kind %d", kind).isFalse();
      assertThat(search.exploredCompletely()).as("kind %d", kind).isFalse();
      assertThat(restarts.complete()).as("kind %d", kind).isFalse();
    }
  }

  /**
   * A priority search, alone or under restarts, is not complete when LDS cut one of its
   * sub-searches below another: the sub-search tells only the search it runs in.
   */
  @Test
  @SuppressWarnings("unchecked")
  public void prioritySearchCutByLdsOfASubSearchIsNotComplete() {
    for (boolean restart : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar u = new IntVar(store, "u", 0, 1);
      IntVar x = new IntVar(store, "x", 0, 2);
      IntVar y = new IntVar(store, "y", 0, 1);
      IntVar z = new IntVar(store, "z", 0, 1);
      store.impose(new XneqY(x, y));
      store.impose(new XneqY(x, z));
      store.impose(new XneqY(y, z));
      DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
      searches[0] = new DepthFirstSearch<>();
      searches[0].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {u}, null, new IndomainMin<>()));
      searches[1] = new DepthFirstSearch<>();
      searches[1].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {x, y, z}, null, new IndomainMin<>()));
      searches[1].setExitChildListener(new Lds<>(1));
      for (DepthFirstSearch<IntVar> search : searches) {
        search.setPrintInfo(false);
      }
      // u has the smaller domain, so its search runs first and the search with LDS below it
      PrioritySearch<IntVar> priority =
          new PrioritySearch<>(new IntVar[] {u, x}, new SmallestDomain<>(), searches);
      priority.setPrintInfo(false);
      if (restart) {
        priority.setAssignSolution(false);
        RestartSearch<IntVar> restarts =
            new RestartSearch<>(
                store,
                priority,
                new SimpleSelect<>(new IntVar[] {u, x, y, z}, null, new IndomainMin<>()),
                new ConstantCalculator(100));
        assertThat(restarts.labeling()).isFalse();
        assertThat(restarts.complete()).isFalse();
      } else {
        assertThat(priority.labeling(store)).isFalse();
      }
      assertThat(priority.exploredCompletely()).as("restart %s", restart).isFalse();
    }
  }

  @Test
  @SuppressWarnings("unchecked")
  public void restartSearchMinimizesOverAPrioritySearch() {
    Store store = new Store();
    IntVar u = new IntVar(store, "u", 0, 1);
    IntVar x = new IntVar(store, "x", 0, 2);
    IntVar y = new IntVar(store, "y", 0, 2);
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.impose(new XneqY(x, y));
    store.impose(new LinearInt(new IntVar[] {u, x, y, cost}, new int[] {1, 2, 3, -1}, "==", 0));
    DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
    searches[0] = new DepthFirstSearch<>();
    searches[0].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {u}, null, new IndomainMax<>()));
    searches[1] = new DepthFirstSearch<>();
    searches[1].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {x, y}, null, new IndomainMax<>()));
    for (DepthFirstSearch<IntVar> search : searches) {
      search.setPrintInfo(false);
    }
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {u, x}, new SmallestDomain<>(), searches);
    priority.setPrintInfo(false);
    // the priority search reports its solutions to the cost listener of the restart search
    RestartSearch<IntVar> restarts =
        new RestartSearch<>(
            store,
            priority,
            new SimpleSelect<>(new IntVar[] {u, x, y}, null, new IndomainMin<>()),
            new ConstantCalculator(100),
            cost);
    assertThat(restarts.labeling()).isTrue();
    assertThat(restarts.complete()).isTrue();
    // min u + 2x + 3y with x != y: u = 0, x = 1, y = 0
    assertThat(restarts.getIntCost()).isEqualTo(2);
  }

  // A search that keeps only its last solution passed 0 as its solution number to a child that
  // records its solutions, which then assigned its part of the first solution with the last
  // solution of the others: z = 0 with x = y = 1 threw a FailException out of labeling.
  @Test
  void assignSolutionMatchesARecordingChildWithTheLastSolutionOfItsParent() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar z = new IntVar(store, "z", 0, 2);
    store.impose(new XplusYeqZ(x, y, z));
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    DepthFirstSearch<IntVar> grandChild = new DepthFirstSearch<>();
    child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
    grandChild.setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {z}, null, new IndomainMin<>()));
    master.addChildSearch(child);
    child.addChildSearch(grandChild);
    for (DepthFirstSearch<IntVar> search : List.of(master, child, grandChild)) {
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
    }
    grandChild.getSolutionListener().recordSolutions(true);
    assertThat(
            master.labeling(store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>())))
        .isTrue();
    assertThat(master.getSolutionListener().solutionsNo()).isEqualTo(4);
    // the last solution: x = 1, y = 1, z = 2
    assertThat(x.singleton() && y.singleton() && z.singleton()).isTrue();
    assertThat(new int[] {x.value(), y.value(), z.value()}).containsExactly(1, 1, 2);
  }

  // A child search that searches all its solutions returns false to its master, which then went on
  // to its next node whatever its own solution limit: a master with limit 1 found all 6 solutions.
  // It now stops at the node at which its count reaches its limit, and solutionLimitReached() says
  // so also when the child's solutions take the count past the limit.
  @Test
  void masterSearchStopsAtItsSolutionLimitWhenItsChildSearchesAll() {
    int[][] limitAndCount = {{1, 2}, {3, 4}, {6, 6}, {7, 6}};
    for (int[] lc : limitAndCount) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 2);
      IntVar y = new IntVar(store, "y", 0, 1);
      DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
      master.setPrintInfo(false);
      DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
      child.setPrintInfo(false);
      child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
      child.getSolutionListener().searchAll(true);
      master.addChildSearch(child);
      master.getSolutionListener().setSolutionLimit(lc[0]);
      assertThat(
              master.labeling(
                  store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>())))
          .isTrue();
      // the child finds both values of y below each value of x
      assertThat(child.getSolutionListener().solutionsNo()).as("limit %d", lc[0]).isEqualTo(lc[1]);
      assertThat(master.getSolutionListener().solutionsNo()).as("limit %d", lc[0]).isEqualTo(lc[1]);
      assertThat(master.getSolutionListener().solutionLimitReached())
          .as("limit %d", lc[0])
          .isEqualTo(lc[1] >= lc[0]);
    }
  }

  // A priority search with a child search stopped at its solution limit before its solution
  // listener recorded the solution, and then assigned the empty record: a NullPointerException.
  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchWithAChildSearchAssignsTheSolutionItStopsAt() {
    for (boolean record : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 1);
      IntVar y = new IntVar(store, "y", 0, 1);
      IntVar z = new IntVar(store, "z", 0, 1);
      store.impose(new XneqY(x, z));
      DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
      searches[0] = new DepthFirstSearch<>();
      searches[0].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()));
      searches[1] = new DepthFirstSearch<>();
      searches[1].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMax<>()));
      for (DepthFirstSearch<IntVar> search : searches) {
        search.setPrintInfo(false);
      }
      PrioritySearch<IntVar> priority = new PrioritySearch<>(new IntVar[] {x, y}, null, searches);
      priority.setPrintInfo(false);
      DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
      child.setPrintInfo(false);
      child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {z}, null, new IndomainMin<>()));
      priority.addChildSearch(child);
      priority.getSolutionListener().recordSolutions(record);
      assertThat(priority.labeling(store)).as("record %s", record).isTrue();
      assertThat(new int[] {x.value(), y.value(), z.value()})
          .as("record %s", record)
          .containsExactly(0, 1, 1);
    }
  }

  // A priority search set the variables of its solution listener again at each labeling, which
  // dropped the solutions it recorded; a restart search that runs it three times or more with a
  // solution in each run then overflowed the records (ArrayIndexOutOfBoundsException).
  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchKeepsTheSolutionsItRecordedOverTheRunsOfARestartSearch() {
    Store store = new Store();
    IntVar[] x = new IntVar[4];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 4);
    }
    IntVar cost = new IntVar(store, "cost", -100, 100);
    store.impose(
        new LinearInt(
            new IntVar[] {x[0], x[1], x[2], x[3], cost}, new int[] {1, -4, 3, -8, -1}, "==", 0));
    store.impose(new LinearInt(new IntVar[] {x[2], x[3]}, new int[] {1, 2}, "<=", 9));
    IntVar[][] groups = {{x[2]}, {x[3], x[0]}, {x[1]}};
    DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[groups.length];
    for (int i = 0; i < groups.length; i++) {
      searches[i] = new DepthFirstSearch<>();
      searches[i].setSelectChoicePoint(new SimpleSelect<>(groups[i], null, new IndomainMin<>()));
      searches[i].setPrintInfo(false);
    }
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {x[2], x[3], x[1]}, null, searches);
    priority.setPrintInfo(false);
    priority.getSolutionListener().recordSolutions(true);
    // a limit of one fail per run: the runs find several solutions each
    RestartSearch<IntVar> restarts =
        new RestartSearch<>(
            store,
            priority,
            new SimpleSelect<>(x, null, new IndomainMin<>()),
            new ConstantCalculator(1),
            cost);
    assertThat(restarts.labeling()).isTrue();
    assertThat(restarts.complete()).isTrue();
    // x0 = 0, x1 = 4, x2 = 0, x3 = 4
    assertThat(restarts.getIntCost()).isEqualTo(-48);
  }

  // A priority search did not see the time-out of a search that follows it: the search went on and
  // reported a complete search without a solution, although z1, z2, z3 can all differ.
  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchIsNotCompleteWhenItsChildSearchTimesOut() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar[] z = new IntVar[3];
    for (int i = 0; i < z.length; i++) {
      z[i] = new IntVar(store, "z" + i, 0, 2);
    }
    store.impose(new XneqY(z[0], z[1]));
    store.impose(new XneqY(z[0], z[2]));
    store.impose(new XneqY(z[1], z[2]));
    DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
    searches[0] = new DepthFirstSearch<>();
    searches[0].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()));
    searches[1] = new DepthFirstSearch<>();
    searches[1].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
    for (DepthFirstSearch<IntVar> search : searches) {
      search.setPrintInfo(false);
    }
    PrioritySearch<IntVar> priority = new PrioritySearch<>(new IntVar[] {x, y}, null, searches);
    priority.setPrintInfo(false);
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    child.setPrintInfo(false);
    child.setSelectChoicePoint(new SimpleSelect<>(z, null, new IndomainMin<>()));
    // the child stops at its second node, before it reaches a solution
    child.setNodesOut(1);
    priority.addChildSearch(child);
    assertThat(priority.labeling(store)).isFalse();
    assertThat(priority.exploredCompletely()).isFalse();
  }

  // A priority search run as a child search assigned its last solution whenever it had found one
  // in any earlier labeling: under x = 1, which leaves it no solution, it assigned its solution of
  // x = 0, which has a y of 2, and the FailException escaped from the master's labeling.
  @Test
  @SuppressWarnings("unchecked")
  void prioritySearchAsAChildAssignsOnlyASolutionOfTheCurrentNode() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar[] y = new IntVar[3];
    for (int i = 0; i < y.length; i++) {
      y[i] = new IntVar(store, "y" + i, 0, 2);
      // x = 1 leaves the y in 0..1, too few values for three different ones
      store.impose(new LinearInt(new IntVar[] {y[i], x}, new int[] {1, 1}, "<=", 2));
    }
    store.impose(new XneqY(y[0], y[1]));
    store.impose(new XneqY(y[0], y[2]));
    store.impose(new XneqY(y[1], y[2]));
    DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[2];
    searches[0] = new DepthFirstSearch<>();
    searches[0].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {y[0]}, null, new IndomainMin<>()));
    searches[1] = new DepthFirstSearch<>();
    searches[1].setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {y[1], y[2]}, null, new IndomainMin<>()));
    for (DepthFirstSearch<IntVar> search : searches) {
      search.setPrintInfo(false);
    }
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {y[0], y[1]}, null, searches);
    priority.setPrintInfo(false);
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    master.setPrintInfo(false);
    master.getSolutionListener().searchAll(true);
    master.addChildSearch(priority);
    assertThat(
            master.labeling(store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>())))
        .isTrue();
    assertThat(x.value()).isZero();
    assertThat(master.getSolutionListener().solutionsNo()).isEqualTo(1);
  }

  // Of two alternative child searches, the first, cut by LDS, found y = 3 and the second y = 0,
  // the optimum, but assigning the solution took the first child that matched, and every child
  // that keeps only its last solution matches: the search assigned y = 3.
  @Test
  @SuppressWarnings("unchecked")
  void assignSolutionTakesTheAlternativeChildSearchThatFoundTheLastSolution() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {10, 1, -1}, "==", 0));
    DepthFirstSearch<IntVar> first = new DepthFirstSearch<>();
    first.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMax<>()));
    first.setExitChildListener(new Lds<>(0));
    DepthFirstSearch<IntVar> second = new DepthFirstSearch<>();
    second.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    master.setChildSearch(new Search[] {first, second});
    for (DepthFirstSearch<IntVar> search : List.of(master, first, second)) {
      search.setPrintInfo(false);
    }
    assertThat(
            master.labeling(
                store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()), cost))
        .isTrue();
    assertThat(new int[] {x.value(), y.value(), cost.value()}).containsExactly(0, 0, 0);
  }

  private static final class CountingListener
      implements ConsistencyListener,
          org.jacop.search.ExitChildListener<IntVar>,
          org.jacop.search.InitializeListener {
    int consistency;
    int exits;
    int initialize;

    @Override
    public boolean executeAfterConsistency(boolean consistent) {
      consistency++;
      return consistent;
    }

    @Override
    public boolean leftChild(IntVar v, int value, boolean status) {
      exits++;
      return true;
    }

    @Override
    public boolean leftChild(org.jacop.constraints.PrimitiveConstraint choice, boolean status) {
      exits++;
      return true;
    }

    @Override
    public void rightChild(IntVar v, int value, boolean status) {
      exits++;
    }

    @Override
    public void rightChild(org.jacop.constraints.PrimitiveConstraint choice, boolean status) {
      exits++;
    }

    @Override
    public void executedAtInitialize(Store store) {
      initialize++;
    }

    @Override
    public void setChildrenListeners(ConsistencyListener[] children) {}

    @Override
    public void setChildrenListeners(ConsistencyListener child) {}

    @Override
    public void setChildrenListeners(org.jacop.search.ExitChildListener<IntVar>[] children) {}

    @Override
    public void setChildrenListeners(org.jacop.search.ExitChildListener<IntVar> child) {}

    @Override
    public void setChildrenListeners(org.jacop.search.InitializeListener[] children) {}

    @Override
    public void setChildrenListeners(org.jacop.search.InitializeListener child) {}
  }

  // A restart search over a search with alternative child searches watched the cost only in the
  // first child: the solutions of the second child, the only one that finds the optimum here (the
  // first is cut by LDS), did not reach the restart search, which reported the cost 3 of the first
  // child's solution although it found a solution of cost 0.
  @Test
  @SuppressWarnings("unchecked")
  void restartSearchKeepsTheCostOfASolutionOfAnAlternativeChildSearch() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.impose(new LinearInt(new IntVar[] {x, y, cost}, new int[] {10, 1, -1}, "==", 0));
    DepthFirstSearch<IntVar> first = new DepthFirstSearch<>();
    first.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMax<>()));
    first.setExitChildListener(new Lds<>(0));
    DepthFirstSearch<IntVar> second = new DepthFirstSearch<>();
    second.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    master.setChildSearch(new Search[] {first, second});
    for (DepthFirstSearch<IntVar> search : List.of(master, first, second)) {
      search.setPrintInfo(false);
    }
    RestartSearch<IntVar> restart =
        new RestartSearch<>(
            store,
            master,
            new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMax<>()),
            new ConstantCalculator(4),
            cost);
    assertThat(restart.labeling()).isTrue();
    assertThat(restart.getIntCost()).isZero();
    assertThat(store.level).isZero();
  }

  // FailConstraintsStatistics accepted child listeners and dropped them, so a listener chained
  // below it saw no node: shaving below it failed with an IndexOutOfBoundsException and LDS or
  // OneSolution below it did not cut the search. A counting child below it now sees the same calls
  // as when it is the search's own listener.
  @Test
  void failConstraintsStatisticsCallsItsChildListeners() {
    assertThat(listenerCalls("FailConstraintsStatistics")).containsExactly(listenerCalls(null));
  }

  // A credit search cut by a node limit before its first solution refused every right branch for
  // good: a labeling after the limit was lifted, as fz/Solve does under its node budgets, was one
  // dive (1 of the 32 leaves a fresh search with the same credits visits).
  @Test
  void creditSearchLabelsAgainAfterANodeLimit() {
    assertThat(creditLeaves(true)).isEqualTo(creditLeaves(false)).isEqualTo(32);
  }

  private static int creditLeaves(boolean cutFirst) {
    Store store = new Store();
    IntVar[] x = new IntVar[5];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 3);
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setAssignSolution(false);
    CreditCalculator<IntVar> credit = new CreditCalculator<>(8, 3);
    search.setConsistencyListener(credit);
    search.setExitChildListener(credit);
    search.setTimeOutListener(credit);
    search.setExitListener(credit);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    SelectChoicePoint<IntVar> select = new InputOrderSelect<>(store, x, new IndomainMin<>());
    if (cutFirst) {
      search.setNodesOut(3);
      assertThat(search.labeling(store, select)).isFalse();
      assertThat(search.timeOutOccured).isTrue();
      search.timeOutOccured = false;
      search.setNodesOut(Long.MAX_VALUE);
    }
    int before = search.getSolutionListener().solutionsNo();
    search.labeling(store, select);
    return search.getSolutionListener().solutionsNo() - before;
  }

  // A decision on a fixed variable has no right branch, but the search asked LDS whether to take it
  // and then told it nothing: the discrepancy LDS counted for that right branch was never given
  // back, so the search below x0 = 0 left x0 = 1 out (2 of the 3 leaves within one discrepancy).
  @Test
  void ldsGetsBackTheDiscrepancyOfADecisionOnAFixedVariable() {
    Store store = new Store();
    IntVar[] vars = {
      new IntVar(store, "x0", 0, 1), new IntVar(store, "f", 5, 5), new IntVar(store, "x1", 0, 1)
    };
    // in input order, with fixed variables
    SelectChoicePoint<IntVar> select =
        new SelectChoicePoint<>() {
          int position;

          @Override
          public IntVar getChoiceVariable(int index) {
            position = index;
            return index < vars.length ? vars[index] : null;
          }

          @Override
          public int getChoiceValue() {
            return vars[position].min();
          }

          @Override
          public PrimitiveConstraint getChoiceConstraint(int index) {
            return null;
          }

          @Override
          public Map<IntVar, Integer> getVariablesMapping() {
            return Map.of();
          }

          @Override
          public int getIndex() {
            return position + 1;
          }
        };
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setAssignSolution(false);
    search.setExitChildListener(new Lds<>(1));
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    search.labeling(store, select);
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(3);
  }

  // A NoGoodsCollector whose search stopped at a limit before a solution kept its time-out flag:
  // every later labeling with it refused all right branches, and after a node limit was lifted the
  // search of a model with 8 solutions found 1.
  @Test
  void noGoodsCollectorLabelsAgainAfterANodeLimit() {
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 1);
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setAssignSolution(false);
    org.jacop.search.NoGoodsCollector<IntVar> collector = new org.jacop.search.NoGoodsCollector<>();
    search.setExitChildListener(collector);
    search.setTimeOutListener(collector);
    search.setExitListener(collector);
    search.getSolutionListener().searchAll(true);
    search.getSolutionListener().recordSolutions(false);
    SelectChoicePoint<IntVar> select = new InputOrderSelect<>(store, x, new IndomainMin<>());
    search.setNodesOut(1);
    assertThat(search.labeling(store, select)).isFalse();
    search.timeOutOccured = false;
    search.setNodesOut(Long.MAX_VALUE);
    search.labeling(store, select);
    assertThat(search.getSolutionListener().solutionsNo()).isEqualTo(8);
  }

  // A priority search ran the searches it chooses from below the leaves of each other and dropped
  // the time-out of the one it ran there: the search above it went through its whole tree (511
  // nodes, each leaf running the timed-out search of b again) instead of stopping.
  @SuppressWarnings("unchecked")
  @Test
  void prioritySearchStopsWhenASearchItRunsBelowAnotherTimesOut() {
    Store store = new Store();
    IntVar p = new IntVar(store, "p", 0, 1);
    IntVar q = new IntVar(store, "q", 0, 1);
    IntVar[] a = new IntVar[4];
    IntVar[] b = new IntVar[4];
    for (int i = 0; i < 4; i++) {
      a[i] = new IntVar(store, "a" + i, 0, 3);
      b[i] = new IntVar(store, "b" + i, 0, 3);
    }
    DepthFirstSearch<IntVar> first = new DepthFirstSearch<>();
    first.setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {p, a[0], a[1], a[2], a[3]}, null, new IndomainMin<>()));
    DepthFirstSearch<IntVar> second = new DepthFirstSearch<>();
    second.setSelectChoicePoint(
        new SimpleSelect<>(new IntVar[] {q, b[0], b[1], b[2], b[3]}, null, new IndomainMin<>()));
    second.setNodesOut(2);
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {p, q}, null, new DepthFirstSearch[] {first, second});
    for (DepthFirstSearch<IntVar> search : List.of(first, second, priority)) {
      search.setPrintInfo(false);
    }
    assertThat(priority.labeling(store)).isFalse();
    assertThat(priority.exploredCompletely()).isFalse();
    assertThat(first.getNodes()).isLessThan(10);
  }

  // A child search that keeps only its last solution matched every solution of a master that
  // records all of them: assignSolution(1) put x = 1 with the child's y = 1 and threw a
  // FailException. The child's solution now matches only the master solution it was found under;
  // for the others assignSolution says it cannot assign them.
  @Test
  void assignSolutionPairsANonRecordingChildOnlyWithTheMasterSolutionItBelongsTo() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 2);
    IntVar y = new IntVar(store, "y", 0, 2);
    store.impose(new XneqY(x, y));
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    master.setPrintInfo(false);
    master.setAssignSolution(false);
    master.getSolutionListener().searchAll(true);
    master.getSolutionListener().recordSolutions(true);
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    child.setPrintInfo(false);
    child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y}, null, new IndomainMin<>()));
    child.getSolutionListener().searchAll(true);
    master.addChildSearch(child);
    assertThat(
            master.labeling(store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>())))
        .isTrue();
    assertThat(master.getSolutionListener().solutionsNo()).isEqualTo(3);
    for (int k = 0; k < 3; k++) {
      int level = store.level;
      store.setLevel(level + 1);
      boolean assigned = master.assignSolution(k);
      if (assigned) {
        assertThat(x.singleton() && y.singleton()).as("solution %d", k).isTrue();
        assertThat(x.value()).as("solution %d", k).isEqualTo(k);
        assertThat(y.value()).as("solution %d", k).isNotEqualTo(x.value());
      }
      // the last solution, which the child keeps, is assigned
      assertThat(assigned).as("solution %d", k).isEqualTo(k == 2);
      store.removeLevel(level + 1);
      store.setLevel(level);
    }
  }

  // A priority search took the count of a child that returned after finding solutions as its own:
  // with two alternative child searches, one cut by LDS, its count went from 8 down to 2 and its
  // limit of 9 never stopped it. It now adds the solutions the child found at this node.
  @SuppressWarnings("unchecked")
  @Test
  void prioritySearchCountsTheSolutionsOfAlternativeChildSearches() {
    for (int limit : new int[] {Integer.MAX_VALUE, 9}) {
      Store store = new Store();
      IntVar p0 = new IntVar(store, "p0", 0, 1);
      IntVar p1 = new IntVar(store, "p1", 0, 1);
      IntVar[] z = {
        new IntVar(store, "z1", 0, 1), new IntVar(store, "z2", 0, 1), new IntVar(store, "z3", 0, 1)
      };
      // with p0 = 0 the decision z1 = 0 fails, which the child cut by LDS cannot undo
      store.impose(
          new IfThen(
              new And(new XeqC(p0, 0), new XeqC(z[0], 0)),
              new And(new XneqY(z[1], z[2]), new XeqY(z[1], z[2]))));
      DepthFirstSearch<IntVar> s0 = new DepthFirstSearch<>();
      s0.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {p0}, null, new IndomainMin<>()));
      DepthFirstSearch<IntVar> s1 = new DepthFirstSearch<>();
      s1.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {p1}, null, new IndomainMin<>()));
      PrioritySearch<IntVar> priority =
          new PrioritySearch<>(new IntVar[] {p0, p1}, null, new DepthFirstSearch[] {s0, s1});
      DepthFirstSearch<IntVar> cut = new DepthFirstSearch<>();
      cut.setSelectChoicePoint(new SimpleSelect<>(z, null, new IndomainMin<>()));
      cut.setExitChildListener(new Lds<>(0));
      cut.getSolutionListener().searchAll(true);
      DepthFirstSearch<IntVar> complete = new DepthFirstSearch<>();
      complete.setSelectChoicePoint(new SimpleSelect<>(z, null, new IndomainMin<>()));
      complete.getSolutionListener().searchAll(true);
      priority.setChildSearch(new Search[] {cut, complete});
      for (DepthFirstSearch<IntVar> search : List.of(s0, s1, priority, cut, complete)) {
        search.setPrintInfo(false);
      }
      priority.setSolutionLimit(limit);
      assertThat(priority.labeling(store)).isTrue();
      // p0 = 0: four solutions of the complete child at each p1; p0 = 1: one leaf of the cut one
      assertThat(priority.noSolutions()).as("limit %d", limit).isEqualTo(Math.min(limit, 10));
    }
  }

  // A priority search took the maximum of a cost that its searches leave open as the cost of a
  // solution, where a depth first search takes the minimum: it bounded the next solutions by 10,
  // 9, 8, ... and reported 7 as the optimum of a model whose optimum is 0 (2 with the holes).
  @SuppressWarnings("unchecked")
  @Test
  void prioritySearchTakesTheMinimumOfAnOpenCostAsTheCostOfASolution() {
    for (boolean holes : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 3);
      IntVar cost = new IntVar(store, "cost", 0, 10);
      store.impose(new XlteqY(x, cost));
      if (holes) {
        store.impose(new XneqC(cost, 0));
        store.impose(new XneqC(cost, 1));
      }
      DepthFirstSearch<IntVar> sub = new DepthFirstSearch<>();
      sub.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMax<>()));
      PrioritySearch<IntVar> priority =
          new PrioritySearch<>(new IntVar[] {x}, null, new DepthFirstSearch[] {sub});
      sub.setPrintInfo(false);
      priority.setPrintInfo(false);
      assertThat(priority.labeling(store, cost)).isTrue();
      assertThat(priority.getCostValue()).as("holes %b", holes).isEqualTo(holes ? 2 : 0);
      assertThat(x.value()).as("holes %b", holes).isEqualTo(holes ? 2 : 0);
    }
  }

  // A restart search over a cost replaced the child listeners of the solution listener of its
  // search by its own cost listener: a listener a caller had put there before was never called.
  @Test
  void restartSearchKeepsTheChildSolutionListenersOfItsSearch() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar cost = new IntVar(store, "cost", 0, 3);
    store.impose(new XeqY(x, cost));
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    int[] calls = {0};
    search
        .getSolutionListener()
        .setChildrenListeners(
            new SimpleSolutionListener<IntVar>() {
              @Override
              public boolean executeAfterSolution(
                  Search<IntVar> s, SelectChoicePoint<IntVar> select) {
                calls[0]++;
                return true;
              }
            });
    RestartSearch<IntVar> restart =
        new RestartSearch<>(
            store,
            search,
            new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMax<>()),
            new ConstantCalculator(1000),
            cost);
    assertThat(restart.labeling()).isTrue();
    assertThat(restart.getIntCost()).isZero();
    // the solutions of cost 3, 2, 1 and 0
    assertThat(calls[0]).isEqualTo(search.getSolutionListener().solutionsNo()).isEqualTo(4);
  }

  // A priority search over no searches read the search list past its end (labeled alone) or the
  // first of no variables (as a child search). It now reports the solution of its store.
  @SuppressWarnings("unchecked")
  @Test
  void prioritySearchOverNoSearchesReportsTheSolutionOfItsStore() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    PrioritySearch<IntVar> empty =
        new PrioritySearch<>(new IntVar[0], null, new DepthFirstSearch[0]);
    empty.setPrintInfo(false);
    assertThat(empty.labeling(store)).isTrue();
    assertThat(empty.noSolutions()).isEqualTo(1);

    PrioritySearch<IntVar> child =
        new PrioritySearch<>(new IntVar[0], null, new DepthFirstSearch[0]);
    child.setPrintInfo(false);
    DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
    master.setPrintInfo(false);
    master.getSolutionListener().searchAll(true);
    master.addChildSearch(child);
    assertThat(
            master.labeling(store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>())))
        .isTrue();
    assertThat(master.getSolutionListener().solutionsNo()).isEqualTo(2);
  }

  // assignSolution() after a labeling without a solution passed the empty record of a priority
  // search, which knows its variables before the first solution, to the domains: a
  // NullPointerException where a depth first search returns false.
  @SuppressWarnings("unchecked")
  @Test
  void assignSolutionOfAPrioritySearchWithoutASolutionReturnsFalse() {
    Store unsat = new Store();
    IntVar[] v = {
      new IntVar(unsat, "a", 0, 1), new IntVar(unsat, "b", 0, 1), new IntVar(unsat, "c", 0, 1)
    };
    unsat.impose(new XneqY(v[0], v[1]));
    unsat.impose(new XneqY(v[1], v[2]));
    unsat.impose(new XneqY(v[0], v[2]));
    DepthFirstSearch<IntVar> sub = new DepthFirstSearch<>();
    sub.setSelectChoicePoint(new SimpleSelect<>(v, null, new IndomainMin<>()));
    sub.setPrintInfo(false);
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {v[0]}, null, new DepthFirstSearch[] {sub});
    priority.setPrintInfo(false);
    assertThat(priority.labeling(unsat)).isFalse();
    assertThat(priority.assignSolution()).isFalse();
  }

  // A priority search counted each sub-search and its first child search only: the third search
  // of a chain (seq_search) was left out of its nodes, decisions, wrong decisions and backtracks,
  // which also make the run signature of a restart search over it.
  @SuppressWarnings("unchecked")
  @Test
  void prioritySearchCountsEverySearchOfAChainOfSearches() {
    Store store = new Store();
    IntVar[] v = new IntVar[4];
    DepthFirstSearch<IntVar>[] chain = new DepthFirstSearch[3];
    for (int i = 0; i < 4; i++) {
      v[i] = new IntVar(store, "v" + i, 0, 1);
    }
    for (int i = 0; i < 3; i++) {
      chain[i] = new DepthFirstSearch<>();
      chain[i].setSelectChoicePoint(
          new SimpleSelect<>(new IntVar[] {v[i]}, null, new IndomainMin<>()));
      chain[i].setPrintInfo(false);
      if (i > 0) {
        chain[i - 1].addChildSearch(chain[i]);
      }
    }
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {v[0]}, null, new DepthFirstSearch[] {chain[0]});
    priority.setPrintInfo(false);
    DepthFirstSearch<IntVar> child = new DepthFirstSearch<>();
    child.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {v[3]}, null, new IndomainMin<>()));
    child.setPrintInfo(false);
    child.getSolutionListener().searchAll(true);
    priority.addChildSearch(child);
    priority.setSolutionLimit(Integer.MAX_VALUE);
    priority.labeling(store);
    assertThat(priority.noSolutions()).isEqualTo(16);
    // the child search of the priority search counts on its own, as one of a depth first search
    assertThat(priority.getNodes())
        .isEqualTo(chain[0].getNodes() + chain[1].getNodes() + chain[2].getNodes())
        .isEqualTo(7);
    assertThat(priority.getDecisions())
        .isEqualTo(chain[0].getDecisions() + chain[1].getDecisions() + chain[2].getDecisions());
    assertThat(priority.getBacktracks())
        .isEqualTo(chain[0].getBacktracks() + chain[1].getBacktracks() + chain[2].getBacktracks());
  }

  // A restart search over a priority search put its fail limit on the first search of each chain
  // (seq_search) only: the failures of the later searches were not counted and no run was cut,
  // so the restart annotation did nothing.
  @SuppressWarnings("unchecked")
  @Test
  void restartLimitsCountTheLaterSearchesOfAChainInAPrioritySearch() {
    Store store = new Store();
    IntVar p = new IntVar(store, "p", 1, 2);
    IntVar[] x = new IntVar[7];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 6);
    }
    for (int i = 0; i < x.length; i++) {
      for (int j = i + 1; j < x.length; j++) {
        store.impose(new XneqY(x[i], x[j]));
      }
    }
    DepthFirstSearch<IntVar> first = new DepthFirstSearch<>();
    SelectChoicePoint<IntVar> select =
        new SimpleSelect<>(new IntVar[] {p}, null, new IndomainMin<>());
    first.setSelectChoicePoint(select);
    first.setPrintInfo(false);
    DepthFirstSearch<IntVar> second = new DepthFirstSearch<>();
    second.setSelectChoicePoint(new SimpleSelect<>(x, null, new IndomainMin<>()));
    second.setPrintInfo(false);
    first.addChildSearch(second);
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {p}, null, new DepthFirstSearch[] {first});
    priority.setPrintInfo(false);
    ConstantCalculator calculator = new ConstantCalculator(5);
    RestartSearch<IntVar> restarts = new RestartSearch<>(store, priority, select, calculator);
    restarts.setTimeOutMilliseconds(10000);
    assertThat(restarts.labeling()).isFalse();
    assertThat(restarts.complete()).isTrue();
    assertThat(restarts.restarts()).isPositive();
  }

  // Shaving counted the nodes it entered and left: a node a labeling cut before its consistency
  // was left without having been entered, so after a labeling cut by a node limit the next one
  // with the same listener read the shavable values at a negative depth.
  @Test
  void shavingSurvivesALabelingCutByANodeLimit() {
    Store store = new Store();
    IntVar[] x = new IntVar[6];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 0, 6);
    }
    Shaving<IntVar> shaving = new Shaving<>();
    shaving.setStore(store);
    for (Constraint c :
        List.<Constraint>of(
            new Alldistinct(x), new XplusYeqZ(x[1], x[2], x[3]), new XneqY(x[0], x[5]))) {
      store.impose(c);
      shaving.addShavingConstraint(c);
    }
    int[] solutions = new int[2];
    for (int listener = 0; listener < 2; listener++) {
      for (int round = 0; round < 3; round++) {
        DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
        search.setPrintInfo(false);
        search.setAssignSolution(false);
        if (listener == 1) {
          search.setConsistencyListener(shaving);
          search.setExitChildListener(shaving);
        }
        search.getSolutionListener().searchAll(true);
        search.getSolutionListener().recordSolutions(false);
        if (round < 2) {
          search.setNodesOut(3);
        }
        search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));
        solutions[listener] = search.getSolutionListener().solutionsNo();
      }
    }
    assertThat(solutions[1]).isEqualTo(solutions[0]).isPositive();
  }

  // The linking search of a priority search went on to the next alternative child search after
  // one timed out, which a depth first search does not: the second child found a solution, the
  // time-out of the first was lost and assigning the solution failed with "Smaller number of
  // solutions were found" (with assertions on).
  @SuppressWarnings("unchecked")
  @Test
  void prioritySearchTriesNoChildSearchAfterOneTimedOut() {
    Store store = new Store();
    IntVar v = new IntVar(store, "v", 0, 1);
    IntVar[] y = new IntVar[8];
    for (int i = 0; i < y.length; i++) {
      y[i] = new IntVar(store, "y" + i, 1, 7);
    }
    for (int i = 0; i < y.length; i++) {
      for (int j = i + 1; j < y.length; j++) {
        store.impose(new XneqY(y[i], y[j]));
      }
    }
    IntVar z = new IntVar(store, "z", 0, 3);
    DepthFirstSearch<IntVar> sub = new DepthFirstSearch<>();
    sub.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {v}, null, new IndomainMin<>()));
    sub.setPrintInfo(false);
    PrioritySearch<IntVar> priority =
        new PrioritySearch<>(new IntVar[] {v}, null, new DepthFirstSearch[] {sub});
    priority.setPrintInfo(false);
    DepthFirstSearch<IntVar> first = new DepthFirstSearch<>();
    first.setSelectChoicePoint(new SimpleSelect<>(y, null, new IndomainMin<>()));
    first.setPrintInfo(false);
    first.setNodesOut(50);
    DepthFirstSearch<IntVar> second = new DepthFirstSearch<>();
    second.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {z}, null, new IndomainMin<>()));
    second.setPrintInfo(false);
    priority.addChildSearch(first);
    priority.addChildSearch(second);
    assertThat(priority.labeling(store)).isFalse();
    assertThat(priority.timeOutOccured).isTrue();
    assertThat(second.getNodes()).isZero();
  }

  // getSolution() after an optimization or a search for all solutions read solutions[n-1] of a
  // listener that keeps only its last solution (ArrayIndexOutOfBoundsException), and
  // assignSolution(int) of a priority search without a solution assigned a row of null domains
  // (NullPointerException); a number beyond the solutions read past the records.
  @Test
  void solutionAccessorsAnswerWithoutTheAskedSolution() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 5);
    IntVar cost = new IntVar(store, "cost", -5, 0);
    store.impose(new XplusYeqC(x, cost, 0));
    DepthFirstSearch<IntVar> label = new DepthFirstSearch<>();
    label.setPrintInfo(false);
    assertThat(
            label.labeling(
                store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()), cost))
        .isTrue();
    assertThat(label.getSolutionListener().solutionsNo()).isEqualTo(6);
    assertThat(((IntDomain) label.getSolution()[0]).value()).isEqualTo(5);
    assertThat(label.getSolution(1)).isNull();
    assertThat(label.getSolution(7)).isNull();

    for (boolean record : new boolean[] {false, true}) {
      for (boolean consistent : new boolean[] {false, true}) {
        Store s = new Store();
        IntVar a = new IntVar(s, "a", 0, 2);
        IntVar b = new IntVar(s, "b", 0, 2);
        if (!consistent) {
          s.impose(new XneqY(a, a));
        }
        DepthFirstSearch<IntVar> first = new DepthFirstSearch<>();
        first.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {a}, null, new IndomainMin<>()));
        first.setPrintInfo(false);
        DepthFirstSearch<IntVar> second = new DepthFirstSearch<>();
        second.setSelectChoicePoint(
            new SimpleSelect<>(new IntVar[] {b}, null, new IndomainMin<>()));
        second.setPrintInfo(false);
        @SuppressWarnings("unchecked")
        DepthFirstSearch<IntVar>[] searches = new DepthFirstSearch[] {first, second};
        PrioritySearch<IntVar> priority = new PrioritySearch<>(new IntVar[] {a, b}, null, searches);
        priority.setPrintInfo(false);
        priority.getSolutionListener().recordSolutions(record);
        assertThat(priority.labeling(s)).isEqualTo(consistent);
        int n = priority.getSolutionListener().solutionsNo();
        assertThat(n).isEqualTo(consistent ? 1 : 0);
        s.setLevel(s.level + 1);
        if (record || !consistent) {
          // a search that keeps only its last solution assigns that one for any number
          assertThat(priority.assignSolution(n)).isFalse();
        }
        assertThat(priority.getSolution(n + 1)).isNull();
        if (!consistent) {
          assertThat(priority.assignSolution(0)).isFalse();
          assertThat(priority.getSolutionListener().assignSolution(s, 0)).isFalse();
          assertThat(priority.getSolution()).isNull();
        }
        s.removeLevel(s.level);
        s.setLevel(s.level - 1);
      }
    }
  }

  @Test
  void oldCumulativeAnswersSatisfiedOnFixedTasks() {
    // consistency() dropped the profiles that satisfied() read, so satisfied() always threw
    // IllegalStateException, also after consistency() and with every task fixed
    Store store = new Store();
    IntVar[] starts = {new IntVar(store, "s0", 0, 0), new IntVar(store, "s1", 1, 1)};
    IntVar[] durations = {new IntVar(store, "d0", 2, 2), new IntVar(store, "d1", 2, 2)};
    IntVar[] resources = {new IntVar(store, "r0", 1, 1), new IntVar(store, "r1", 1, 1)};
    org.jacop.constraints.Cumulative capacity =
        new org.jacop.constraints.Cumulative(
            starts, durations, resources, new IntVar(store, "c", 3, 3), true, true, false);
    org.jacop.constraints.Cumulative peak =
        new org.jacop.constraints.Cumulative(
            starts, durations, resources, new IntVar(store, "p", 0, 5), true, true);
    store.impose(capacity);
    store.impose(peak);
    assertThat(store.consistency()).isTrue();
    assertThat(capacity.satisfied()).isTrue();
    assertThat(peak.satisfied()).isTrue();
  }

  @Test
  void oldCumulativeWithoutProfileRejectsAnOverload() {
    // without doProfile only edge finding ran, which never compared fixed tasks with the limit:
    // two tasks of resource 2 at the same time were accepted under limit 3, and a task of
    // resource 2 under limit 1
    for (boolean edgeFinding : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar[] starts = {new IntVar(store, "s0", 0, 0), new IntVar(store, "s1", 0, 0)};
      IntVar[] durations = {new IntVar(store, "d0", 1, 1), new IntVar(store, "d1", 1, 1)};
      IntVar[] resources = {new IntVar(store, "r0", 2, 2), new IntVar(store, "r1", 2, 2)};
      store.impose(
          new org.jacop.constraints.Cumulative(
              starts, durations, resources, new IntVar(store, "c", 3, 3), edgeFinding, false));
      assertThat(store.consistency()).isFalse();

      Store single = new Store();
      IntVar[] start = {new IntVar(single, "s", 5, 5)};
      IntVar[] duration = {new IntVar(single, "d", 1, 1)};
      IntVar[] resource = {new IntVar(single, "r", 0, 2)};
      single.impose(
          new org.jacop.constraints.Cumulative(
              start, duration, resource, new IntVar(single, "c", 1, 1), edgeFinding, false, false));
      assertThat(single.consistency()).isTrue();
      assertThat(resource[0].max()).isEqualTo(1);
    }
  }

  @Test
  void networkFlowStructureArcWithFixedFlowIsRestored() {
    // an arc of a domain structure whose flow variable became fixed left the network without
    // leaving the structure, so putting it back on backtracking counted one ungrounded arc too
    // many and the next event read past the arcs (ArrayIndexOutOfBoundsException)
    int[] expected = {7, 5, 3};
    for (org.jacop.constraints.netflow.DomainStructure.Behavior behavior :
        org.jacop.constraints.netflow.DomainStructure.Behavior.values()) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 2);
      IntVar y = new IntVar(store, "y", 0, 2);
      IntVar s = new IntVar(store, "s", 0, 2);
      NetworkBuilder net = new NetworkBuilder(new IntVar(store, "cost", -10, 10));
      Node a = net.addNode("a", 0);
      Node b = net.addNode("b", 0);
      org.jacop.constraints.netflow.simplex.Arc arc = net.addArc(a, b, 1, x);
      net.addArc(b, a, 1, y);
      net.handlerList.add(
          new org.jacop.constraints.netflow.DomainStructure(
              s,
              new IntDomain[] {new IntervalDomain(1, 1)},
              new org.jacop.constraints.netflow.simplex.Arc[] {arc},
              behavior));
      store.impose(new NetworkFlow(net));
      // s = 1 iff the arc is at its upper flow 2, s != 1 iff it is at its lower flow 0, as the
      // behavior asks
      assertThat(countAllSolutions(store, new IntVar[] {x, s, y}))
          .as("%s", behavior)
          .isEqualTo(expected[behavior.ordinal()]);
    }
  }

  @Test
  void networkFlowWithoutCostVariableUsesZeroCost() {
    // a builder without a cost variable put null into the scope (NullPointerException on
    // imposition) instead of the zero cost variable that imposition meant to add
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 2);
    IntVar y = new IntVar(store, "y", 0, 3);
    NetworkBuilder net = new NetworkBuilder();
    Node a = net.addNode("a", 0);
    Node b = net.addNode("b", 0);
    net.addArc(a, b, 0, x);
    net.addArc(b, a, 0, y);
    store.impose(new NetworkFlow(net));
    assertThat(store.consistency()).isTrue();
    assertThat(y.max()).isEqualTo(2);
    assertThat(countAllSolutions(store, new IntVar[] {x, y})).isEqualTo(3);
  }

  @Test
  void networkFlowKeepsTheFlowOfAnArcGroundedByItsStructure() {
    // restoring the arc of a changed weight variable set its bounds from its flow variable also
    // while the arc was deleted, so an arc grounded by its structure at a flow inside its bounds
    // came back from a deeper level with other bounds and the wrong flow: after s = 3 had
    // grounded y, s = 4 was accepted with y = 1 (outside the domain of y's arc)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1, 0);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar w = new IntVar(store, "w", -1, 2);
    w.domain.subtractAdapt(1);
    IntVar s = new IntVar(store, "s", 0, 4);
    s.domain.subtractAdapt(2);
    IntVar cost = new IntVar(store, "cost", -60, 60);
    NetworkBuilder net = new NetworkBuilder(cost);
    Node a = net.addNode("a", 0);
    Node b = net.addNode("b", 0);
    net.addArc(a, b, -1, 0, 1);
    org.jacop.constraints.netflow.simplex.Arc ax = net.addArc(b, a, 2, x);
    org.jacop.constraints.netflow.simplex.Arc ay = net.addArc(b, a, w, y);
    IntervalDomain dx = new IntervalDomain(0, 1);
    dx.unionAdapt(4, 4);
    IntervalDomain dy = new IntervalDomain(0, 1);
    dy.unionAdapt(3, 3);
    net.handlerList.add(
        new org.jacop.constraints.netflow.DomainStructure(
            s, new IntDomain[] {dx, dy}, new org.jacop.constraints.netflow.simplex.Arc[] {ax, ay}));
    store.impose(new NetworkFlow(net));
    // s in {0, 1}: x = 0, y = 1; s = 3: x = -1, y = 1; s = 4: x = 0, y = 0; each with three w
    assertThat(countAllSolutions(store, new IntVar[] {x, y, w, s, cost})).isEqualTo(12);
  }

  @Test
  void networkFlowImposedAfterAFlowIsNarrowedKeepsItsStructure() {
    // imposition set the bounds of every arc from the current domain of its flow variable, so a
    // structure arc whose flow was fixed before the imposition counted that flow as its upper
    // bound: x = 0 then made the arc active and s = 0 was accepted, as if x = 1
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar y = new IntVar(store, "y", 0, 1);
    IntVar s = new IntVar(store, "s", 0, 3);
    NetworkBuilder net = new NetworkBuilder(new IntVar(store, "cost", -10, 10));
    Node a = net.addNode("a", 0);
    Node b = net.addNode("b", 0);
    org.jacop.constraints.netflow.simplex.Arc arc = net.addArc(a, b, 0, x);
    net.addArc(b, a, 0, y);
    net.handlerList.add(
        new org.jacop.constraints.netflow.DomainStructure(
            s,
            new IntDomain[] {new IntervalDomain(0, 0)},
            new org.jacop.constraints.netflow.simplex.Arc[] {arc}));
    store.impose(new XeqC(x, 0));
    assertThat(store.consistency()).isTrue();
    store.impose(new NetworkFlow(net));
    assertThat(store.consistency()).isTrue();
    assertThat(s.min()).isEqualTo(1);
    assertThat(countAllSolutions(store, new IntVar[] {x, y, s})).isEqualTo(3);
  }

  @Test
  void fsmTransformationsKeepEveryTransitionBetweenTwoStates() {
    // the outgoing arcs of a state were kept per successor, so of two transitions to the same
    // successor only the last one read survived, and a SmallDenseDomain label threw a
    // ClassCastException
    for (boolean dense : new boolean[] {false, true}) {
      FsmState q = new FsmState();
      Fsm fsm = new Fsm();
      fsm.initState = q;
      fsm.allStates.add(q);
      fsm.finalStates.add(q);
      IntDomain zero = dense ? new SmallDenseDomain(0, 0) : new IntervalDomain(0, 0);
      q.addTransition(new FsmTransition(zero, q));
      q.addTransition(new FsmTransition(new IntervalDomain(3, 3), q));
      Store store = new Store();
      IntVar[] x = {new IntVar(store, "x0", 0, 3), new IntVar(store, "x1", 0, 3)};
      assertThat(fsm.transformIntoTuples(x)).hasNumberOfRows(4);
      Store first = new Store();
      IntVar[] y = {new IntVar(first, "y0", 0, 3), new IntVar(first, "y1", 0, 3)};
      first.impose(new ExtensionalSupportMdd(fsm.transformIntoMdd(y)));
      assertThat(countAllSolutions(first, y)).isEqualTo(4);
      Store second = new Store();
      IntVar[] z = {new IntVar(second, "z0", 0, 3), new IntVar(second, "z1", 0, 3)};
      second.impose(new ExtensionalSupportMdd(fsm.transformDirectlyIntoMdd(z)));
      assertThat(countAllSolutions(second, z)).isEqualTo(4);
    }
  }

  @Test
  void fsmDirectMddKeepsTheWordsOfANondeterministicAutomaton() {
    // the direct construction gave each value of a state one successor, so of a value leading
    // to two states (as after Fsm.union) only one path stayed in the diagram
    FsmState q0 = new FsmState();
    FsmState q1 = new FsmState();
    FsmState q2 = new FsmState();
    FsmState q3 = new FsmState();
    Fsm fsm = new Fsm();
    fsm.initState = q0;
    fsm.allStates.addAll(List.of(q0, q1, q2, q3));
    fsm.finalStates.add(q3);
    q0.addTransition(new FsmTransition(new IntervalDomain(0, 1), q1));
    q0.addTransition(new FsmTransition(new IntervalDomain(0, 0), q2));
    q1.addTransition(new FsmTransition(new IntervalDomain(0, 0), q3));
    q2.addTransition(new FsmTransition(new IntervalDomain(1, 1), q3));
    // words 00, 10 and 01
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    store.impose(new ExtensionalSupportMdd(fsm.transformDirectlyIntoMdd(x)));
    assertThat(countAllSolutions(store, x)).isEqualTo(3);
  }

  @Test
  void mddReducedAgainKeepsItsTuples() {
    // the reduction walked the diagram as a tree, so a node shared by two parents, as in a
    // reduced diagram or one built by Fsm.transformDirectlyIntoMdd, was found equal to itself
    // on its second visit and removed
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 0, 2)};
    Mdd mdd = new Mdd(x, new int[][] {{0, 1}, {1, 1}, {2, 0}});
    mdd.reduce();
    store.impose(new ExtensionalSupportMdd(mdd));
    assertThat(countAllSolutions(store, x)).isEqualTo(3);
  }

  @Test
  void constraintOverTwoViewsOfOneVariableReachesItsFixpoint() {
    // the constraint whose pruning of a view changed the base was not queued again, so it did not
    // see the change of its other variable of the same base: x < y over x = y = u stopped at u = 1
    Store store = new Store();
    IntVar u = new IntVar(store, "u", 0, 2);
    store.impose(new XltY(new AffineView(store, "x", u, 1, 0), u));
    assertThat(store.consistency()).isFalse();

    // x + y = z over x = -2*u0, y = -2*u1 - 1 and z = u1 holds only at u0 = 1, u1 = -1
    store = new Store();
    IntVar u0 = new IntVar(store, "u0", -1, 1);
    IntVar u1 = new IntVar(store, "u1", -1, 1);
    store.impose(
        new XplusYeqZ(
            new AffineView(store, "x", u0, -2, 0), new AffineView(store, "y", u1, -2, -1), u1));
    assertThat(countAllSolutions(store, new IntVar[] {u0, u1})).isEqualTo(1);
  }

  @Test
  void lexChainOverTwoViewsOfOneVariableSeesTheRepetition() {
    // repeated variables were found by identity only, so x = u - 1 and y = u - 1 were taken for two
    // variables and [x] <lex [y] stopped short of its fixpoint at the root and accepted u = 2
    Store store = new Store();
    IntVar u = new IntVar(store, "u", 1, 3);
    IntVar x = new AffineView(store, "x", u, 1, -1);
    IntVar y = new AffineView(store, "y", u, 1, -1);
    store.impose(new LexChain(new IntVar[][] {{x}, {y}}, true));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void amongCountsAVariableThatItsPruningOfAViewDecided() {
    // with n = 1 - u2 and x1 = u2 + 1 in the list, the pruning of n decided x1 inside the set while
    // the variables left were pruned outside it, and x1 was never counted
    int expected = 0;
    for (int v0 = 0; v0 <= 4; v0++) {
      for (int v1 = -4; v1 <= 0; v1++) {
        for (int v2 = 0; v2 <= 1; v2++) {
          int count = 0;
          for (int value : new int[] {v0, v2 + 1, v2 + 2, -v1}) {
            count += value <= 1 ? 1 : 0;
          }
          expected += count == 1 - v2 ? 1 : 0;
        }
      }
    }
    Store store = new Store();
    IntVar u0 = new IntVar(store, "u0", 0, 4);
    IntVar u1 = new IntVar(store, "u1", -4, 0);
    IntVar u2 = new IntVar(store, "u2", 0, 1);
    IntVar[] list = {
      u0,
      new AffineView(store, "x1", u2, 1, 1),
      new AffineView(store, "x2", u2, 1, 2),
      new AffineView(store, "x3", u1, -1, 0)
    };
    store.impose(new Among(list, new IntervalDomain(0, 1), new AffineView(store, "n", u2, -1, 1)));
    assertThat(countAllSolutions(store, new IntVar[] {u0, u1, u2})).isEqualTo(expected);
  }

  @Test
  void amongVarRejectsTwoViewsOfOneVariable() {
    // AmongVar does not take a variable twice; a view and its base, or two views of one base,
    // change
    // together within a pass and lost solutions (y0 = 1 - u and y1 = -1 - u)
    Store store = new Store();
    IntVar u = new IntVar(store, "u", -3, -1);
    IntVar[] x = {new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 0, 2)};
    IntVar[] y = {new AffineView(store, "y0", u, -1, 1), new AffineView(store, "y1", u, -1, -1)};
    IntVar n = new IntVar(store, "n", 0, 2);
    assertThatThrownBy(() -> new AmongVar(x, y, n)).isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new AmongVar(x, new IntVar[] {u, y[0]}, n))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void knapsackRejectsAQuantityOfTheBaseOfAnotherOfItsVariables() {
    // a quantity that is a view of the capacity's base, or two quantities of one base, changed
    // together inside the constraint's pruning and broke its tree of items
    // (IllegalStateException "Sum of profits for the tree does not reflect the quantity variables")
    Store store = new Store();
    IntVar u = new IntVar(store, "u", -2, 0);
    IntVar q = new AffineView(store, "q", u, -1, 0);
    IntVar other = new IntVar(store, "other", 0, 2);
    IntVar capacity = new AffineView(store, "capacity", u, -1, 1);
    IntVar profit = new IntVar(store, "profit", 0, 10);
    assertThatThrownBy(
            () ->
                new Knapsack(
                    new int[] {1, 1}, new int[] {1, 1}, new IntVar[] {q, other}, capacity, profit))
        .isInstanceOf(IllegalArgumentException.class);
    IntVar w = new IntVar(store, "w", 0, 10);
    assertThatThrownBy(
            () -> new Knapsack(new int[] {1, 1}, new int[] {1, 1}, new IntVar[] {q, u}, w, profit))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void layeredGraphConstraintsRejectTwoVariablesOfOneViewFamily() {
    // the pruning of one level changed another level of the same base, which the constraint does
    // not see while it prunes: over [u, w, 2 - u] the table accepted u = 1, w = 1, a tuple it does
    // not hold, and the automaton accepted the word 0 -1 0 over [-u, -u - 1, u]
    Store store = new Store();
    IntVar u = new IntVar(store, "u", 0, 2);
    IntVar w = new IntVar(store, "w", 0, 1);
    IntVar v = new AffineView(store, "v", u, -1, 2);
    assertThatThrownBy(
            () ->
                new ExtensionalSupportMdd(
                    new IntVar[] {u, w, v}, new int[][] {{1, 1, 2}, {2, 1, 1}, {2, 1, 2}}))
        .isInstanceOf(IllegalArgumentException.class);

    IntVar y = new IntVar(store, "y", -1, 0);
    IntVar x0 = new AffineView(store, "x0", y, -1, 0);
    IntVar x1 = new AffineView(store, "x1", y, -1, -1);
    FsmState q0 = new FsmState();
    FsmState q1 = new FsmState();
    Fsm fsm = new Fsm();
    fsm.initState = q0;
    fsm.allStates.add(q0);
    fsm.allStates.add(q1);
    fsm.finalStates.add(q0);
    IntervalDomain evenValues = new IntervalDomain(0, 0);
    evenValues.unionAdapt(2, 2);
    q0.addTransition(new FsmTransition(evenValues, q0));
    q0.addTransition(new FsmTransition(new IntervalDomain(-1, -1), q1));
    q1.addTransition(new FsmTransition(new IntervalDomain(-1, -1), q0));
    q1.addTransition(new FsmTransition(evenValues, q1));
    assertThatThrownBy(() -> new Regular(fsm, new IntVar[] {x0, x1, y}))
        .isInstanceOf(IllegalArgumentException.class);
    // a fixed view of the base of another variable changes nothing
    IntVar f = new IntVar(store, "f", 1, 1);
    store.impose(
        new Regular(
            fsm,
            new IntVar[] {
              new AffineView(store, "g", f, 1, 0), new AffineView(store, "h", f, 2, 0)
            }));
  }

  @Test
  void costRegularsRejectTwoVariablesOfOneViewFamily() {
    // the pruning of one variable changed another of the same base, which the constraint does not
    // see while it prunes: with cost = 2 - x1 the word 1 1 of cost 0 was accepted with cost 1
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    int[][] transition = {{0, 1, 0}, {0, 0, 0}};
    int[][] costs = {{2, 0, 2}, {1, 0, 0}};
    IntVar cost = new AffineView(store, "cost", x[1], -1, 2);
    assertThatThrownBy(() -> new CostRegular(x, transition, 0, 0, new int[] {0}, costs, cost))
        .isInstanceOf(IllegalArgumentException.class);
    IntVar[] y = {x[0], new AffineView(store, "y1", x[0], -1, 1)};
    IntVar free = new IntVar(store, "free", 0, 10);
    assertThatThrownBy(() -> new CostRegular(y, transition, 0, 0, new int[] {0}, costs, free))
        .isInstanceOf(IllegalArgumentException.class);
    int[][][] resources = {costs, costs};
    assertThatThrownBy(
            () ->
                new MultiCostRegular(
                    x, transition, 0, 0, new int[] {0}, resources, new IntVar[] {free, cost}))
        .isInstanceOf(IllegalArgumentException.class);
    IntVar other = new IntVar(store, "other", 0, 10);
    assertThatThrownBy(
            () ->
                new MultiCostRegular(
                    y, transition, 0, 0, new int[] {0}, resources, new IntVar[] {free, other}))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void compactTablesRejectTwoVariablesOfOneViewFamily() {
    // the pruning of one column changed another column of the same base, which the table does not
    // see while it prunes: over [u + 1, u] with u in {-1, 1} the negative table failed although
    // u = -1 gives the allowed tuple (0, -1), and the reified table accepted non-solutions
    Store store = new Store();
    IntVar u = new IntVar(store, "u", -1, 1);
    u.domain.subtractAdapt(0);
    IntVar x = new AffineView(store, "x", u, 1, 1);
    int[][] forbidden = {{-1, 0}, {0, 1}, {1, -1}, {2, -1}, {2, 1}, {2, 2}};
    assertThatThrownBy(() -> new NegativeTable(new IntVar[] {x, u}, forbidden))
        .isInstanceOf(IllegalArgumentException.class);
    IntVar w = new IntVar(store, "w", 0, 1);
    IntVar b = new AffineView(store, "b", w, -1, 1);
    int[][] tuples = {{0, 0}, {1, 1}};
    assertThatThrownBy(() -> new TableReified(new IntVar[] {x, w}, tuples, b))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new TableReified(new IntVar[] {x, u}, tuples, new IntVar(store, 0, 1)))
        .isInstanceOf(IllegalArgumentException.class);
  }

  @Test
  void hybridTableRejectsTwoVariablesOfOneViewFamily() {
    // the pruning of one column changed another column of the same base, which the table does not
    // see while it prunes: over [1 - u, u] it accepted u = 0, x = 1, which no tuple allows
    Store store = new Store();
    IntVar u = new IntVar(store, "u", -1, 2);
    IntVar x = new AffineView(store, "x", u, -1, 1);
    Restriction[][] tuples = {
      {Restriction.le(0), Restriction.eq(-1)},
      {Restriction.eq(1), Restriction.eq(-1)},
      {Restriction.eq(-1), Restriction.eq(0)}
    };
    assertThatThrownBy(() -> new HybridTable(new IntVar[] {x, u}, tuples))
        .isInstanceOf(IllegalArgumentException.class);
    HybridTable other =
        new HybridTable(new IntVar[] {new IntVar(store, 0, 1), new IntVar(store, 0, 1)}, tuples);
    IntVar y = new AffineView(store, "y", u, 2, 0);
    assertThatThrownBy(() -> new HybridTable(new IntVar[] {x, y}, other))
        .isInstanceOf(IllegalArgumentException.class);
  }

  // returnSolution(), toString(), printAllSolutions() and getParentSolution(0) of a search without
  // a
  // solution read solutions[-1] (recording), a row of null domains (not recording) or
  // parentSolutionNo[-1], and threw instead of answering
  @Test
  void solutionListenerAnswersWithoutASolution() {
    for (boolean record : new boolean[] {false, true}) {
      Store s = new Store();
      IntVar a = new IntVar(s, "a", 0, 2);
      s.impose(new XneqY(a, a));
      DepthFirstSearch<IntVar> label = new DepthFirstSearch<>();
      label.setPrintInfo(false);
      label.getSolutionListener().recordSolutions(record);
      assertThat(label.labeling(s, new SimpleSelect<>(new IntVar[] {a}, null, new IndomainMin<>())))
          .isFalse();
      SimpleSolutionListener<IntVar> listener =
          (SimpleSolutionListener<IntVar>) label.getSolutionListener();
      assertThat(listener.solutionsNo()).isZero();
      assertThat(listener.returnSolution()).isNull();
      assertThat(listener.toString()).isEqualTo("\nSolution : []\n");
      assertThat(label.toStringFull()).contains("Solution : []");
      listener.printAllSolutions();
      assertThat(listener.getParentSolution(0)).isEqualTo(-1);
    }
    SimpleSolutionListener<IntVar> fresh = new SimpleSolutionListener<>();
    fresh.recordSolutions(true);
    fresh.printAllSolutions();
    assertThat(fresh.returnSolution()).isNull();
    assertThat(fresh.toString()).isEqualTo("\nSolution : []\n");
  }

  // the complement of a domain ends at MIN_INT..MAX_INT, and a variable keeps values beyond them
  // (1b3da3430): Not(In(x, {5})), Values and CountValues pruned with a complement and removed them
  // all, failing on x = MAX_INT + 1..MAX_INT + 10
  @Test
  void complementPruningKeepsValuesBeyondTheIntRange() {
    int[][] ranges = {
      {IntDomain.MAX_INT + 1, IntDomain.MAX_INT + 10},
      {IntDomain.MIN_INT - 10, IntDomain.MIN_INT - 1},
      {IntDomain.MAX_INT - 2, IntDomain.MAX_INT + 3}
    };
    for (int[] r : ranges) {
      for (int kind = 0; kind < 4; kind++) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", r[0], r[1]);
        if (kind == 3) {
          // a counted value in x, so that the rest of CountValues has to remove it
          x.addDom(new IntervalDomain(5, 5));
        }
        switch (kind) {
          case 0 -> store.impose(new Not(new In(x, new IntervalDomain(5, 5))));
          case 1 -> store.impose(new Values(new IntVar[] {x}, new IntVar(store, 1, 1)));
          case 2 ->
              store.impose(
                  new Values(
                      new IntVar[] {x, new IntVar(store, "y", r[0], r[0])},
                      new IntVar(store, 2, 2)));
          default ->
              store.impose(
                  new CountValues(
                      new IntVar[] {x, new IntVar(store, "y", 7, 7)},
                      new IntVar[] {new IntVar(store, 0, 0)},
                      new int[] {5}));
        }
        assertThat(store.consistency()).as("kind " + kind + " " + x).isTrue();
        int expectedMin = kind == 2 ? r[0] + 1 : r[0];
        assertThat(x.min()).as("kind " + kind).isEqualTo(expectedMin);
        assertThat(x.max()).as("kind " + kind).isEqualTo(r[1]);
        assertThat(x.getSize()).as("kind " + kind).isEqualTo(r[1] - expectedMin + 1);
      }
    }
  }

  @Test
  void regularTakesTheStatesThatAreNotInAllStates() {
    // a final state reached by a transition but not added to allStates kept its global id when
    // Fsm.resize numbered allStates: Regular threw ArrayIndexOutOfBoundsException (the Scala DSL
    // builds such automata with init and addFinalStates)
    for (int mode = 0; mode < 3; mode++) {
      Fsm fsm = new Fsm();
      FsmState s0 = new FsmState();
      FsmState s1 = new FsmState();
      fsm.initState = s0;
      fsm.allStates.add(s0);
      fsm.finalStates.add(s1);
      s0.addTransition(new FsmTransition(new IntervalDomain(1, 1), s1));
      s1.addTransition(new FsmTransition(new IntervalDomain(2, 2), s1));
      Store store = new Store();
      IntVar[] x = {new IntVar(store, "x0", 0, 2), new IntVar(store, "x1", 0, 2)};
      if (mode == 0) {
        store.impose(new Regular(fsm, x));
      } else if (mode == 1) {
        store.imposeDecomposition(new Regular(fsm, x));
      } else {
        store.impose(new ExtensionalSupportMdd(fsm.transformIntoMdd(x)));
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      search.getSolutionListener().searchAll(true);
      search.getSolutionListener().recordSolutions(true);
      assertThat(search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>())))
          .as("mode " + mode)
          .isTrue();
      // the only word of length 2 is 1 2
      assertThat(search.getSolutionListener().solutionsNo()).as("mode " + mode).isEqualTo(1);
      assertThat(x[0].value()).isEqualTo(1);
      assertThat(x[1].value()).isEqualTo(2);
    }
  }

  @Test
  void cumulativeUnaryWithoutProfileAndEdgeFindingRejectsAnOverload() {
    // with doProfile and doEdgeFind false no rule ran, so two fixed tasks at the same time on a
    // unary resource were accepted; the optional variant also with the optional overload off
    for (int kind = 0; kind < 3; kind++) {
      Store store = new Store();
      IntVar[] starts = {new IntVar(store, "s0", 0, 0), new IntVar(store, "s1", 1, 1)};
      IntVar[] durations = {new IntVar(store, "d0", 2, 2), new IntVar(store, "d1", 1, 1)};
      IntVar[] resources = {new IntVar(store, "r0", 1, 1), new IntVar(store, "r1", 1, 1)};
      IntVar limit = new IntVar(store, "limit", 1, 1);
      IntVar[] present = {new IntVar(store, "o0", 1, 1), new IntVar(store, "o1", 1, 1)};
      if (kind == 0) {
        store.impose(new CumulativeUnary(starts, durations, resources, limit, false, false));
      } else {
        CumulativeUnaryOptional c =
            new CumulativeUnaryOptional(starts, durations, resources, limit, present, false, false);
        c.doOptionalOverload(kind == 2);
        store.impose(c);
      }
      assertThat(store.consistency()).as("kind " + kind).isFalse();

      // an absent task or one of use 0 may overlap
      Store free = new Store();
      IntVar[] s = {new IntVar(free, "s0", 0, 0), new IntVar(free, "s1", 1, 1)};
      IntVar[] d = {new IntVar(free, "d0", 2, 2), new IntVar(free, "d1", 1, 1)};
      IntVar[] r = {new IntVar(free, "r0", 1, 1), new IntVar(free, "r1", 0, 1)};
      IntVar[] o = {new IntVar(free, "o0", 1, 1), new IntVar(free, "o1", 0, 1)};
      IntVar l = new IntVar(free, "limit", 1, 1);
      if (kind == 0) {
        free.impose(new CumulativeUnary(s, d, r, l, false, false));
      } else {
        CumulativeUnaryOptional c = new CumulativeUnaryOptional(s, d, r, l, o, false, false);
        c.doOptionalOverload(kind == 2);
        free.impose(c);
      }
      assertThat(free.consistency()).as("kind " + kind).isTrue();
    }
  }

  @Test
  void extensionalSupportStrRejectsTwoVariablesOfOneViewFamily() {
    // the constraint keeps the domains of its variables between calls and does not see the
    // changes of its own pruning: over [u, 1 - u, u + 1] it threw ArrayIndexOutOfBoundsException
    Store store = new Store();
    IntVar u = new IntVar(store, "u", -1, 2);
    IntVar x = new AffineView(store, "x", u, -1, 1);
    IntVar y = new AffineView(store, "y", u, 1, 1);
    int[][] tuples = {{0, -1, 0}, {1, 0, -1}};
    assertThatThrownBy(() -> new ExtensionalSupportStr(new IntVar[] {u, x, y}, tuples))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(() -> new ExtensionalSupportStr(new IntVar[] {x, y}, new int[][] {{0, 1}}))
        .isInstanceOf(IllegalArgumentException.class);
    // a fixed view of a fixed base is accepted
    IntVar c = new IntVar(store, "c", 3, 3);
    IntVar d = new AffineView(store, "d", c, 2, 0);
    store.impose(new ExtensionalSupportStr(new IntVar[] {c, d, u}, new int[][] {{3, 6, 1}}));
    assertThat(store.consistency()).isTrue();
    assertThat(u.value()).isEqualTo(1);
  }

  @Test
  void networkFlowKeepsTheSolutionsOfAFlowThatIsAlsoAStructureVariable() {
    // x3 is the flow of an arc and the variable of the structure of another arc (x3 = 3 makes it
    // active, at its upper flow 2): the solution x3 = 3 was lost
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 2);
    IntVar x1 = new IntVar(store, "x1", 1, 3);
    IntVar x2 = new IntVar(store, "x2", 0, 1);
    IntVar x3 = new IntVar(store, "x3", 1, 3);
    IntVar cost = new IntVar(store, "cost", -20, 20);
    NetworkBuilder net = new NetworkBuilder(cost);
    Node a = net.addNode("a", 0);
    Node b = net.addNode("b", 0);
    org.jacop.constraints.netflow.simplex.Arc arc = net.addArc(b, a, 0, x0);
    net.addArc(b, a, 2, x1);
    net.addArc(b, a, 0, x2);
    net.addArc(a, b, -2, x3);
    net.handlerList.add(
        new org.jacop.constraints.netflow.DomainStructure(
            x3,
            new IntDomain[] {new IntervalDomain(3, 3)},
            new org.jacop.constraints.netflow.simplex.Arc[] {arc},
            org.jacop.constraints.netflow.DomainStructure.Behavior.PRUNE_ACTIVE));
    store.impose(new NetworkFlow(net));
    // x0 + x1 + x2 = x3, and x3 = 3 forces x0 = 2: (1, 1, 0, 2) and (2, 1, 0, 3)
    assertThat(countAllSolutions(store, new IntVar[] {x0, x1, x2, x3, cost})).isEqualTo(2);
  }

  @Test
  void elementIntegerKeepsConstantsBeyondTheDomainRange() {
    // a variable keeps values beyond MIN_INT..MAX_INT, but the positions holding such constants
    // were removed from the index: no solution was left
    int top = IntDomain.MAX_INT;
    Store store = new Store();
    IntVar i = new IntVar(store, "i", 1, 3);
    IntVar v = new IntVar(store, "v", top + 1, top + 3);
    store.impose(new ElementInteger(i, new int[] {top + 2, 5, top + 1}, v, 0));
    assertThat(countAllSolutions(store, new IntVar[] {i, v})).isEqualTo(2);
  }

  @Test
  void elementKeepsIndexValuesBeyondTheDomainRange() {
    // the index lost its values beyond MIN_INT..MAX_INT when the unsupported positions were
    // removed through the complement, which ends at MIN_INT..MAX_INT
    int top = IntDomain.MAX_INT;
    for (int kind = 0; kind < 3; kind++) {
      Store store = new Store();
      IntVar i = new IntVar(store, "i", top + 1, top + 3);
      IntVar v = new IntVar(store, "v", 1, 2);
      int[] list = {1, 2, 3};
      IntVar[] vars = {new IntVar(store, 1, 1), new IntVar(store, 2, 2), new IntVar(store, 3, 3)};
      store.impose(
          switch (kind) {
            case 0 -> new ElementInteger(i, list, v, top);
            case 1 -> new ElementIntegerFast(i, list, v, top);
            default -> new ElementVariableFast(i, vars, v, top);
          });
      assertThat(countAllSolutions(store, new IntVar[] {i, v})).as("kind %d", kind).isEqualTo(2);
    }
  }

  @Test
  void elementVariableFastKeepsTheValueMinValue() {
    // Integer.MIN_VALUE marked a position without support, so a position whose only common value
    // with the value variable is Integer.MIN_VALUE was removed from the index
    int bottom = Integer.MIN_VALUE;
    Store store = new Store();
    IntVar i = new IntVar(store, "i", 1, 2);
    IntVar v = new IntVar(store, "v", bottom, bottom + 3);
    IntVar a = new IntVar(store, "a", bottom, bottom);
    a.addDom(bottom + 5, bottom + 6);
    IntVar b = new IntVar(store, "b", bottom + 2, bottom + 3);
    store.impose(new ElementVariableFast(i, new IntVar[] {a, b}, v, 0));
    assertThat(countAllSolutions(store, new IntVar[] {i, v, a, b})).isEqualTo(8);
  }

  @Test
  void networkFlowStructureKeepsValuesBeyondMaxInt() {
    // the structure removed the values of an arc's domain through its complement, which ends at
    // MIN_INT..MAX_INT, so a structure variable beyond MAX_INT lost its other values as well
    int top = IntDomain.MAX_INT;
    int[] expected = {7, 5, 3};
    for (org.jacop.constraints.netflow.DomainStructure.Behavior behavior :
        org.jacop.constraints.netflow.DomainStructure.Behavior.values()) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 2);
      IntVar y = new IntVar(store, "y", 0, 2);
      IntVar s = new IntVar(store, "s", top, top + 2);
      NetworkBuilder net = new NetworkBuilder(new IntVar(store, "cost", -10, 10));
      Node a = net.addNode("a", 0);
      Node b = net.addNode("b", 0);
      org.jacop.constraints.netflow.simplex.Arc arc = net.addArc(a, b, 1, x);
      net.addArc(b, a, 1, y);
      net.handlerList.add(
          new org.jacop.constraints.netflow.DomainStructure(
              s,
              new IntDomain[] {new IntervalDomain(top + 1, top + 1)},
              new org.jacop.constraints.netflow.simplex.Arc[] {arc},
              behavior));
      store.impose(new NetworkFlow(net));
      assertThat(countAllSolutions(store, new IntVar[] {x, s, y}))
          .as("%s", behavior)
          .isEqualTo(expected[behavior.ordinal()]);
    }
  }

  @Test
  void seqPrecedeChainKeepsValuesOutsideTheChainBeyondMaxInt() {
    // the values outside the chain, of rank 0, were MIN_INT..MAX_INT without the chain, so the
    // values beyond MAX_INT were removed as if they broke the chain
    int top = IntDomain.MAX_INT;
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < x.length; i++) {
      x[i] = new IntVar(store, "x" + i, 1, 2);
      x[i].addDom(top + 1, top + 2);
    }
    store.impose(new SeqPrecedeChain(x, new int[] {1, 2}));
    // 64 tuples over {1, 2, top + 1, top + 2}, less the 28 where a 2 comes before every 1
    assertThat(countAllSolutions(store, x)).isEqualTo(36);
  }

  @Test
  void exitChildListenersOfAPrioritySearchStoppedAtItsSolutionLimitCountFromTheRootAgain() {
    // a priority search below a master search stops at its first solution with an exception; the
    // node of y = 1 (a discrepancy) was left open in Lds and the credit search, so at the next x
    // the solution y = 2, z = 1 was cut: 1 or 2 solutions instead of 3
    for (int kind = 0; kind < 2; kind++) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 1, 3);
      IntVar y = new IntVar(store, "y", 1, 2);
      IntVar z = new IntVar(store, "z", 1, 2);
      BooleanVar b1 = new BooleanVar(store, "b1");
      BooleanVar b2 = new BooleanVar(store, "b2");
      store.impose(new XneqY(y, z));
      store.impose(new Reified(new XeqC(y, 2), b1));
      store.impose(new Reified(new XeqC(z, 1), b2));
      store.impose(new XplusYgtC(b1, b2, 0));
      DepthFirstSearch<IntVar> sub = new DepthFirstSearch<>();
      sub.setSelectChoicePoint(new SimpleSelect<>(new IntVar[] {y, z}, null, new IndomainMin<>()));
      sub.setPrintInfo(false);
      if (kind == 0) {
        sub.setExitChildListener(new Lds<>(1));
      } else {
        CreditCalculator<IntVar> credit = new CreditCalculator<>(2, 0);
        sub.setExitChildListener(credit);
        sub.setConsistencyListener(credit);
        sub.setTimeOutListener(credit);
        sub.setExitListener(credit);
      }
      @SuppressWarnings("unchecked")
      DepthFirstSearch<IntVar>[] subs = new DepthFirstSearch[] {sub};
      PrioritySearch<IntVar> priority =
          new PrioritySearch<>(new IntVar[] {y}, new SmallestDomain<>(), subs);
      priority.setPrintInfo(false);
      DepthFirstSearch<IntVar> master = new DepthFirstSearch<>();
      master.setPrintInfo(false);
      master.addChildSearch(priority);
      master.getSolutionListener().searchAll(true);
      master.getSolutionListener().recordSolutions(false);
      master.labeling(store, new SimpleSelect<>(new IntVar[] {x}, null, new IndomainMin<>()));
      assertThat(master.getSolutionListener().solutionsNo()).as("kind " + kind).isEqualTo(3);
    }
  }

  @Test
  void networkFlowImposedAgainAfterItsLevelKeepsTheBoundsOfItsStructureArcs() {
    // x0 + x2 = x1; the structure on s makes the x2 arc active (x2 = 1) for s in {1, 3} and the x1
    // arc active (x1 = 2) for s in {0, 1, 3}. Imposed at level 2 under x2 = 0 (level 1), the
    // network was restored from x2 = 0 when level 2 went, and imposed again at the root it took
    // the structure arc of x2 for [0, 0] and lost x1 = 2
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", 0, 1);
    IntVar x1 = new IntVar(store, "x1", 1, 2);
    IntVar x2 = new IntVar(store, "x2", 0, 1);
    IntVar s = new IntVar(store, "s", 0, 3);
    IntVar cost = new IntVar(store, "cost", -20, 20);
    NetworkBuilder net = new NetworkBuilder(cost);
    Node a = net.addNode("a", 0);
    Node b = net.addNode("b", 0);
    net.addArc(a, b, -1, x0);
    org.jacop.constraints.netflow.simplex.Arc a1 = net.addArc(b, a, 2, x1);
    org.jacop.constraints.netflow.simplex.Arc a2 = net.addArc(a, b, -1, x2);
    IntDomain d2 = new IntervalDomain(1, 1);
    d2.unionAdapt(3, 3);
    IntDomain d1 = new IntervalDomain(0, 1);
    d1.unionAdapt(3, 3);
    net.handlerList.add(
        new org.jacop.constraints.netflow.DomainStructure(
            s,
            new IntDomain[] {d2, d1},
            new org.jacop.constraints.netflow.simplex.Arc[] {a2, a1},
            org.jacop.constraints.netflow.DomainStructure.Behavior.PRUNE_BOTH));
    NetworkFlow flow = new NetworkFlow(net);
    store.setLevel(1);
    x2.domain.in(1, x2, 0, 0);
    store.setLevel(2);
    store.impose(flow);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(2);
    store.setLevel(1);
    store.removeLevel(1);
    store.setLevel(0);
    store.impose(flow);
    // (x0, x1, x2, s, cost): (1, 2, 1, 1, 2), (1, 2, 1, 3, 2), (1, 1, 0, 2, 1)
    assertThat(countAllSolutions(store, new IntVar[] {x0, x1, x2, s, cost})).isEqualTo(3);
  }

  @Test
  void networkFlowRejectsAConstantArcWiderThanAnInt() {
    // -1..Integer.MAX_VALUE wrapped the residual capacity to a negative int, and the network of
    // x = f (f the flow of that arc) had no solution instead of the four of x
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    NetworkBuilder net = new NetworkBuilder();
    Node a = net.addNode("a", 0);
    Node b = net.addNode("b", 0);
    net.addArc(a, b, 0, x);
    assertThatThrownBy(() -> net.addArc(b, a, 0, -1, Integer.MAX_VALUE))
        .isInstanceOf(IllegalArgumentException.class);
    net.addArc(b, a, 0, 0, Integer.MAX_VALUE);
    store.impose(new NetworkFlow(net));
    assertThat(countAllSolutions(store, new IntVar[] {x})).isEqualTo(4);
  }

  /**
   * Max and Min started their bounds of the list from MIN_INT and MAX_INT, so a list below MIN_INT
   * (Max) or above MAX_INT (Min) gave the result variable the range MIN_INT..MAX_INT and failed.
   */
  @Test
  void maxAndMinKeepListsBeyondTheDomainRange() {
    int far = 600_000_000;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -far - 5, -far);
    IntVar y = new IntVar(store, "y", -far - 5, -far);
    IntVar max = new IntVar(store, "max", -far - 5, -far);
    store.impose(new Max(new IntVar[] {x, y}, max));
    assertThat(countAllSolutions(store, new IntVar[] {x, y, max})).isEqualTo(36);

    store = new Store();
    x = new IntVar(store, "x", far, far + 5);
    y = new IntVar(store, "y", far, far + 5);
    IntVar min = new IntVar(store, "min", far, far + 5);
    store.impose(new Min(new IntVar[] {x, y}, min));
    assertThat(countAllSolutions(store, new IntVar[] {x, y, min})).isEqualTo(36);
  }

  /**
   * HybridTable bounded the classes between its constants, and the shifted domain of a column
   * restriction, to MIN_INT..MAX_INT, so the values beyond that range belonged to no class: x != c
   * on x in MAX_INT + 1.. failed, and y = x + 1 or x = c accepted non-solutions.
   */
  @Test
  void hybridTableKeepsValuesBeyondTheDomainRange() {
    int far = 600_000_000;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", far, far + 5);
    IntVar y = new IntVar(store, "y", far, far + 5);
    store.impose(
        new HybridTable(
            new IntVar[] {x, y},
            new Restriction[][] {{Restriction.ne(far + 2), Restriction.any()}}));
    assertThat(countAllSolutions(store, new IntVar[] {x, y})).isEqualTo(30);

    store = new Store();
    x = new IntVar(store, "x", far, far + 5);
    y = new IntVar(store, "y", far, far + 5);
    store.impose(
        new HybridTable(
            new IntVar[] {x, y},
            new Restriction[][] {
              {Restriction.any(), Restriction.column(Restriction.Relation.EQ, 0, 1)},
              {Restriction.eq(far + 3), Restriction.any()}
            }));
    // y = x + 1 (5 pairs) or x = far + 3 (6 pairs), with one pair in both
    assertThat(countAllSolutions(store, new IntVar[] {x, y})).isEqualTo(10);
  }

  /**
   * LateCount failed when the last on-time start of a task that must be late lay at MAX_INT or
   * beyond, although the start can still exceed it up to the int range.
   */
  @Test
  void lateCountKeepsStartsBeyondTheDomainRange() {
    int[] counts = new int[2];
    int[] offsets = {0, 600_000_000};
    for (int k = 0; k < 2; k++) {
      int o = offsets[k];
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", o, o);
      x0.addDom(o + 2, o + 3);
      IntVar x1 = new IntVar(store, "x1", o, o + 3);
      IntVar x2 = new IntVar(store, "x2", o, o);
      x2.addDom(o + 2, o + 5);
      IntVar late = new IntVar(store, "late", 0, 3);
      IntVar[] starts = {x0, x1, x2};
      store.impose(
          new LateCount(starts, new int[] {1, 2, 1}, new int[] {o + 2, o + 4, o + 3}, late));
      counts[k] = countAllSolutions(store, new IntVar[] {x0, x1, x2, late});
    }
    assertThat(counts[0]).isPositive();
    assertThat(counts[1]).isEqualTo(counts[0]);
  }

  /**
   * The edge finding of Cumulative (org.jacop.constraints) started the new earliest start of a task
   * from MIN_INT and raised the start to it even when no task pushed it, so tasks starting at
   * MIN_INT - 1 failed.
   */
  @Test
  void cumulativeEdgeFindingKeepsStartsBelowMinInt() {
    int start = IntDomain.MIN_INT - 1;
    Store store = new Store();
    IntVar[] starts = new IntVar[3];
    IntVar[] durations = new IntVar[3];
    IntVar[] resources = new IntVar[3];
    int[] duration = {1, 1, 2};
    for (int i = 0; i < 3; i++) {
      starts[i] = new IntVar(store, "s" + i, start, start);
      durations[i] = new IntVar(store, "d" + i, duration[i], duration[i]);
      resources[i] = new IntVar(store, "r" + i, 1, 1);
    }
    store.impose(
        new org.jacop.constraints.Cumulative(
            starts, durations, resources, new IntVar(store, "limit", 3, 3), true, false));
    assertThat(store.consistency()).isTrue();
  }

  /**
   * Diffn, Disjoint and Diff2 removed the excluded origins of a rectangle through a domain of the
   * values outside them, which ends at MIN_INT..MAX_INT, so origins beyond that range were all
   * removed.
   */
  @Test
  void diffnKeepsOriginsBeyondTheDomainRange() {
    int far = 600_000_000;
    for (int kind = 0; kind < 3; kind++) {
      Store store = new Store();
      IntVar ax = new IntVar(store, "ax", far, far);
      IntVar ay = new IntVar(store, "ay", far, far);
      IntVar bx = new IntVar(store, "bx", far, far + 5);
      IntVar by = new IntVar(store, "by", far, far);
      IntVar two = new IntVar(store, "two", 2, 2);
      IntVar one = new IntVar(store, "one", 1, 1);
      IntVar[][] rectangles = {{ax, ay, two, two}, {bx, by, one, one}};
      store.impose(
          kind == 0
              ? new Diffn(rectangles)
              : kind == 1 ? new Disjoint(rectangles) : new Diff2(rectangles));
      assertThat(store.consistency()).as("kind %d", kind).isTrue();
      assertThat(bx.min()).as("kind %d", kind).isEqualTo(far + 2);
      assertThat(bx.max()).as("kind %d", kind).isEqualTo(far + 5);
    }
    int[] counts = new int[2];
    int[] offsets = {0, 600_000_000};
    for (int k = 0; k < 2; k++) {
      int o = offsets[k];
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", o, o);
      x0.addDom(o + 2, o + 3);
      IntVar x1 = new IntVar(store, "x1", o, o + 3);
      IntVar y0 = new IntVar(store, "y0", o, o);
      y0.addDom(o + 2, o + 5);
      IntVar y1 = new IntVar(store, "y1", o, o + 4);
      IntVar[] l = new IntVar[4];
      for (int i = 0; i < 4; i++) {
        l[i] = new IntVar(store, "l" + i, 1, 3);
      }
      store.impose(new Diffn(new IntVar[][] {{x0, y0, l[0], l[2]}, {x1, y1, l[1], l[3]}}));
      counts[k] = countAllSolutions(store, new IntVar[] {x0, x1, y0, y1, l[0], l[1], l[2], l[3]});
    }
    assertThat(counts[0]).isPositive();
    assertThat(counts[1]).isEqualTo(counts[0]);
  }

  /**
   * UnaryTransition clamped the new bounds of a start to MIN_INT..MAX_INT, so a start below MIN_INT
   * or above MAX_INT was cut to that range and lost its values (the root propagation failed).
   */
  @Test
  void unaryTransitionKeepsStartsBeyondTheDomainRange() {
    int[][] startRange = {{1, 7}, {5, 12}, {3, 8}, {4, 7}};
    int[][] durationRange = {{3, 3}, {1, 2}, {3, 4}, {3, 3}};
    int[] family = {1, 0, 1, 1};
    int[][] transitions = {{2, 2}, {2, 0}};
    int[] offsets = {0, -600_000_000, 600_000_000};
    int[] counts = new int[offsets.length];
    for (int k = 0; k < offsets.length; k++) {
      Store store = new Store();
      IntVar[] starts = new IntVar[4];
      IntVar[] durations = new IntVar[4];
      for (int i = 0; i < 4; i++) {
        starts[i] =
            new IntVar(
                store, "s" + i, offsets[k] + startRange[i][0], offsets[k] + startRange[i][1]);
        durations[i] = new IntVar(store, "d" + i, durationRange[i][0], durationRange[i][1]);
      }
      store.impose(new UnaryTransition(starts, durations, family, transitions));
      IntVar[] all = new IntVar[8];
      System.arraycopy(starts, 0, all, 0, 4);
      System.arraycopy(durations, 0, all, 4, 4);
      counts[k] = countAllSolutions(store, all);
    }
    assertThat(counts[0]).isPositive();
    assertThat(counts[1]).isEqualTo(counts[0]);
    assertThat(counts[2]).isEqualTo(counts[0]);
  }

  /**
   * CostRegular, MultiCostRegular, CostMdd and StockingCost bounded the cost by MIN_INT..MAX_INT,
   * so a cost above MAX_INT failed although the cost variable holds it.
   */
  @Test
  void costConstraintsKeepCostsBeyondMaxInt() {
    int big = 300_000_000;
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    IntVar cost = new IntVar(store, "cost", 0, Integer.MAX_VALUE - 1);
    store.impose(
        new CostRegular(
            x, new int[][] {{0, 0}}, 0, 0, new int[] {0}, new int[][] {{big, big + 1}}, cost));
    assertThat(countAllSolutions(store, new IntVar[] {x[0], x[1], cost})).isEqualTo(4);

    store = new Store();
    x = new IntVar[] {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    cost = new IntVar(store, "cost", 0, Integer.MAX_VALUE - 1);
    store.impose(
        new MultiCostRegular(
            x,
            new int[][] {{0, 0}},
            0,
            0,
            new int[] {0},
            new int[][][] {{{big, big + 1}}},
            new IntVar[] {cost}));
    assertThat(countAllSolutions(store, new IntVar[] {x[0], x[1], cost})).isEqualTo(4);

    // two edges of the root on value 0, of costs 2 big and 2 big + 1, and one on value 1
    store = new Store();
    IntVar y = new IntVar(store, "y", 0, 1);
    cost = new IntVar(store, "cost", 0, 700_000_000);
    store.impose(
        new CostMdd(
            new IntVar[] {y},
            new int[] {1},
            new int[] {1, 1},
            new IntDomain[] {new IntervalDomain(0, 1), new IntervalDomain(0, 0)},
            new int[] {2 * big, 2 * big + 1},
            new int[] {0, 0},
            cost));
    assertThat(countAllSolutions(store, new IntVar[] {y, cost})).isEqualTo(3);

    // one order due at 1000 produced at 0 costs 1000 * 600,001
    store = new Store();
    IntVar period = new IntVar(store, "period", 0, 0);
    cost = new IntVar(store, "cost", 0, 700_000_000);
    store.impose(
        new StockingCost(new IntVar[] {period}, new int[] {1000}, new int[] {600_001}, cost, 1));
    assertThat(store.consistency()).isTrue();
    assertThat(cost.min()).isEqualTo(600_001_000);
  }

  /**
   * MinOfSums bounded its terms and minimum by MIN_INT..MAX_INT, so a minimum of sums above MAX_INT
   * (or below MIN_INT) failed.
   */
  @Test
  void minOfSumsKeepsSumsBeyondTheDomainRange() {
    for (int far : new int[] {300_000_000, -300_000_000}) {
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", far, far + 2);
      IntVar y0 = new IntVar(store, "y0", far, far + 2);
      IntVar x1 = new IntVar(store, "x1", far, far + 2);
      IntVar y1 = new IntVar(store, "y1", far, far + 2);
      IntVar min = new IntVar(store, "min", 2 * far, 2 * far + 4);
      store.impose(new MinOfSums(new IntVar[] {x0, x1}, new IntVar[] {y0, y1}, min));
      // every choice of the four terms has its minimum in range
      assertThat(countAllSolutions(store, new IntVar[] {x0, y0, x1, y1, min}))
          .as("terms from %d", far)
          .isEqualTo(81);
    }
  }

  // random networks of three variables over the values k..k+2: the solutions of x and an objective
  // 0..12 at least the network's cost, against the cost of each assignment
  private static void checkCostNetworkBoundShifted(long k, int runs) {
    int n = 3;
    int d = 3;
    for (int run = 0; run < runs; run++) {
      Random r = new Random(run);
      int[][] values = new int[n][d];
      for (int i = 0; i < n; i++) {
        for (int a = 0; a < d; a++) {
          values[i][a] = (int) (k + a);
        }
      }
      CostNetwork network = new CostNetwork(values);
      long[][] unary = new long[n][d];
      for (int i = 0; i < n; i++) {
        for (int a = 0; a < d; a++) {
          unary[i][a] = r.nextInt(4);
          network.addUnary(i, a, unary[i][a]);
        }
      }
      long[][] binary = new long[n * n][];
      for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
          long[] c = new long[d * d];
          for (int t = 0; t < c.length; t++) {
            c[t] = r.nextInt(5) == 0 ? CostNetwork.HARD : r.nextInt(4);
          }
          binary[i * n + j] = c;
          network.addBinary(i, j, c);
        }
      }
      Store store = new Store();
      IntVar[] x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = new IntVar(store, "x" + i);
        for (int a = 0; a < d; a++) {
          if (r.nextInt(5) > 0 || a == 0) {
            x[i].addDom(values[i][a], values[i][a]);
          }
        }
      }
      IntVar objective = new IntVar(store, "objective", 0, 12);
      store.impose(new CostNetworkBound(objective, false, x, network));
      int expected = 0;
      for (int c = 0; c < 27; c++) {
        int[] at = {c % 3, c / 3 % 3, c / 9};
        boolean allowed = true;
        long cost = 0;
        for (int i = 0; i < n; i++) {
          allowed &= x[i].domain.contains(values[i][at[i]]);
          cost += unary[i][at[i]];
        }
        for (int i = 0; i < n; i++) {
          for (int j = i + 1; j < n; j++) {
            long b = binary[i * n + j][at[i] * d + at[j]];
            allowed &= b != CostNetwork.HARD;
            cost += b == CostNetwork.HARD ? 0 : b;
          }
        }
        expected += allowed ? (int) Math.max(0, 13 - Math.max(0, cost)) : 0;
      }
      IntVar[] all = Arrays.copyOf(x, n + 1);
      all[n] = objective;
      // a lower bound keeps every solution; it may keep some non-solutions too
      assertThat(countAllSolutions(store, all)).as("run %d", run).isGreaterThanOrEqualTo(expected);
    }
  }

  @Test
  void costNetworkBoundKeepsValuesBeyondTheIntegerRange() {
    // the root domain test took every value beyond MIN_INT..MAX_INT for absent, so each became
    // forbidden and no solution was left
    checkCostNetworkBoundShifted(600_000_000L, 5);
    checkCostNetworkBoundShifted(-700_000_000L, 5);
  }

  @Test
  void costNetworkBoundTellsTheNeighboursOfAVariableFreedFromIntegerMinValue() {
    // a variable fixed to Integer.MIN_VALUE looked not fixed, so freeing it on backtracking did not
    // tell its neighbours, which kept the costs of the fixed value and pruned solutions
    checkCostNetworkBoundShifted(Integer.MIN_VALUE, 20);
  }

  @Test
  void binpackingKeepsLoadsAndWeightsBeyondTheIntDomainRange() {
    // the bounds of the loads were clamped to IntDomain.MAX_INT + 1, which lost the solutions with
    // a load above it, and the weight of a repeated bin was capped there, which accepted two items
    // that together weigh more than any load can hold
    Store store = new Store();
    IntVar[] bins = {new IntVar(store, "a", 0, 1), new IntVar(store, "b", 0, 1)};
    IntVar[] loads = {
      new IntVar(store, "l0", 0, 2_000_000_000), new IntVar(store, "l1", 0, 1_999_999_999)
    };
    store.impose(new Binpacking(bins, loads, new int[] {1_000_000_000, 1_000_000_000}, 0));
    // both items fit in bin 0 only, one item fits in each bin
    assertThat(countAllSolutions(store, bins)).isEqualTo(3);

    Store other = new Store();
    IntVar c = new IntVar(other, "c", 0, 1);
    IntVar[] wide = {
      new IntVar(other, "m0", 0, Integer.MAX_VALUE), new IntVar(other, "m1", 0, Integer.MAX_VALUE)
    };
    other.impose(
        new Binpacking(new IntVar[] {c, c}, wide, new int[] {1_500_000_000, 1_500_000_000}, 0));
    assertThat(countAllSolutions(other, new IntVar[] {c})).isZero();
  }

  @Test
  void argMinAndArgMaxKeepTheSolutionsAtTheIntExtremes() {
    // the first position was compared with a sentinel equal to Integer.MIN_VALUE, -MIN_VALUE
    // wrapped
    // for the minimum, and a list at MAX_VALUE (MIN_VALUE for the maximum) found no position
    int[][] ranges = {
      {Integer.MIN_VALUE, Integer.MIN_VALUE + 1}, {Integer.MAX_VALUE - 1, Integer.MAX_VALUE}
    };
    for (int[] range : ranges) {
      for (boolean max : new boolean[] {false, true}) {
        Store store = new Store();
        IntVar x0 = new IntVar(store, "x0", range[0], range[1]);
        IntVar x1 = new IntVar(store, "x1", range[0], range[1]);
        IntVar i = new IntVar(store, "i", 1, 2);
        IntVar[] list = {x0, x1};
        store.impose(max ? new ArgMax(list, i) : new ArgMin(list, i));
        assertThat(countAllSolutions(store, new IntVar[] {x0, x1, i}))
            .as(range[0] + " " + max)
            .isEqualTo(4);
      }
    }
    // the first maximum of [MIN_VALUE + 1, MIN_VALUE] is at 1, the first minimum of
    // [MAX_VALUE - 1, MAX_VALUE] too: index 2 is no solution
    Store store = new Store();
    IntVar two = new IntVar(store, "two", 2, 2);
    IntVar[] low = {
      new IntVar(store, Integer.MIN_VALUE + 1, Integer.MIN_VALUE + 1),
      new IntVar(store, Integer.MIN_VALUE, Integer.MIN_VALUE)
    };
    IntVar[] high = {
      new IntVar(store, Integer.MAX_VALUE - 1, Integer.MAX_VALUE - 1),
      new IntVar(store, Integer.MAX_VALUE, Integer.MAX_VALUE)
    };
    assertThat(new ArgMax(low, two).satisfied()).isFalse();
    assertThat(new ArgMin(high, two).satisfied()).isFalse();
  }

  @Test
  void sortWithPermutationKeepsTheSolutionsAtIntegerMinValue() {
    // the keys that order the bounds downwards negated them, which overflowed at MIN_VALUE and put
    // the smallest bound first: x1 was fixed to MIN_VALUE
    int m = Integer.MIN_VALUE;
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", m, m), new IntVar(store, "x1", m, m + 3)};
    IntVar[] y = {new IntVar(store, "y0", m, m + 2), new IntVar(store, "y1", m, m + 1)};
    IntVar[] z = {new IntVar(store, "z0", 0, 2), new IntVar(store, "z1", 0, 3)};
    store.impose(new Sort(x, y, z, 1));
    // x1 = MIN_VALUE with z = (1, 2) or (2, 1), x1 = MIN_VALUE + 1 with z = (1, 2)
    assertThat(countAllSolutions(store, new IntVar[] {x[0], x[1], y[0], y[1], z[0], z[1]}))
        .isEqualTo(3);
  }

  @Test
  void sortKeepsPermutationValuesFarFromTheOffset() {
    // z - zOffset wrapped for z far below the offset, which put the position past the end
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
    IntVar[] y = {new IntVar(store, "y0", 0, 1), new IntVar(store, "y1", 0, 1)};
    IntVar[] z = {
      new IntVar(store, "z0", Integer.MIN_VALUE, Integer.MAX_VALUE),
      new IntVar(store, "z1", Integer.MIN_VALUE, Integer.MAX_VALUE)
    };
    store.impose(new Sort(x, y, z, 1000));
    // x = (0, 0) and (1, 1) with two permutations each, (0, 1) and (1, 0) with one
    assertThat(countAllSolutions(store, new IntVar[] {x[0], x[1], y[0], y[1], z[0], z[1]}))
        .isEqualTo(6);
    // with offset MAX_VALUE, z = MIN_VALUE wrapped to position 1: (MIN_VALUE, MAX_VALUE) is no
    // permutation
    Store fixed = new Store();
    IntVar[] zeros = {new IntVar(fixed, 0, 0), new IntVar(fixed, 0, 0)};
    IntVar[] ends = {
      new IntVar(fixed, Integer.MIN_VALUE, Integer.MIN_VALUE),
      new IntVar(fixed, Integer.MAX_VALUE, Integer.MAX_VALUE)
    };
    assertThat(new Sort(zeros, zeros, ends, Integer.MAX_VALUE).satisfied()).isFalse();
  }

  @Test
  void xexpYeqZKeepsThePowerIntegerMinValue() {
    // "no power" was marked by MIN_VALUE, which is (-2)^31: that solution was lost, and satisfied()
    // took a power outside z for z = MIN_VALUE
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -2, -2);
    IntVar y = new IntVar(store, "y", 0, 0);
    y.addDom(31, 31);
    IntVar z = new IntVar(store, "z", Integer.MIN_VALUE, Integer.MIN_VALUE);
    z.addDom(-2, -2);
    z.addDom(1, 1);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(countAllSolutions(store, new IntVar[] {x, y, z})).isEqualTo(2);
    Store fixed = new Store();
    IntVar one = new IntVar(fixed, 1, 1);
    IntVar minusOne = new IntVar(fixed, -1, -1);
    IntVar min = new IntVar(fixed, Integer.MIN_VALUE, Integer.MIN_VALUE);
    assertThat(new XexpYeqZ(one, minusOne, min).satisfied()).isFalse();
  }

  @Test
  void amongVarEndsOnValuesUpToIntegerMaxValue() {
    // the value loops over a segment counted v++ up to its end, which never ends at MAX_VALUE
    int m = Integer.MIN_VALUE;
    int big = Integer.MAX_VALUE;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", m, m + 1);
    x.addDom(0, 0);
    x.addDom(big - 1, big - 1);
    IntVar y0 = new IntVar(store, "y0", m + 1, m + 2);
    y0.addDom(big - 1, big);
    IntVar y1 = new IntVar(store, "y1", m, m);
    y1.addDom(1, 1);
    y1.addDom(big - 1, big - 1);
    IntVar n = new IntVar(store, "n", 1, 1);
    store.impose(new AmongVar(new IntVar[] {x}, new IntVar[] {y0, y1}, n));
    // the pairs (y0, y1) with the number of values of x among them
    int count =
        assertTimeoutPreemptively(
            Duration.ofSeconds(10), () -> countAllSolutions(store, new IntVar[] {x, y0, y1}));
    assertThat(count).isEqualTo(13);
  }

  @Test
  void xmulCeqZKeepsTheQuotientsOfAProductAtIntegerMinValue() {
    // divRoundUp negated its dividend in int, which wraps for Integer.MIN_VALUE: x * 8 = z with z
    // in MIN_VALUE..MIN_VALUE + 7 failed although x = MIN_VALUE / 8 is a solution
    for (int c : new int[] {2, 3, 8, -1, -2, -8, Integer.MIN_VALUE}) {
      for (int w = 0; w < 9; w++) {
        int expected = 0;
        for (long z = Integer.MIN_VALUE; z <= Integer.MIN_VALUE + w; z++) {
          if (z % c == 0 && z / c <= Integer.MAX_VALUE) {
            expected++;
          }
        }
        Store store = new Store();
        IntVar x = new IntVar(store, "x", new IntervalDomain(Integer.MIN_VALUE, Integer.MAX_VALUE));
        IntVar z =
            new IntVar(store, "z", new IntervalDomain(Integer.MIN_VALUE, Integer.MIN_VALUE + w));
        store.impose(new XmulCeqZ(x, c, z));
        assertThat(countAllSolutions(store, new IntVar[] {z, x}))
            .as("c %d, w %d", c, w)
            .isEqualTo(expected);
      }
    }
  }

  @Test
  void xplusYeqZKeepsTheSumsAtTheEndsOfTheIntRange() {
    // the bounds were differences in int, which wrap near the ends of the int range, and a fixed x
    // = Integer.MIN_VALUE shifted z by -x, which is Integer.MIN_VALUE again: solutions were lost
    int bottom = Integer.MIN_VALUE;
    int top = Integer.MAX_VALUE;
    int[][] boxes = {
      {bottom, bottom, 1, 3, bottom + 1, bottom + 3},
      {0, 5, bottom + 2, bottom + 4, bottom + 3, bottom + 6},
      {top - 5, top, -6, -1, top - 4, top},
      {bottom, bottom + 1, top - 2, top, -3, 1},
      {top - 3, top, bottom, bottom, -3, 0}
    };
    for (int[] b : boxes) {
      int expected = 0;
      for (long x = b[0]; x <= b[1]; x++) {
        for (long y = b[2]; y <= b[3]; y++) {
          expected += x + y >= b[4] && x + y <= b[5] ? 1 : 0;
        }
      }
      Store store = new Store();
      IntVar x = new IntVar(store, "x", new IntervalDomain(b[0], b[1]));
      IntVar y = new IntVar(store, "y", new IntervalDomain(b[2], b[3]));
      IntVar z = new IntVar(store, "z", new IntervalDomain(b[4], b[5]));
      store.impose(new XplusYeqZ(x, y, z));
      assertThat(countAllSolutions(store, new IntVar[] {x, y, z}))
          .as(Arrays.toString(b))
          .isEqualTo(expected);
    }
  }

  @Test
  void cumulativeKeepsTheSchedulesOfTasksThatStartAtIntegerMinValue() {
    // the reversed time line negated the starts, and -Integer.MIN_VALUE wraps: a task that may
    // start at Integer.MIN_VALUE got a latest end before its earliest start there, and the edge
    // finding and unary rules removed solutions or failed
    Random r = new Random(1);
    for (int run = 0; run < 200; run++) {
      int n = 2 + r.nextInt(3);
      boolean unary = run % 2 == 1;
      int[][] box = new int[n][];
      for (int i = 0; i < n; i++) {
        int lo = Integer.MIN_VALUE + r.nextInt(5);
        int dur = r.nextInt(3);
        int use = unary ? 1 : 1 + r.nextInt(2);
        box[i] = new int[] {lo, lo + r.nextInt(4), dur, dur + r.nextInt(2), use};
      }
      int capacity = unary ? 1 : 1 + r.nextInt(3);
      int expected = countCumulativeSchedules(box, capacity, new long[n], new long[n], 0);
      Store store = new Store();
      IntVar[] s = new IntVar[n];
      IntVar[] d = new IntVar[n];
      IntVar[] u = new IntVar[n];
      for (int i = 0; i < n; i++) {
        s[i] = new IntVar(store, "s" + i, new IntervalDomain(box[i][0], box[i][1]));
        d[i] = new IntVar(store, "d" + i, box[i][2], box[i][3]);
        u[i] = new IntVar(store, "u" + i, box[i][4], box[i][4]);
      }
      IntVar b = new IntVar(store, "b", capacity, capacity);
      store.impose(unary ? new CumulativeUnary(s, d, u, b, false) : new Cumulative(s, d, u, b));
      IntVar[] all = new IntVar[2 * n];
      for (int i = 0; i < n; i++) {
        all[2 * i] = s[i];
        all[2 * i + 1] = d[i];
      }
      assertThat(countAllSolutions(store, all)).as("run %d", run).isEqualTo(expected);
    }
  }

  private static int countCumulativeSchedules(
      int[][] box, int capacity, long[] start, long[] dur, int i) {
    int n = box.length;
    if (i == n) {
      for (int k = 0; k < n; k++) {
        long load = 0;
        for (int j = 0; j < n; j++) {
          if (dur[k] > 0 && dur[j] > 0 && start[j] <= start[k] && start[k] < start[j] + dur[j]) {
            load += box[j][4];
          }
        }
        if (load > capacity) {
          return 0;
        }
      }
      return 1;
    }
    int count = 0;
    for (long v = box[i][0]; v <= box[i][1]; v++) {
      for (long w = box[i][2]; w <= box[i][3]; w++) {
        start[i] = v;
        dur[i] = w;
        count += countCumulativeSchedules(box, capacity, start, dur, i + 1);
      }
    }
    return count;
  }

  @Test
  void xmulYeqCKeepsTheFactorIntegerMinValueOfAProductIntegerMinValue() {
    // the divisors of |c| = 2^31 left out 2^31, which is no int, and with it the factor -2^31 = x,
    // y = 1 of the product Integer.MIN_VALUE
    int[][] boxes = {{Integer.MIN_VALUE, -1, 1, 4}, {Integer.MIN_VALUE, Integer.MAX_VALUE, -4, 4}};
    int[] expected = {3, 5};
    for (int k = 0; k < boxes.length; k++) {
      int[] b = boxes[k];
      Store store = new Store();
      IntVar x = new IntVar(store, "x", new IntervalDomain(b[0], b[1]));
      IntVar y = new IntVar(store, "y", new IntervalDomain(b[2], b[3]));
      store.impose(new XmulYeqC(x, y, Integer.MIN_VALUE));
      assertThat(countAllSolutions(store, new IntVar[] {y, x}))
          .as("box %d", k)
          .isEqualTo(expected[k]);
    }
  }

  @Test
  void xplusCeqZWithCIntegerMinValueKeepsItsSolutions() {
    // x = z - c shifted z by -c, which is Integer.MIN_VALUE again for c = Integer.MIN_VALUE: x lost
    // every value, and the negation removed z - c from x for a z >= 0
    for (int k = 0; k < 3; k++) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 2147483642, 2147483647);
      IntVar z = new IntVar(store, "z", -3, 2);
      IntVar b = new IntVar(store, "b", 0, 1);
      PrimitiveConstraint c =
          k == 2 ? new XplusCneqZ(x, Integer.MIN_VALUE, z) : new XplusCeqZ(x, Integer.MIN_VALUE, z);
      store.impose(k == 0 ? c : new Reified(c, b));
      // x - 2^31 lies in -6..-1, so z = -3..-1 each has one x
      int expected = k == 0 ? 3 : 36;
      assertThat(countAllSolutions(store, k == 0 ? new IntVar[] {z, x} : new IntVar[] {b, z, x}))
          .as("case %d", k)
          .isEqualTo(expected);
    }
  }

  @Test
  void xplusYlteqZComputesItsBoundsInLong() {
    // the bounds z - y, z - x and x + y wrapped near the ends of the int range: the constraint
    // accepted x + y > z and lost solutions, alone and reified
    int[][] boxes = {
      {2147483642, 2147483646, -2, 2, -1073741826, -1073741821},
      {4, 5, -2147483647, -2147483642, 46338, 46338},
      {-1073741826, -1073741823, -2147483643, -2147483640, -2147483648, -2147483648}
    };
    for (int k = 0; k < boxes.length; k++) {
      int[] b = boxes[k];
      int expected = 0;
      for (long x = b[0]; x <= b[1]; x++) {
        for (long y = b[2]; y <= b[3]; y++) {
          for (long z = b[4]; z <= b[5]; z++) {
            expected += x + y <= z ? 1 : 0;
          }
        }
      }
      for (int reified = 0; reified < 3; reified++) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", b[0], b[1]);
        IntVar y = new IntVar(store, "y", b[2], b[3]);
        IntVar z = new IntVar(store, "z", b[4], b[5]);
        IntVar r = new IntVar(store, "r", reified == 2 ? 0 : 1, 1);
        XplusYlteqZ c = new XplusYlteqZ(x, y, z);
        store.impose(reified == 0 ? c : new Reified(c, r));
        int all = (b[1] - b[0] + 1) * (b[3] - b[2] + 1) * (b[5] - b[4] + 1);
        assertThat(countAllSolutions(store, new IntVar[] {r, x, y, z}))
            .as("box %d reified %d", k, reified)
            .isEqualTo(reified == 2 ? all : expected);
      }
    }
  }

  @Test
  void xplusYeqCMirrorsDomainsAtTheEndsOfTheIntRange() {
    // the mirror c - v wrapped for a v near the ends of the int range: values of x and y were lost,
    // and the negation and notSatisfied() tested wrapped values
    int[][] boxes = {
      {-3, 2, -2147483645, -2147483640, -2147483647},
      {2147483642, 2147483647, -2147483648, -2147483643, 1},
      {2147483642, 2147483647, -2147483648, -2147483643, -2}
    };
    for (int k = 0; k < boxes.length; k++) {
      int[] b = boxes[k];
      int expected = 0;
      for (long x = b[0]; x <= b[1]; x++) {
        for (long y = b[2]; y <= b[3]; y++) {
          expected += x + y == b[4] ? 1 : 0;
        }
      }
      int all = (b[1] - b[0] + 1) * (b[3] - b[2] + 1);
      for (int mode = 0; mode < 3; mode++) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", b[0], b[1]);
        IntVar y = new IntVar(store, "y", b[2], b[3]);
        IntVar r = new IntVar(store, "r", mode == 1 ? 0 : 1, 1);
        XplusYeqC c = new XplusYeqC(x, y, b[4]);
        store.impose(mode == 0 ? c : mode == 1 ? new Reified(c, r) : new Not(c));
        assertThat(countAllSolutions(store, new IntVar[] {r, x, y}))
            .as("box %d mode %d", k, mode)
            .isEqualTo(mode == 0 ? expected : mode == 1 ? all : all - expected);
      }
    }
  }

  @Test
  void absXeqYDropsIntegerMinValueWhoseNegationIsNoInt() {
    // -x wraps for x = Integer.MIN_VALUE: the image of x lost values near Integer.MAX_VALUE (the
    // solution x = -2147483647, y = 2147483647), and the negation accepted |x| = y
    int[][] boxes = {
      {-2147483648, -2147483643, 2147483642, 2147483647},
      {-2147483648, -2147483643, -1073741825, 2147483647},
      {-2147483648, 5, 2147483640, 2147483647}
    };
    for (int k = 0; k < boxes.length; k++) {
      int[] b = boxes[k];
      IntervalDomain yDom = new IntervalDomain(b[2], b[2] + 3);
      yDom.unionAdapt(b[3] - 3, b[3]);
      IntervalDomain xDom = new IntervalDomain(b[0], b[0] + 5);
      xDom.unionAdapt(b[1] - 3, b[1]);
      int expected = 0;
      int all = 0;
      for (ValueEnumeration ex = xDom.valueEnumeration(); ex.hasMoreElements(); ) {
        long xv = ex.nextElement();
        for (ValueEnumeration ey = yDom.valueEnumeration(); ey.hasMoreElements(); ) {
          expected += Math.abs(xv) == ey.nextElement() ? 1 : 0;
          all++;
        }
      }
      for (int mode = 0; mode < 6; mode++) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", xDom.cloneLight());
        IntVar y = new IntVar(store, "y", yDom.cloneLight());
        IntVar r = new IntVar(store, "r", mode / 2 == 1 ? 0 : 1, 1);
        AbsXeqY c = new AbsXeqY(x, y, mode % 2 == 1);
        store.impose(mode / 2 == 0 ? c : mode / 2 == 1 ? new Reified(c, r) : new Not(c));
        assertThat(countAllSolutions(store, new IntVar[] {r, x, y}))
            .as("box %d mode %d", k, mode)
            .isEqualTo(mode / 2 == 0 ? expected : mode / 2 == 1 ? all : all - expected);
      }
    }
  }

  @Test
  void distanceComputesItsBoundsInLong() {
    // |x - y|, x +- z and y +- z were int sums that wrap near the ends of the int range: solutions
    // were lost, alone and reified
    int[][] boxes = {
      {-3, 2, 2147483642, 2147483647, 2147483642, 2147483647},
      {-2147483647, -2147483642, -2, 2, 2147483642, 2147483647},
      {-2147483648, -2147483643, 0, 0, 2147483642, 2147483647},
      {-2147483648, -2147483643, -2147483647, -2147483642, 0, 5}
    };
    for (int k = 0; k < boxes.length; k++) {
      int[] b = boxes[k];
      int expected = 0;
      for (long x = b[0]; x <= b[1]; x++) {
        for (long y = b[2]; y <= b[3]; y++) {
          for (long z = b[4]; z <= b[5]; z++) {
            expected += Math.abs(x - y) == z ? 1 : 0;
          }
        }
      }
      int all = (b[1] - b[0] + 1) * (b[3] - b[2] + 1) * (b[5] - b[4] + 1);
      for (int mode = 0; mode < 3; mode++) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", b[0], b[1]);
        IntVar y = new IntVar(store, "y", b[2], b[3]);
        IntVar z = new IntVar(store, "z", b[4], b[5]);
        IntVar r = new IntVar(store, "r", mode == 1 ? 0 : 1, 1);
        Distance c = new Distance(x, y, z);
        store.impose(mode == 0 ? c : mode == 1 ? new Reified(c, r) : new Not(c));
        assertThat(countAllSolutions(store, new IntVar[] {r, x, y, z}))
            .as("box %d mode %d", k, mode)
            .isEqualTo(mode == 0 ? expected : mode == 1 ? all : all - expected);
      }
    }
  }

  @Test
  void xmulYeqZKeepsFactorsAtTheEndsOfTheIntRange() {
    // the quotient bounds of a factor stopped at MIN_INT..MAX_INT when they are unbounded, took
    // Math.abs(Integer.MIN_VALUE) < 0, and cast 2^31 = Integer.MIN_VALUE / -1 to an int: factors
    // near the ends of the int range were lost
    int[][] boxes = {
      {2147483642, 2147483647, 0, 0, 0, 5},
      {0, 5, -2147483648, -2147483643, -3, 1},
      {2147483645, 2147483646, -2, 2, -2147483648, -2147483643},
      {-3, 1, 2147483646, 2147483647, -2147483648, -2147483643}
    };
    for (int k = 0; k < boxes.length; k++) {
      int[] b = boxes[k];
      int expected = 0;
      for (long x = b[0]; x <= b[1]; x++) {
        for (long y = b[2]; y <= b[3]; y++) {
          for (long z = b[4]; z <= b[5]; z++) {
            expected += x * y == z ? 1 : 0;
          }
        }
      }
      Store store = new Store();
      IntVar x = new IntVar(store, "x", b[0], b[1]);
      IntVar y = new IntVar(store, "y", b[2], b[3]);
      IntVar z = new IntVar(store, "z", b[4], b[5]);
      store.impose(new XmulYeqZ(x, y, z));
      assertThat(countAllSolutions(store, new IntVar[] {x, y, z}))
          .as("box %d", k)
          .isEqualTo(expected);
    }
  }

  @Test
  void linearIntAndSumIntKeepBoundsBeyondTheIntRange() {
    // a bound or a value beyond the int range was clamped to its end: a minimum above
    // Integer.MAX_VALUE kept x = Integer.MAX_VALUE, != removed Integer.MAX_VALUE, and SumInt's
    // satisfied() tested sum.min() - 1 and sum.max() + 1 in int
    int[][][] cases = {
      {
        {-2, -1, 0, 2},
        {1073741821},
        {1073741821, 1073741824, 1073741826},
        {2147483643, 2147483645, 2147483647}
      },
      {{2147483642, 2147483643, 2147483644, 2147483646}, {-2147483648}},
      {
        {1073741821, 1073741823},
        {1073741821, 1073741824, 1073741825},
        {2},
        {2147483646, 2147483647}
      },
      {
        {-1073741826, -1073741824, -1073741823, -1073741822},
        {2147483645, 2147483646, 2147483647},
        {1073741823}
      }
    };
    String[] rel = {"!=", "<", ">", "!="};
    for (int k = 0; k < cases.length; k++) {
      int[][] c = cases[k];
      int n = c.length;
      for (int mode = 0; mode < 2; mode++) {
        Store store = new Store();
        IntVar[] v = new IntVar[n + 1];
        for (int i = 0; i < n; i++) {
          IntervalDomain d = new IntervalDomain();
          for (int value : c[i]) {
            d.unionAdapt(value, value);
          }
          v[i] = new IntVar(store, "v" + i, d);
        }
        v[n] = new IntVar(store, "r", mode == 0 ? 1 : 0, 1);
        IntVar[] terms = Arrays.copyOf(v, n - 1);
        PrimitiveConstraint con =
            k == 3
                ? new LinearInt(new IntVar[] {v[0], v[1], v[2]}, new int[] {1, -1, 3}, rel[k], 0)
                : new SumInt(terms, rel[k], v[n - 1]);
        store.impose(mode == 0 ? con : new Reified(con, v[n]));
        int expected = 0;
        int all = 0;
        int[] t = new int[n];
        int size = 1;
        for (int[] values : c) {
          size *= values.length;
        }
        for (int index = 0; index < size; index++) {
          long left = 0;
          int rest = index;
          for (int i = 0; i < n; i++) {
            t[i] = c[i][rest % c[i].length];
            rest /= c[i].length;
          }
          long right = k == 3 ? -3221225469L : t[n - 1];
          if (k == 3) {
            left = (long) t[0] - t[1];
          } else {
            for (int i = 0; i < n - 1; i++) {
              left += t[i];
            }
          }
          boolean holds =
              switch (rel[k]) {
                case "<" -> left < right;
                case ">" -> left > right;
                default -> left != right;
              };
          expected += holds ? 1 : 0;
          all++;
        }
        assertThat(countAllSolutions(store, v))
            .as("case %d mode %d", k, mode)
            .isEqualTo(mode == 0 ? expected : all);
      }
    }
  }

  @Test
  void linearIntDomEndsItsValueWalkAtIntegerMaxValue() {
    // the support search walked each interval of a domain with an int, which never passes
    // Integer.MAX_VALUE: consistency() hung
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          IntervalDomain d = new IntervalDomain(-2, 0);
          d.unionAdapt(2147483645, 2147483647);
          IntVar x = new IntVar(store, "x", d);
          IntVar y = new IntVar(store, "y", 0, 3);
          store.impose(new LinearIntDom(new IntVar[] {x, y}, new int[] {1, 2}, "==", 2147483647));
          // x = 2147483647, y = 0 and x = 2147483645, y = 1
          assertThat(countAllSolutions(store, new IntVar[] {x, y})).isEqualTo(2);
        });
  }

  @Test
  void strictOrderOfTwoVariablesFailsAtTheEndsOfTheIntRange() {
    // y.min() + 1 and x.max() - 1 wrapped for y = Integer.MAX_VALUE and x = Integer.MIN_VALUE, so
    // x > y (and x < y, and the negations of x <= y and x >= y) accepted Integer.MIN_VALUE >
    // Integer.MAX_VALUE
    for (int k = 0; k < 4; k++) {
      Store store = new Store();
      IntVar small = new IntVar(store, "small", Integer.MIN_VALUE, Integer.MIN_VALUE);
      IntVar large = new IntVar(store, "large", Integer.MAX_VALUE, Integer.MAX_VALUE);
      store.impose(
          switch (k) {
            case 0 -> new XgtY(small, large);
            case 1 -> new XltY(large, small);
            case 2 -> new Not(new XlteqY(small, large));
            default -> new Not(new XgteqY(large, small));
          });
      assertThat(store.consistency()).as("case %d", k).isFalse();
    }
  }

  @Test
  void cumulativeKeepsTheSchedulesOfTasksMoreThanIntegerMaxValueApart() {
    // the energy and edge finding rules computed the length of a time window as an int, which
    // wraps for tasks near Integer.MIN_VALUE and near Integer.MAX_VALUE: they failed or removed
    // schedules (jacop_cumulative with constant tasks at -2147483648 and 2147483646 lost its
    // optimum once the reversed time line kept those tasks)
    Random r = new Random(2);
    for (int run = 0; run < 300; run++) {
      int n = 2 + r.nextInt(3);
      int[][] box = farApartTasks(r, n, false);
      int capacity = 1 + r.nextInt(2);
      int expected = countCumulativeSchedules(box, capacity, new long[n], new long[n], 0);
      for (int rules = 0; rules < 3; rules++) {
        Store store = new Store();
        IntVar[] all = new IntVar[2 * n];
        IntVar[] u = new IntVar[n];
        for (int i = 0; i < n; i++) {
          all[2 * i] = new IntVar(store, "s" + i, box[i][0], box[i][1]);
          all[2 * i + 1] = new IntVar(store, "d" + i, box[i][2], box[i][3]);
          u[i] = new IntVar(store, "u" + i, box[i][4], box[i][4]);
        }
        IntVar[] s = new IntVar[n];
        IntVar[] d = new IntVar[n];
        for (int i = 0; i < n; i++) {
          s[i] = all[2 * i];
          d[i] = all[2 * i + 1];
        }
        Cumulative c = new Cumulative(s, d, u, new IntVar(store, "b", capacity, capacity));
        if (rules == 1) {
          c.doQuadraticEdgeFind(true);
        } else if (rules == 2) {
          c.doEdgeFind(false);
          c.doTimeTableDisjunctive(false);
        }
        store.impose(c);
        assertThat(countAllSolutions(store, all))
            .as("run %d rules %d", run, rules)
            .isEqualTo(expected);
      }
    }
  }

  // tasks of a start interval, a duration interval and a use, near Integer.MIN_VALUE, 0 and the
  // end of the int range, with at least one task near each end unless oneEnd
  private static int[][] farApartTasks(Random r, int n, boolean oneEnd) {
    int[][] box = new int[n][];
    int side = r.nextInt(2) * 2;
    for (int i = 0; i < n; i++) {
      int where = oneEnd ? side : i < 2 ? 2 * i : r.nextInt(3);
      int dMin = 1 + r.nextInt(2);
      int dMax = dMin + r.nextInt(2);
      int lo =
          switch (where) {
            case 0 -> Integer.MIN_VALUE + r.nextInt(3);
            case 1 -> -2 + r.nextInt(3);
            default -> Integer.MAX_VALUE - dMax - 2 - r.nextInt(2);
          };
      box[i] = new int[] {lo, lo + r.nextInt(3), dMin, dMax, 1 + r.nextInt(2)};
    }
    return box;
  }

  @Test
  void unaryTransitionKeepsTheSchedulesOfTasksMoreThanIntegerMaxValueApart() {
    // ordering two tasks computed the latest start and the largest duration in int, which wraps
    // for a task near Integer.MIN_VALUE and one near Integer.MAX_VALUE: the duration got a
    // negative maximum and the resource failed
    Random r = new Random(3);
    for (int run = 0; run < 300; run++) {
      int n = 2 + r.nextInt(3);
      int[][] box = farApartTasks(r, n, false);
      for (int[] task : box) {
        task[4] = 1;
      }
      int expected = countCumulativeSchedules(box, 1, new long[n], new long[n], 0);
      Store store = new Store();
      IntVar[] all = new IntVar[2 * n];
      IntVar[] s = new IntVar[n];
      IntVar[] d = new IntVar[n];
      for (int i = 0; i < n; i++) {
        s[i] = new IntVar(store, "s" + i, box[i][0], box[i][1]);
        d[i] = new IntVar(store, "d" + i, box[i][2], box[i][3]);
        all[2 * i] = s[i];
        all[2 * i + 1] = d[i];
      }
      store.impose(new UnaryTransition(s, d, new int[n], new int[][] {{0}}));
      assertThat(countAllSolutions(store, all)).as("run %d", run).isEqualTo(expected);
    }
  }

  @Test
  void horizontallyElasticEdgeFindingKeepsTheSchedulesOfTasksThatEndAtIntegerMaxValue() {
    // the relaxed schedule of a task ended its ramp at Integer.MAX_VALUE - 1 at the latest, so a
    // task that may end at Integer.MAX_VALUE (or, in the reversed time line, start at
    // Integer.MIN_VALUE) processed one time unit too little and the rule failed
    Random r = new Random(4);
    for (int run = 0; run < 300; run++) {
      int n = 1 + r.nextInt(3);
      int[][] box = farApartTasks(r, n, true);
      int capacity = 1 + r.nextInt(3);
      int expected = countCumulativeSchedules(box, capacity, new long[n], new long[n], 0);
      Store store = new Store();
      IntVar[] all = new IntVar[2 * n];
      IntVar[] s = new IntVar[n];
      IntVar[] d = new IntVar[n];
      IntVar[] u = new IntVar[n];
      for (int i = 0; i < n; i++) {
        s[i] = new IntVar(store, "s" + i, box[i][0], box[i][1]);
        d[i] = new IntVar(store, "d" + i, box[i][2], box[i][3]);
        u[i] = new IntVar(store, "u" + i, box[i][4], box[i][4]);
        all[2 * i] = s[i];
        all[2 * i + 1] = d[i];
      }
      Cumulative c = new Cumulative(s, d, u, new IntVar(store, "b", capacity, capacity));
      c.doHorizontallyElasticEdgeFind(true);
      store.impose(c);
      assertThat(countAllSolutions(store, all)).as("run %d", run).isEqualTo(expected);
    }
  }

  @Test
  void linearIntRejectsSumsWhoseSlackPassesTheLongRange() {
    // with weights of about 2^31 and values of about 2^31 the terms reach 2^62: the bounds of the
    // sum fit in a long, but b folded with the fixed terms, the slack b - sumMin and b minus the
    // other terms did not, and wrapped, so the propagation lost or accepted solutions; these sums
    // now throw the ArithmeticException of a sum that passes the long range
    int min = Integer.MIN_VALUE;
    int max = Integer.MAX_VALUE;
    int[][][] domains = {
      {{min}, {min}, {max - 1, max}},
      {{-2147483647, -1}, {min, max - 1}, {0, 1}},
      {{max}, {min}, {min}}
    };
    int[][] weights = {{min, min, 1}, {min, min, min}, {max, -max, -max}};
    String[] rel = {">=", ">=", "<="};
    int[] c = {-1, min, 1};
    for (int k = 0; k < domains.length; k++) {
      Store store = new Store();
      IntVar[] v = new IntVar[3];
      for (int i = 0; i < 3; i++) {
        IntervalDomain d = new IntervalDomain();
        for (int value : domains[k][i]) {
          d.unionAdapt(value, value);
        }
        v[i] = new IntVar(store, "v" + i, d);
      }
      int kk = k;
      assertThatThrownBy(() -> new LinearInt(v, weights[kk], rel[kk], c[kk]))
          .as("case %d", k)
          .isInstanceOf(ArithmeticException.class);
    }
    // a sum whose slacks stay within the long range keeps working: -2^31 x + y == -2^31 over the
    // whole int range of x has the one solution x = 1, y = 0
    Store store = new Store();
    IntVar x = new IntVar(store, "x", min, max);
    IntVar y = new IntVar(store, "y", -1, 0);
    store.impose(new LinearInt(new IntVar[] {x, y}, new int[] {min, 1}, "==", min));
    assertThat(countAllSolutions(store, new IntVar[] {x, y})).isEqualTo(1);
  }

  @Test
  void linearIntDomFindsSupportsWhenEveryWeightIsNegative() {
    // the support search started its walk as if the first term had a positive weight; with only
    // negative weights its bounds read the wrong ends of the domain and passed the long range for
    // terms near 2^62, so x = 1, y = -1 (-2^31 + 2^31 - 1 = -1) lost its support
    Store store = new Store();
    IntervalDomain dx = new IntervalDomain(Integer.MIN_VALUE, Integer.MIN_VALUE);
    dx.unionAdapt(1, 1);
    IntervalDomain dy = new IntervalDomain(Integer.MIN_VALUE, Integer.MIN_VALUE);
    dy.unionAdapt(-1, -1);
    IntVar x = new IntVar(store, "x", dx);
    IntVar y = new IntVar(store, "y", dy);
    store.impose(
        new LinearIntDom(
            new IntVar[] {x, y}, new int[] {Integer.MIN_VALUE, -Integer.MAX_VALUE}, "==", -1));
    assertThat(countAllSolutions(store, new IntVar[] {x, y})).isEqualTo(1);
  }

  @Test
  void elementConstraintsSelectNoPositionPastIntegerMaxValue() {
    // list[index - offset] with an offset near Integer.MAX_VALUE: the index range 1 + offset ..
    // length + offset wrapped past Integer.MAX_VALUE, so the first consistency check failed or let
    // a value near Integer.MIN_VALUE select a position. Positions 1 and 2 have the index values
    // MAX - 1 and MAX; position 3 has none.
    int max = Integer.MAX_VALUE;
    int offset = max - 2;
    for (int k = 0; k < 5; k++) {
      Store store = new Store();
      IntervalDomain d = new IntervalDomain(Integer.MIN_VALUE, Integer.MIN_VALUE + 2);
      d.unionAdapt(max - 1, max);
      IntVar index = new IntVar(store, "index", d);
      IntVar value = new IntVar(store, "value", 0, 9);
      IntVar[] list = {
        new IntVar(store, "a", 3, 4), new IntVar(store, "b", 5, 5), new IntVar(store, "c", 6, 7)
      };
      int[] constants = {3, 5, 6};
      Constraint c =
          switch (k) {
            case 0 -> new ElementInteger(index, constants, value, offset);
            case 1 -> new ElementIntegerFast(index, constants, value, offset);
            case 2 -> new ElementVariable(index, list, value, offset);
            case 3 -> new ElementVariableFast(index, list, value, offset);
            default -> new ElementBool(index, new int[] {1, 0, 1}, value, offset);
          };
      store.impose(c);
      IntVar[] vars = {index, value, list[0], list[2]};
      // two index values, each with one value of value, times the two values of a and of c
      assertThat(countAllSolutions(store, vars)).as("case %d", k).isEqualTo(8);
    }
    // with the offset Integer.MAX_VALUE no position has an index value; 1 + offset wrapped to
    // Integer.MIN_VALUE, which selected the first position
    for (int k = 0; k < 5; k++) {
      Store store = new Store();
      IntVar index = new IntVar(store, "index", Integer.MIN_VALUE, Integer.MIN_VALUE + 2);
      IntVar value = new IntVar(store, "value", 0, 9);
      IntVar[] list = {new IntVar(store, "a", 1, 1), new IntVar(store, "b", 0, 0)};
      int[] constants = {1, 0};
      store.impose(
          switch (k) {
            case 0 -> new ElementInteger(index, constants, value, max);
            case 1 -> new ElementIntegerFast(index, constants, value, max);
            case 2 -> new ElementVariable(index, list, value, max);
            case 3 -> new ElementVariableFast(index, list, value, max);
            default -> new ElementBool(index, constants, value, max);
          });
      assertThat(countAllSolutions(store, new IntVar[] {index, value})).as("case %d", k).isZero();
    }
  }

  @Test
  void argExtremumIndexesNoPositionPastIntegerMaxValue() {
    // position k has the index value k + 1 + offset; with the offset MAX - 2 the third of three
    // positions has none, and in int the index range 1 + offset .. 3 + offset wrapped. Over three
    // 0/1 variables the first maximum (minimum) is at the third position only for 0, 0, 1 (1, 1,
    // 0), so 7 of the 8 tuples are solutions; with the offset MAX no position has an index value.
    int max = Integer.MAX_VALUE;
    for (int offset : new int[] {max - 2, max}) {
      for (int k = 0; k < 3; k++) {
        Store store = new Store();
        IntervalDomain d = new IntervalDomain(Integer.MIN_VALUE, Integer.MIN_VALUE + 2);
        d.unionAdapt(max - 1, max);
        IntVar index = new IntVar(store, "index", d);
        IntVar[] list = new IntVar[3];
        for (int i = 0; i < 3; i++) {
          list[i] = new IntVar(store, "x" + i, 0, 1);
        }
        store.impose(
            switch (k) {
              case 0 -> new ArgMax(list, index, offset);
              case 1 -> new ArgMin(list, index, offset);
              default -> new ArgMaxMonotone(list, new int[3][], new int[3], index, offset);
            });
        IntVar[] vars = {index, list[0], list[1], list[2]};
        assertThat(countAllSolutions(store, vars))
            .as("offset %d case %d", offset, k)
            .isEqualTo(offset == max ? 0 : 7);
      }
    }
  }

  @Test
  void alldiffBoundsKeepTheEndsOfTheIntRange() {
    // the Hall interval sweep of Alldiff works on half-open bounds max + 1 and on the capacities
    // of intervals between bounds, in int: max + 1 of Integer.MAX_VALUE wrapped and a capacity
    // beyond Integer.MAX_VALUE wrapped, so x = 0, y in {MAX - 4, MAX - 3, MAX - 1, MAX} kept one
    // value of y
    int max = Integer.MAX_VALUE;
    int min = Integer.MIN_VALUE;
    int[][][] domains = {
      {{0}, {max - 4, max - 3, max - 1, max}},
      {{max - 1, max}, {max - 1, max}, {max - 2, max - 1, max}},
      {{min}, {max}, {min, 0, max}},
      {{min, min + 1}, {min, min + 1}, {min, min + 1, min + 2}}
    };
    for (int k = 0; k < domains.length; k++) {
      int kk = k;
      assertTimeoutPreemptively(
          Duration.ofSeconds(10),
          () -> {
            Store store = new Store();
            IntVar[] v = new IntVar[domains[kk].length];
            for (int i = 0; i < v.length; i++) {
              IntervalDomain d = new IntervalDomain();
              for (int value : domains[kk][i]) {
                d.unionAdapt(value, value);
              }
              v[i] = new IntVar(store, "v" + i, d);
            }
            store.impose(new Alldiff(v));
            assertThat(countAllSolutions(store, v))
                .as("case %d", kk)
                .isEqualTo(new int[] {4, 2, 1, 2}[kk]);
          });
    }
  }

  @Test
  void alldistinctWalksIntervalsEndingAtMaxValue() {
    // with more values than its bit sets hold, Alldistinct lists the values of each interval with
    // an int that never passed an interval ending at Integer.MAX_VALUE: the walk wrapped and threw
    // ArrayIndexOutOfBoundsException at imposition
    int max = Integer.MAX_VALUE;
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          IntVar x = new IntVar(store, "x", max - 1000, max);
          IntVar y = new IntVar(store, "y", max - 1000, max);
          IntVar z = new IntVar(store, "z", max - 1, max);
          IntVar u = new IntVar(store, "u", max - 1, max);
          store.impose(new Alldistinct(new IntVar[] {x, y, z, u}));
          assertThat(store.consistency()).isTrue();
          assertThat(x.max()).isEqualTo(max - 2);
          assertThat(y.max()).isEqualTo(max - 2);
          store.setLevel(1);
          x.domain.in(1, x, max - 2, max - 2);
          assertThat(store.consistency()).isTrue();
          assertThat(y.max()).isEqualTo(max - 3);
        });
  }

  @Test
  void valuesWalksRunsEndingAtMaxValue() {
    // Values walked each run of a domain up to its end with an int: a run ending at
    // Integer.MAX_VALUE wrapped and indexed its value arrays out of bounds
    int max = Integer.MAX_VALUE;
    int[][][] domains = {
      {{max - 1, max}, {max - 1, max}, {1, 2}},
      {{max - 1, max}, {max}, {1, 2}},
      {{max - 2, max - 1, max}, {max - 1, max}, {max}, {1, 3}},
      {{0, max}, {0, max}, {max}, {1, 2}}
    };
    int[] expected = {4, 2, 6, 4};
    for (int k = 0; k < domains.length; k++) {
      int kk = k;
      assertTimeoutPreemptively(
          Duration.ofSeconds(10),
          () -> {
            Store store = new Store();
            int[][] c = domains[kk];
            IntVar[] all = new IntVar[c.length];
            for (int i = 0; i < c.length - 1; i++) {
              IntervalDomain d = new IntervalDomain();
              for (int value : c[i]) {
                d.unionAdapt(value, value);
              }
              all[i] = new IntVar(store, "v" + i, d);
            }
            all[c.length - 1] = new IntVar(store, "n", c[c.length - 1][0], c[c.length - 1][1]);
            store.impose(new Values(Arrays.copyOf(all, c.length - 1), all[c.length - 1]));
            assertThat(countAllSolutions(store, all)).as("case %d", kk).isEqualTo(expected[kk]);
          });
    }
  }

  @Test
  void elementSimplificationListsPositionsUpToMaxValue() {
    // simplifying an element over fixed variables walked the index values lo..hi with an int: for
    // a list ending at index Integer.MAX_VALUE the walk wrapped and indexed the list out of bounds
    int max = Integer.MAX_VALUE;
    Store store = new Store();
    IntervalDomain d = new IntervalDomain(max - 2, max - 2);
    d.unionAdapt(max, max);
    IntVar index = new IntVar(store, "index", d);
    IntVar[] list = {new IntVar(store, 5, 5), new IntVar(store, 0, 9), new IntVar(store, 7, 7)};
    IntVar value = new IntVar(store, "value", 0, 9);
    List<Constraint> simplified =
        new ElementVariable(index, list, value, max - 3).simplify().orElseThrow();
    for (Constraint c : simplified) {
      store.impose(c);
    }
    IntVar[] vars = {index, value};
    assertThat(countAllSolutions(store, vars)).isEqualTo(2);
    assertThat(value.dom().toString()).isEqualTo("{5, 7}");
  }

  @Test
  void cumulativesKeepsMachinesUpToMaxValue() {
    // Cumulatives restricted the machines to firstMachine..firstMachine + m - 1 in int: with
    // machines numbered past Integer.MAX_VALUE the upper end wrapped and every task failed,
    // although the machines up to Integer.MAX_VALUE can run it
    int max = Integer.MAX_VALUE;
    for (int first : new int[] {max - 2, max - 1, max}) {
      Store store = new Store();
      IntVar start = new IntVar(store, "start", 0, 2);
      IntVar machine = new IntVar(store, "machine", max - 1, max);
      IntVar one = new IntVar(store, 1, 1);
      IntVar[] bounds = {one, one, one};
      store.impose(
          new Cumulatives(
              new IntVar[] {start},
              new IntVar[] {one},
              new IntVar[] {one},
              new IntVar[] {machine},
              bounds,
              true,
              first));
      assertThat(countAllSolutions(store, new IntVar[] {start, machine}))
          .as("first machine %d", first)
          .isEqualTo(first == max ? 3 : 6);
    }
  }

  @Test
  void fsmTuplesReachMaxValue() {
    // Fsm.transformIntoTuples walked the values of each arc with an int, which never passes
    // Integer.MAX_VALUE: an arc holding Integer.MAX_VALUE never ended
    int max = Integer.MAX_VALUE;
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          Fsm fsm = new Fsm();
          FsmState q0 = new FsmState();
          FsmState q1 = new FsmState();
          fsm.initState = q0;
          fsm.allStates.add(q0);
          fsm.allStates.add(q1);
          fsm.finalStates.add(q1);
          q0.addTransition(new FsmTransition(new IntervalDomain(max - 1, max), q1));
          IntVar x = new IntVar(store, "x", max - 2, max);
          assertThat(fsm.transformIntoTuples(new IntVar[] {x}))
              .isDeepEqualTo(new int[][] {{max - 1}, {max}});
        });
  }

  @Test
  void conjunctionSumWalksDomainsEndingAtMaxValue() {
    // ConjunctionSum walked the values of a variable up to its maximum with an int, which never
    // passes Integer.MAX_VALUE: the walk wrapped and indexed its cost arrays out of bounds; and a
    // literal value was within the domain when below base + span, which wrapped, so x = MAX - 2
    // cost nothing and sum = 1 or 2 was kept with it
    int max = Integer.MAX_VALUE;
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          IntVar x = new IntVar(store, "x", max - 3, max);
          IntVar sum = new IntVar(store, "sum", 1, 4);
          store.impose(
              new ConjunctionSum(
                  new IntVar[][] {{x}},
                  new int[][] {{max - 2}},
                  new boolean[][] {{true}},
                  new int[] {3},
                  sum));
          assertThat(countAllSolutions(store, new IntVar[] {x, sum})).isEqualTo(14);
        });
  }

  @Test
  void conjunctionSumKeepsLiteralsOnMinValue() {
    // ConjunctionSum marked "no literal x = a yet" with a = Integer.MIN_VALUE, so a term
    // x = Integer.MIN_VALUE charged every value of x and removed the solutions with sum < 3
    int min = Integer.MIN_VALUE;
    Store store = new Store();
    IntVar x = new IntVar(store, "x", min, min + 3);
    IntVar sum = new IntVar(store, "sum", 1, 4);
    store.impose(
        new ConjunctionSum(
            new IntVar[][] {{x}},
            new int[][] {{min}},
            new boolean[][] {{true}},
            new int[] {3},
            sum));
    assertThat(countAllSolutions(store, new IntVar[] {x, sum})).isEqualTo(14);
  }

  @Test
  void knapsackDpIsNotSatisfiedBySumsPastMaxValue() {
    // KnapsackDP.satisfied() clamped the weight and profit sums to the int range, so a weight of
    // Integer.MAX_VALUE + 1 matched the capacity Integer.MAX_VALUE
    int max = Integer.MAX_VALUE;
    Store store = new Store();
    IntVar[] quantity = {new IntVar(store, "q0", 1, 1), new IntVar(store, "q1", 1, 1)};
    IntVar capacity = new IntVar(store, "capacity", max, max);
    IntVar profit = new IntVar(store, "profit", max, max);
    KnapsackDP weightPast =
        new KnapsackDP(new int[] {max - 1, 1}, new int[] {max, 1}, quantity, capacity, profit);
    assertThat(weightPast.satisfied()).isFalse();
    KnapsackDP profitPast =
        new KnapsackDP(new int[] {max, 1}, new int[] {max - 1, 1}, quantity, capacity, profit);
    assertThat(profitPast.satisfied()).isFalse();
    KnapsackDP exact =
        new KnapsackDP(new int[] {max - 1, 1}, new int[] {max - 1, 1}, quantity, capacity, profit);
    assertThat(exact.satisfied()).isTrue();
  }

  @Test
  void binpackingIndexesItemsWithDomainsWiderThanTheIntRange() {
    // Binpacking listed the bins of an item from d.min() - minBin to d.max() - minBin in int: for
    // the item {-2..0, MAX} and minBin = -1, MAX - (-1) wrapped and the item was in no bin, so the
    // two packings were lost
    int max = Integer.MAX_VALUE;
    Store store = new Store();
    IntervalDomain d = new IntervalDomain(-2, 0);
    d.unionAdapt(max, max);
    IntVar item = new IntVar(store, "item", d);
    IntVar[] load = {new IntVar(store, "l0", 0, 2), new IntVar(store, "l1", 0, 2)};
    store.impose(new Binpacking(new IntVar[] {item}, load, new int[] {1}, -1));
    assertThat(countAllSolutions(store, new IntVar[] {item, load[0], load[1]})).isEqualTo(2);
  }

  @Test
  void binpackingKeepsBinsUpToMaxValue() {
    // Binpacking restricted the items to minBin..minBin + m - 1 in int, which wrapped past
    // Integer.MAX_VALUE so imposing failed, and walked the bins of an item to last + 1, which
    // wrapped for last = Integer.MAX_VALUE so the walk never ended
    int max = Integer.MAX_VALUE;
    for (int minBin : new int[] {max - 2, max - 1}) {
      for (boolean counted : new boolean[] {false, true}) {
        assertTimeoutPreemptively(
            Duration.ofSeconds(10),
            () -> {
              Store store = new Store();
              IntVar[] items = {
                new IntVar(store, "a", max - 1, max), new IntVar(store, "b", max - 1, max)
              };
              IntVar[] load = new IntVar[3];
              IntVar[] card = new IntVar[3];
              for (int j = 0; j < 3; j++) {
                load[j] = new IntVar(store, "l" + j, 0, 3);
                card[j] = new IntVar(store, "c" + j, 0, 2);
              }
              store.impose(
                  counted
                      ? new Binpacking(items, load, new int[] {1, 2}, minBin, card)
                      : new Binpacking(items, load, new int[] {1, 2}, minBin));
              // both items in MAX - 1 and MAX: four packings
              assertThat(countAllSolutions(store, items))
                  .as("minBin %d counted %b", minBin, counted)
                  .isEqualTo(4);
            });
      }
    }
  }

  @Test
  void strictIncreasingRejectsIntegerMaxValueBeforeIntegerMinValue() {
    // x[i - 1].min() + 1 and x[i].max() - 1 wrapped for the constants MAX and MIN, so neither
    // pass pruned and the chain MAX < MIN < x was accepted
    int max = Integer.MAX_VALUE;
    int min = Integer.MIN_VALUE;
    for (boolean decreasing : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar a = new IntVar(store, "a", max, max);
      IntVar b = new IntVar(store, "b", min, min);
      IntVar x = new IntVar(store, "x", 0, 3);
      store.impose(
          decreasing
              ? new Decreasing(new IntVar[] {x, b, a}, true)
              : new Increasing(new IntVar[] {a, b, x}, true));
      assertThat(countAllSolutions(store, new IntVar[] {x}))
          .as("decreasing %b", decreasing)
          .isZero();
    }
  }

  @Test
  void binaryBitTableExplanationCitesSupportsAtTheIntegerEnds() {
    // belowMax == MIN and aboveMin == MAX meant "no support beyond the bounds", so a support at
    // MIN or MAX was dropped from the reason of x >= 1, which was then empty although (0, MIN)
    // is a solution; and the walk over the values of y never ended at MAX
    int max = Integer.MAX_VALUE;
    int min = Integer.MIN_VALUE;
    for (boolean low : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 1);
      IntVar y = low ? new IntVar(store, "y", min, min + 1) : new IntVar(store, "y", max - 1, max);
      int[][] tuples =
          low ? new int[][] {{0, min}, {1, min + 1}} : new int[][] {{0, max}, {1, max - 1}};
      AtomicTrail trail = new AtomicTrail(store);
      BinaryBitTable c = new BinaryBitTable(x, y, tuples);
      store.impose(c);
      assertThat(store.consistency()).isTrue();
      store.setLevel(1);
      if (low) {
        y.domain.inMin(1, y, min + 1);
      } else {
        y.domain.inMax(1, y, max - 1);
      }
      assertThat(store.consistency()).isTrue();
      int entry = -1;
      for (int e = 0; e < trail.size(); e++) {
        if (trail.reason(e) == c && trail.variable(e) == x) {
          entry = e;
        }
      }
      assertThat(entry).as("low %b", low).isNotNegative();
      EntryList reason = new EntryList();
      assertThat(c.explain(trail, entry, reason)).isTrue();
      assertThat(reason.size()).as("low %b", low).isEqualTo(1);
      assertThat(trail.variable(reason.get(0))).isSameAs(y);
      trail.detach();
    }
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          IntVar x = new IntVar(store, "x", 0, 1);
          IntVar y = new IntVar(store, "y", max - 1, max);
          AtomicTrail trail = new AtomicTrail(store);
          BinaryBitTable c = new BinaryBitTable(x, y, new int[][] {{0, max - 1}, {1, max}});
          store.impose(c);
          assertThat(store.consistency()).isTrue();
          store.setLevel(1);
          y.domain.inMax(1, y, max - 1);
          x.domain.in(1, x, 1, 1);
          boolean consistent;
          try {
            consistent = store.consistency();
          } catch (FailException e) {
            consistent = false;
          }
          assertThat(consistent).isFalse();
          EntryList reason = new EntryList();
          assertThat(c.explainFailure(trail, reason)).isTrue();
          assertThat(reason.size()).isPositive();
          trail.detach();
        });
  }

  @Test
  void tableCoverAndCostNetworkBoundExplainRemovalsUpToIntegerMaxValue() {
    // the walks over the removed values ran on an int, and w <= Integer.MAX_VALUE always holds:
    // TableCover walked the whole int range before it gave up (the generic reason) and
    // CostNetworkBound never ended
    int max = Integer.MAX_VALUE;
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          IntVar x = new IntVar(store, "x", max - 3, max);
          IntVar y = new IntVar(store, "y", max - 3, max);
          AtomicTrail trail = new AtomicTrail(store);
          store.setLevel(1);
          // group 0 covers max, so the tuple of group 1 on max is removed
          TableCover c =
              new TableCover(
                  new IntVar[][] {{x}, {y}}, new int[][][] {{{max}}, {{max - 1}, {max}}}, false);
          store.impose(c);
          assertThat(store.consistency()).isTrue();
          assertThat(y.max()).isEqualTo(max - 1);
          int explained = 0;
          for (int e = 0; e < trail.size(); e++) {
            if (trail.reason(e) == c) {
              assertThat(c.explain(trail, e, new EntryList())).as(trail.atomString(e)).isTrue();
              explained++;
            }
          }
          assertThat(explained).isPositive();
          trail.detach();
        });
    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store store = new Store();
          IntVar x = new IntVar(store, "x", max - 1, max);
          IntVar w = new IntVar(store, "w", 0, 1);
          IntVar z = new IntVar(store, "z", 0, 20);
          CostNetwork network = new CostNetwork(new int[][] {{max - 1, max}, {0, 1}});
          network.addUnary(0, 1, 10);
          network.addUnary(1, 1, 3);
          AtomicTrail trail = new AtomicTrail(store);
          CostNetworkBound c = new CostNetworkBound(z, false, new IntVar[] {x, w}, network);
          store.impose(c);
          assertThat(store.consistency()).isTrue();
          store.setLevel(1);
          z.domain.inMax(1, z, 5);
          assertThat(store.consistency()).isTrue();
          assertThat(x.max()).isEqualTo(max - 1);
          int explained = 0;
          for (int e = 0; e < trail.size(); e++) {
            if (trail.reason(e) == c && trail.variable(e) == x) {
              EntryList reason = new EntryList();
              assertThat(c.explain(trail, e, reason)).isTrue();
              assertThat(reason.size()).isPositive();
              explained++;
            }
          }
          assertThat(explained).isPositive();
          trail.detach();
        });
  }

  // CumulativeBasic posted alone, Cumulatives and MultiCumulative computed the end of a task as an
  // int: two tasks fixed at Integer.MAX_VALUE with duration 1 ended at Integer.MIN_VALUE, had no
  // compulsory part and were both accepted on a resource of capacity 1
  @Test
  void schedulingConstraintsRejectTasksEndingPastIntegerMaxValue() {
    int max = Integer.MAX_VALUE;
    for (int kind = 0; kind < 3; kind++) {
      for (int last : new int[] {max - 1, max}) {
        Store store = new Store();
        IntVar[] s = {new IntVar(store, "a", max - 2, last), new IntVar(store, "b", max - 2, last)};
        IntVar one = new IntVar(store, "one", 1, 1);
        IntVar[] ones = {one, one};
        Supplier<Constraint> c =
            switch (kind) {
              case 0 -> () -> new CumulativeBasic(s, ones, ones, one);
              case 1 -> () -> new Cumulatives(s, ones, ones, ones, new IntVar[] {one}, true, 1);
              default ->
                  () ->
                      new MultiCumulative(
                          s, new int[] {1, 1}, new int[][] {{1, 1}}, new IntVar[] {one});
            };
        if (last == max) {
          assertThatThrownBy(c::get).as("kind %d", kind).isInstanceOf(ArithmeticException.class);
        } else {
          // tasks that end at Integer.MAX_VALUE at the latest are kept: one at MAX - 2, one at MAX
          // - 1
          store.impose(c.get());
          assertThat(countAllSolutions(store, s)).as("kind %d", kind).isEqualTo(2);
        }
      }
    }
  }

  // the time table computed the room left for the duration of a task as date - lastStart in int;
  // for a start window wider than Integer.MAX_VALUE it wrapped to a negative bound and the task
  // lost every duration
  @Test
  void cumulativeTimetableKeepsDurationsOfStartWindowsWiderThanIntegerMaxValue() {
    for (boolean basic : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar sa = new IntVar(store, "sa", -2_000_000_000, -2_000_000_000);
      sa.addDom(2_000_000_000, 2_000_000_000);
      IntVar da = new IntVar(store, "da", 1, 3);
      IntVar[] s = {sa, new IntVar(store, "sb", 2_000_000_000, 2_000_000_000)};
      IntVar[] d = {da, new IntVar(store, "db", 2, 2)};
      IntVar one = new IntVar(store, "one", 1, 1);
      IntVar[] u = {one, one};
      store.impose(basic ? new CumulativeBasic(s, d, u, one) : new Cumulative(s, d, u, one));
      // a at -2000000000 with any duration, never at 2000000000 next to b
      assertThat(countAllSolutions(store, new IntVar[] {sa, da}))
          .as("basic %b", basic)
          .isEqualTo(3);
    }
  }

  // Cumulatives bounded the duration of a task with a fixed start by its first forbidden time in
  // int: a start near Integer.MIN_VALUE more than Integer.MAX_VALUE before it gave a negative bound
  @Test
  void cumulativesKeepsDurationsOfTasksMoreThanIntegerMaxValueApart() {
    Store store = new Store();
    IntVar s1 = new IntVar(store, "s1", 4, 4);
    IntVar d1 = new IntVar(store, "d1", 1, 3);
    IntVar s2 = new IntVar(store, "s2", Integer.MIN_VALUE, Integer.MIN_VALUE);
    s2.addDom(4, 4);
    IntVar d2 = new IntVar(store, "d2", 1, 2);
    IntVar two = new IntVar(store, "two", 2, 2);
    IntVar one = new IntVar(store, "one", 1, 1);
    store.impose(
        new Cumulatives(
            new IntVar[] {s1, s2},
            new IntVar[] {d1, d2},
            new IntVar[] {two, two},
            new IntVar[] {one, one},
            new IntVar[] {two},
            true,
            1));
    // the second task runs at Integer.MIN_VALUE, any durations
    assertThat(countAllSolutions(store, new IntVar[] {s1, d1, s2, d2})).isEqualTo(6);
  }

  // Nooverlap, Diffn, Diff2, Disjoint and DisjointConditional computed the end of a rectangle as
  // an int: two unit squares at x = Integer.MAX_VALUE ended at Integer.MIN_VALUE and were accepted
  // on top of each other
  @Test
  void rectanglesEndingPastIntegerMaxValueAreRejected() {
    int max = Integer.MAX_VALUE;
    for (int kind = 0; kind < 5; kind++) {
      Store store = new Store();
      IntVar[] x = {new IntVar(store, "x0", max, max), new IntVar(store, "x1", max, max)};
      IntVar zero = new IntVar(store, "zero", 0, 0);
      IntVar one = new IntVar(store, "one", 1, 1);
      IntVar[][] rectangles = {{x[0], zero, one, one}, {x[1], zero, one, one}};
      Supplier<Constraint> c =
          switch (kind) {
            case 0 -> () -> new Nooverlap(rectangles);
            case 1 -> () -> new Diffn(rectangles);
            case 2 -> () -> new Diff2(rectangles);
            case 3 -> () -> new Disjoint(rectangles);
            default ->
                () -> new DisjointConditional(rectangles, new ArrayList<>(), new ArrayList<>());
          };
      assertThatThrownBy(() -> store.impose(c.get()))
          .as("kind %d", kind)
          .isInstanceOf(ArithmeticException.class);
    }
  }

  // Diffn started its sweep line with a block at IntDomain.MIN_INT, so a compulsory part below
  // MIN_INT was never inserted and the sweep line lost its order: placements were removed
  @Test
  void diffnSweepKeepsBlocksBelowMinInt() {
    int min = Integer.MIN_VALUE;
    int[][][] box = {
      {{min + 1}, {1}, {min, min + 1, min + 2}, {2, 3}},
      {{min, min + 1}, {1}, {min, min + 1, min + 2}, {1}},
      {{min, min + 1, min + 2}, {1, 2}, {min, min + 1, min + 2}, {1}}
    };
    // a placement, fixed one variable after the other: x, lx, y, ly of each rectangle
    int[] placement = {min + 1, 1, min, 2, min, 1, min + 1, 1, min, 2, min + 2, 1};
    Store store = new Store();
    IntVar[] all = new IntVar[12];
    IntVar[][] rectangles = new IntVar[3][];
    for (int i = 0; i < 3; i++) {
      for (int k = 0; k < 4; k++) {
        all[4 * i + k] = new IntVar(store, "r" + i + "_" + k);
        for (int value : box[i][k]) {
          all[4 * i + k].addDom(value, value);
        }
      }
      rectangles[i] = new IntVar[] {all[4 * i], all[4 * i + 2], all[4 * i + 1], all[4 * i + 3]};
    }
    store.impose(new Diffn(rectangles));
    assertThat(store.consistency()).isTrue();
    for (int k = 0; k < 12; k++) {
      store.setLevel(store.level + 1);
      all[k].domain.in(store.level, all[k], placement[k], placement[k]);
      assertThat(store.consistency()).as("variable %d", k).isTrue();
    }
  }

  // Nooverlap and Diffn computed widths of windows, distances and areas of rectangles that lie
  // more than Integer.MAX_VALUE apart in int (and the area of a window close to 2^32 square in
  // long): they failed or removed placements
  @Test
  void nooverlapAndDiffnKeepRectanglesMoreThanIntegerMaxValueApart() {
    Random r = new Random(7);
    for (int run = 0; run < 150; run++) {
      int[][][] box = farApartRectangles(r, 2 + r.nextInt(2));
      long expected = countRectanglePlacements(box);
      for (int kind = 0; kind < 4; kind++) {
        assertThat(countRectangles(box, kind)).as("run %d kind %d", run, kind).isEqualTo(expected);
      }
    }
  }

  // the decompositions of Diffn and DiffnDecomposed made the span of the rectangles a variable
  // 0..max - min computed in int, empty for a span past Integer.MAX_VALUE: such spans are rejected
  @Test
  void diffnDecompositionsRejectSpansPastIntegerMaxValue() {
    for (boolean own : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", Integer.MIN_VALUE, Integer.MIN_VALUE);
      IntVar x1 = new IntVar(store, "x1", 2_000_000_000, 2_000_000_000);
      IntVar zero = new IntVar(store, "zero", 0, 0);
      IntVar one = new IntVar(store, "one", 1, 1);
      IntVar[][] rectangles = {{x0, zero, one, one}, {x1, zero, one, one}};
      assertThatThrownBy(
              () ->
                  store.imposeDecomposition(
                      own ? new DiffnDecomposed(rectangles) : new Diffn(rectangles)))
          .as("own %b", own)
          .isInstanceOf(ArithmeticException.class);
    }
  }

  // Diff2 and Disjoint started the bounding box of their area check at 0 and IntDomain.MAX_INT and
  // computed widths, distances and areas in int: rectangles near Integer.MIN_VALUE or more than
  // Integer.MAX_VALUE apart failed
  @Test
  void diff2AndDisjointKeepRectanglesMoreThanIntegerMaxValueApart() {
    Random r = new Random(8);
    for (int run = 0; run < 150; run++) {
      int[][][] box = farApartRectangles(r, 2 + r.nextInt(2));
      long expected = countRectanglePlacements(box);
      for (int kind = 4; kind < 6; kind++) {
        assertThat(countRectangles(box, kind)).as("run %d kind %d", run, kind).isEqualTo(expected);
      }
    }
  }

  // DisjointConditional had the same int widths and bounding box as Diff2, and removed origins
  // through a domain bounded by MIN_INT..MAX_INT, which also removed the origins beyond it
  @Test
  void disjointConditionalKeepsRectanglesMoreThanIntegerMaxValueApart() {
    Random r = new Random(9);
    for (int run = 0; run < 150; run++) {
      int[][][] box = farApartRectangles(r, 2 + r.nextInt(2));
      assertThat(countRectangles(box, 6))
          .as("run %d", run)
          .isEqualTo(countRectanglePlacements(box));
    }
  }

  /**
   * Random rectangles {x, lx, y, ly} (value lists) whose origins lie near Integer.MIN_VALUE, near
   * Integer.MAX_VALUE, near 0 and at +-2000000000, often several of them in one domain, and that
   * end by Integer.MAX_VALUE.
   */
  private static int[][][] farApartRectangles(Random r, int n) {
    int[] bases = {
      Integer.MIN_VALUE,
      Integer.MIN_VALUE + 2,
      -2_000_000_000,
      0,
      2_000_000_000,
      Integer.MAX_VALUE - 6
    };
    int[][][] box = new int[n][][];
    for (int i = 0; i < n; i++) {
      box[i] = new int[4][];
      for (int d = 0; d < 2; d++) {
        TreeSet<Integer> origins = new TreeSet<>();
        int values = d == 0 ? 1 + r.nextInt(3) : 1 + r.nextInt(2);
        for (int k = 0; k < values; k++) {
          origins.add(bases[r.nextInt(bases.length)] + r.nextInt(3));
        }
        box[i][2 * d] = origins.stream().mapToInt(Integer::intValue).toArray();
        box[i][2 * d + 1] =
            d == 0 && r.nextBoolean() ? new int[] {1, 2} : new int[] {1 + r.nextInt(2)};
      }
    }
    return box;
  }

  // the placements of the rectangles box[i] = {x, lx, y, ly} that overlap pairwise in no dimension
  private static long countRectanglePlacements(int[][][] box) {
    int n = box.length;
    long[] v = new long[4 * n];
    return countRectanglePlacements(box, v, 0);
  }

  private static long countRectanglePlacements(int[][][] box, long[] v, int k) {
    if (k == v.length) {
      for (int i = 0; i < box.length; i++) {
        for (int j = i + 1; j < box.length; j++) {
          boolean x = v[4 * i] < v[4 * j] + v[4 * j + 1] && v[4 * j] < v[4 * i] + v[4 * i + 1];
          boolean y =
              v[4 * i + 2] < v[4 * j + 2] + v[4 * j + 3]
                  && v[4 * j + 2] < v[4 * i + 2] + v[4 * i + 3];
          if (x && y) {
            return 0;
          }
        }
      }
      return 1;
    }
    long count = 0;
    for (int value : box[k / 4][k % 4]) {
      v[k] = value;
      count += countRectanglePlacements(box, v, k + 1);
    }
    return count;
  }

  // the solutions of one of the non-overlap constraints over the rectangles box[i] = {x, lx, y, ly}
  private static long countRectangles(int[][][] box, int kind) {
    Store store = new Store();
    int n = box.length;
    IntVar[] all = new IntVar[4 * n];
    IntVar[][] rectangles = new IntVar[n][];
    for (int i = 0; i < n; i++) {
      for (int k = 0; k < 4; k++) {
        IntVar v = new IntVar(store, "r" + i + "_" + k);
        for (int value : box[i][k]) {
          v.addDom(value, value);
        }
        all[4 * i + k] = v;
      }
      rectangles[i] = new IntVar[] {all[4 * i], all[4 * i + 2], all[4 * i + 1], all[4 * i + 3]};
    }
    Diffn energetic = new Diffn(rectangles);
    energetic.setEnergetic(1);
    store.impose(
        switch (kind) {
          case 0 -> new Nooverlap(rectangles);
          case 1 -> new Diffn(rectangles);
          case 2 -> new Diffn(rectangles, false);
          case 3 -> energetic;
          case 4 -> new Diff2(rectangles);
          case 5 -> new Disjoint(rectangles);
          default -> new DisjointConditional(rectangles, new ArrayList<>(), new ArrayList<>());
        });
    return countAllSolutions(store, all);
  }

  @Test
  void valuesCliquesSeeAValueOfAVariableBeyondTheIntegerRangeOfDomains() {
    // x - y + t = 2e9 forces x != y unless t can be 2e9. ValuesCliques took a value beyond
    // MIN_INT..MAX_INT for one no domain holds, linked x and y as different and so made Values
    // drop the 4 solutions with x = y, t = 2e9, n = 1. x >= y leaves 10 pairs.
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 3);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar t = new IntVar(store, "t", 0, 2_000_000_000);
    IntVar n = new IntVar(store, "n", 1, 2);
    store.impose(new LinearInt(new IntVar[] {x, y, t}, new int[] {1, -1, 1}, "==", 2_000_000_000));
    store.impose(new Values(new IntVar[] {x, y}, n));
    assertThat(countAllSolutions(store, new IntVar[] {x, y, n, t})).isEqualTo(10);
  }

  @Test
  void valuesCliquesReadTheRootValuesOfADomainChangedInPlace() {
    // z = x + y forces z != x only if y cannot be 0 at the root. y spans more than 64 values, so
    // its LazyBitSetDomain is changed in place and has no previous domain: ValuesCliques took y
    // as pruned by the decision y >= 5 for its root domain, linked x and z for the whole search
    // and so failed x = z = 3 with y = 0 and one value after the backtrack
    Store store = new Store();
    IntVar y = new IntVar(store, "y", 0, 100);
    IntVar x = new IntVar(store, "x", 0, 10);
    IntVar z = new IntVar(store, "z", 0, 110);
    IntVar n = new IntVar(store, "n", 1, 2);
    store.impose(new XplusYeqZ(x, y, z));
    store.impose(new Values(new IntVar[] {x, z}, n));
    assertThat(store.consistency()).isTrue();
    store.setLevel(1);
    y.domain.inMin(1, y, 5);
    assertThat(store.consistency()).isTrue();
    store.removeLevel(1);
    store.setLevel(0);
    store.setLevel(1);
    y.domain.in(1, y, 0, 0);
    x.domain.in(1, x, 3, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(n.value()).isEqualTo(1);
  }

  @Test
  void valuesCliquesReadTheRootConstraintsOfADomainChangedInPlace() {
    // x != y imposed by a decision above the root: ValuesCliques read the constraints of x from
    // its LazyBitSetDomain as it was then, which is changed in place, linked x and y for the whole
    // search and so failed x = y = 3 with one value in the other branch
    for (int hi : new int[] {100, 100_000}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, hi);
      IntVar y = new IntVar(store, "y", 0, hi);
      IntVar n = new IntVar(store, "n", 1, 2);
      store.impose(new Values(new IntVar[] {x, y}, n));
      assertThat(store.consistency()).isTrue();
      store.setLevel(1);
      store.impose(new XneqY(x, y));
      assertThat(store.consistency()).isTrue();
      store.setLevel(2);
      x.domain.in(2, x, 0, 5);
      assertThat(store.consistency()).isTrue();
      store.removeLevel(2);
      store.setLevel(1);
      store.removeLevel(1);
      store.setLevel(0);
      store.setLevel(1);
      x.domain.in(1, x, 3, 3);
      y.domain.in(1, y, 3, 3);
      assertThat(store.consistency()).as("hi " + hi).isTrue();
      assertThat(n.value()).isEqualTo(1);
    }
  }

  @Test
  void disjointConditionalKeepsRectanglesApartBeyondTheIntegerRangeOfDomains() {
    // DisjointConditional started the end of the rectangles that block an origin at MAX_INT, so
    // beyond it it found no forbidden origins and accepted two overlapping fixed squares; it
    // removed them through a domain that ends at MIN_INT..MAX_INT, which fails an origin beyond
    // (ArrayIndexOutOfBoundsException for a small dense one); and its area check subtracted the
    // bounds in int, which wrapped near Integer.MIN_VALUE and failed squares side by side
    for (int k : new int[] {600_000_000, Integer.MAX_VALUE - 10}) {
      Store store = new Store();
      List<List<? extends IntVar>> rects = new ArrayList<>();
      rects.add(
          List.of(fixed(store, k + 1), fixed(store, k + 1), fixed(store, 2), fixed(store, 2)));
      rects.add(
          List.of(fixed(store, k + 2), fixed(store, k + 2), fixed(store, 2), fixed(store, 2)));
      store.impose(new DisjointConditional(rects, new ArrayList<>(), new ArrayList<IntVar>()));
      assertThat(store.consistency()).as("k = " + k).isFalse();
    }
    for (int k : new int[] {600_000_000, Integer.MIN_VALUE}) {
      Store store = new Store();
      List<List<? extends IntVar>> rects = new ArrayList<>();
      IntVar x = new IntVar(store, "x", k, k + 3);
      rects.add(List.of(fixed(store, k + 1), fixed(store, k), fixed(store, 2), fixed(store, 1)));
      rects.add(List.of(x, fixed(store, k), fixed(store, 1), fixed(store, 1)));
      store.impose(new DisjointConditional(rects, new ArrayList<>(), new ArrayList<IntVar>()));
      assertThat(countAllSolutions(store, new IntVar[] {x})).as("k = " + k).isEqualTo(2);
    }
  }

  private static IntVar fixed(Store store, int v) {
    return new IntVar(store, v, v);
  }

  @Test
  void xdivYeqZAndXmulYeqZAreNotSatisfiedByAQuotientOrProductBeyondTheIntRange() {
    // satisfied() divided in int, where Integer.MIN_VALUE / -1 is Integer.MIN_VALUE, so it
    // claimed a solution that consistency() rejects: the quotient 2^31 is no int
    Store store = new Store();
    XdivYeqZ c =
        new XdivYeqZ(
            fixed(store, Integer.MIN_VALUE), fixed(store, -1), fixed(store, Integer.MIN_VALUE));
    assertThat(c.satisfied()).isFalse();
    store.impose(c);
    assertThat(store.consistency()).isFalse();
    assertThat(new XdivYeqZ(fixed(store, -7), fixed(store, 2), fixed(store, -3)).satisfied())
        .isTrue();
    // XmulYeqZ multiplied in int: 65536 * 65536 wrapped to 0
    assertThat(new XmulYeqZ(fixed(store, 65536), fixed(store, 65536), fixed(store, 0)).satisfied())
        .isFalse();
    assertThat(new XmulYeqZ(fixed(store, -3), fixed(store, 5), fixed(store, -15)).satisfied())
        .isTrue();
  }

  // A geost model: object i has the coordinate values coords[i][j] in dimension j, any shape of
  // shapeBoxes (each box {offset0, length0, offset1, length1, ...}), a start in starts[i] (0 when
  // starts is null) and duration 1, with NonOverlapping on dims (time is dimension k) and, when
  // area is not null, InArea of the box {origin0, length0, ...}: the solutions found by search
  // and, as the second element, by brute force in longs; {hole origin0, hole length0, ...} after
  // the area adds a hole to it
  private static long[] geostEndsCounts(
      int[][][] coords, int[][][] shapeBoxes, int[][] starts, int[] dims, int[] area) {
    return geostEndsCounts(coords, shapeBoxes, starts, dims, area, false);
  }

  // the same with the origins of the objects lexicographically ordered by LexChain when lex holds
  private static long[] geostEndsCounts(
      int[][][] coords, int[][][] shapeBoxes, int[][] starts, int[] dims, int[] area, boolean lex) {
    Store store = new Store();
    int n = coords.length;
    int k = coords[0].length;
    List<Shape> shapes = new ArrayList<>();
    for (int s = 0; s < shapeBoxes.length; s++) {
      List<Dbox> boxes = new ArrayList<>();
      for (int[] b : shapeBoxes[s]) {
        int[] origin = new int[k];
        int[] length = new int[k];
        for (int j = 0; j < k; j++) {
          origin[j] = b[2 * j];
          length[j] = b[2 * j + 1];
        }
        boxes.add(new Dbox(origin, length));
      }
      shapes.add(new Shape(s, boxes));
    }
    IntVar[] vars = new IntVar[n * (k + 2)];
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      IntVar[] origin = new IntVar[k];
      for (int j = 0; j < k; j++) {
        origin[j] = new IntVar(store);
        for (int v : coords[i][j]) {
          origin[j].addDom(v, v);
        }
        vars[i * (k + 2) + j] = origin[j];
      }
      IntVar shape = new IntVar(store, 0, shapeBoxes.length - 1);
      IntVar start = new IntVar(store);
      IntVar end = new IntVar(store);
      for (int t : starts == null ? new int[] {0} : starts[i]) {
        start.addDom(t, t);
        end.addDom(t + 1, t + 1);
      }
      vars[i * (k + 2) + k] = shape;
      vars[i * (k + 2) + k + 1] = start;
      objects.add(new GeostObject(i, origin, shape, start, new IntVar(store, 1, 1), end));
    }
    boolean time = dims[dims.length - 1] == k;
    long expected =
        bruteForce(
                vars,
                t -> {
                  for (int i = 0; lex && i + 1 < n; i++) {
                    int order = 0;
                    for (int j = 0; j < k && order == 0; j++) {
                      order = Integer.compare(t[i * (k + 2) + j], t[(i + 1) * (k + 2) + j]);
                    }
                    if (order > 0) {
                      return false;
                    }
                  }
                  for (int i = 0; i < n; i++) {
                    int oi = i * (k + 2);
                    for (int[] b : shapeBoxes[t[oi + k]]) {
                      boolean inHole = area != null && area.length > 2 * k;
                      for (int j = 0; inHole && j < k; j++) {
                        long from = (long) t[oi + j] + b[2 * j];
                        long hole = area[2 * k + 2 * j];
                        inHole =
                            from < hole + area[2 * k + 2 * j + 1] && hole < from + b[2 * j + 1];
                      }
                      if (inHole) {
                        return false;
                      }
                      for (int j = 0; area != null && j < k; j++) {
                        long from = (long) t[oi + j] + b[2 * j];
                        if (from < area[2 * j]
                            || from + b[2 * j + 1] > (long) area[2 * j] + area[2 * j + 1]) {
                          return false;
                        }
                      }
                    }
                    for (int i2 = i + 1; i2 < n; i2++) {
                      int oj = i2 * (k + 2);
                      if (time && t[oi + k + 1] != t[oj + k + 1]) {
                        continue;
                      }
                      for (int[] b : shapeBoxes[t[oi + k]]) {
                        for (int[] c : shapeBoxes[t[oj + k]]) {
                          boolean overlap = true;
                          for (int j : dims) {
                            if (j < k) {
                              long from = (long) t[oi + j] + b[2 * j];
                              long other = (long) t[oj + j] + c[2 * j];
                              overlap &= from < other + c[2 * j + 1] && other < from + b[2 * j + 1];
                            }
                          }
                          if (overlap) {
                            return false;
                          }
                        }
                      }
                    }
                  }
                  return true;
                })
            .size();
    List<ExternalConstraint> constraints = new ArrayList<>();
    constraints.add(new NonOverlapping(objects, dims));
    if (area != null) {
      int[] origin = new int[k];
      int[] length = new int[k];
      for (int j = 0; j < k; j++) {
        origin[j] = area[2 * j];
        length[j] = area[2 * j + 1];
      }
      List<Dbox> holes = new ArrayList<>();
      if (area.length > 2 * k) {
        int[] holeOrigin = new int[k];
        int[] holeLength = new int[k];
        for (int j = 0; j < k; j++) {
          holeOrigin[j] = area[2 * k + 2 * j];
          holeLength[j] = area[2 * k + 2 * j + 1];
        }
        holes.add(new Dbox(holeOrigin, holeLength));
      }
      constraints.add(new InArea(new Dbox(origin, length), holes));
    }
    if (lex) {
      constraints.add(
          new org.jacop.constraints.geost.LexChain(objects.toArray(new GeostObject[0])));
    }
    store.impose(new Geost(objects, constraints, shapes));
    return new long[] {countAllSolutions(store, vars), expected};
  }

  @Test
  void geostPlacesAnObjectAtIntegerMinValue() {
    // pruneMin and pruneMax answered Integer.MAX_VALUE and MIN_VALUE for "no feasible position",
    // so an object whose largest position was Integer.MIN_VALUE lost its shape, and the next
    // candidate max + 1 wrapped at Integer.MAX_VALUE
    int low = Integer.MIN_VALUE;
    int far = -2_147_483_000;
    long[] counts =
        geostEndsCounts(
            new int[][][] {
              {{low + 4, low + 5}, {0, 1}}, {{low, low + 1, far, far + 1}, {0}},
            },
            new int[][][] {{{0, 2, 0, 1}}, {{0, 2, 0, 3}}},
            null,
            new int[] {0, 1},
            null);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(64);
  }

  @Test
  void geostKeepsStartPlusDurationAtTheEndsOfTheIntegers() {
    // the time constraint shifted the end by -start, which wrapped for a start at
    // Integer.MIN_VALUE, and its bounds (end - duration, end - start) wrapped as ints
    int low = Integer.MIN_VALUE;
    int high = Integer.MAX_VALUE - 1;
    long[] counts =
        geostEndsCounts(
            new int[][][] {{{0, 1}}, {{0, 1}}, {{1}}},
            new int[][][] {{{0, 1}}},
            new int[][] {{low, low + 1, high}, {low, high}, {low, 7}},
            new int[] {0, 1},
            null);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(32);
  }

  @Test
  void geostSweepsOverHolesFarFromZero() {
    // the box of a hole in a domain covered the range [-2^30, 2^30) in the other dimensions, which
    // misses a point beyond it, and had the length next - previous - 1 as an int, which wrapped for
    // a hole wider than Integer.MAX_VALUE: the sweep went back and never ended
    int a = -2_000_000_000;
    int low = Integer.MIN_VALUE + 3;
    int high = Integer.MAX_VALUE - 5;
    int[][][][] coords = {
      {{{a, a + 2}, {a, a + 2}}, {{a, a + 2}, {a, a + 2}}},
      {{{low, high}, {-a, -a + 1}}, {{low, high}, {-a}}},
    };
    int[][][][] shapes = {{{{0, 1, 0, 1}}}, {{{0, 2, 0, 2}}}};
    for (int t = 0; t < coords.length; t++) {
      int[][][] instance = coords[t];
      int[][][] shape = shapes[t];
      long[] counts =
          assertTimeoutPreemptively(
              Duration.ofSeconds(20),
              () -> geostEndsCounts(instance, shape, null, new int[] {0, 1}, null));
      assertThat(counts[0]).as("instance %d", t).isEqualTo(counts[1]).isEqualTo(t == 0 ? 12 : 4);
    }
  }

  @Test
  void geostKeepsObjectsInAnAreaFarFromThem() {
    // the outbox of an allowed area before or after an object reached 2^30 - 1 past the area, so
    // it missed an object farther away and the sweep went back and ran forever; a forbidden area
    // covered the times in [-2^30, 2^30) only, and its outbox wrapped next to the ends
    int top = Integer.MAX_VALUE;
    int a = -2_000_000_000;
    long[] counts =
        assertTimeoutPreemptively(
            Duration.ofSeconds(20),
            () ->
                geostEndsCounts(
                    new int[][][] {
                      {{top - 4, top - 3, top - 2}, {a + 2}}, {{-top + 1, -a}, {0, 1}}
                    },
                    new int[][][] {{{0, 1, -1, 3}}},
                    null,
                    new int[] {0, 1},
                    new int[] {top - 4, 2, a + 1, 8}));
    assertThat(counts[0]).isEqualTo(counts[1]).isZero();
    int low = Integer.MIN_VALUE;
    counts =
        assertTimeoutPreemptively(
            Duration.ofSeconds(20),
            () ->
                geostEndsCounts(
                    new int[][][] {{{low, low + 1, low + 2, low + 4}}, {{low + 1, low + 3}}},
                    new int[][][] {{{0, 1}}, {{0, 2}}},
                    new int[][] {{-a, 0}, {a, 1}},
                    new int[] {0},
                    new int[] {low, 9, low + 2, 2}));
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(12);
  }

  @Test
  void geostKeepsObjectsOutOfAHoleOfAreaBeyondIntegerMaxValue() {
    // the area of a forbidden area was a product of ints, 2^16 * 2^16 wrapped to 0, and an
    // internal constraint of area 0 is filtered out: the hole was ignored
    int side = 1 << 16;
    long[] counts =
        geostEndsCounts(
            new int[][][] {{{5, side + 5}, {5}}},
            new int[][][] {{{0, 1, 0, 1}}},
            null,
            new int[] {0, 1},
            new int[] {0, 4 * side, 0, 4 * side, 0, side, 0, side});
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(1);
  }

  @Test
  void geostKeepsObjectsOffAnObstacleOfAreaBeyondIntegerMaxValue() {
    // the area of the frame of an obstacle was a product of ints, 50000 * 50000 wrapped below 0,
    // and an internal constraint of area 0 or less is filtered out: the obstacle was ignored
    int side = 50_000;
    long[] counts =
        geostEndsCounts(
            new int[][][] {{{0}, {0}}, {{5, side + 5}, {5}}},
            new int[][][] {{{0, side, 0, side}}, {{0, 1, 0, 1}}},
            null,
            new int[] {0, 1},
            null);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(6);
  }

  @Test
  void geostOrdersObjectsLexicographicallyBelowIntDomainMinInt() {
    // the region of origins lexicographically below the predecessor began at IntDomain.MIN_INT,
    // and the later dimensions covered IntDomain.MIN_INT..MAX_INT only, so the box missed an origin
    // beyond them: the sweep went back and ran forever
    int low = Integer.MIN_VALUE;
    long[] counts =
        assertTimeoutPreemptively(
            Duration.ofSeconds(20),
            () ->
                geostEndsCounts(
                    new int[][][] {
                      {{low, low + 1, low + 2, IntDomain.MIN_INT - 3}}, {{low, 1}}, {{low + 1, 3}}
                    },
                    new int[][][] {{{0, 2}}, {{0, 1}}},
                    null,
                    new int[] {0},
                    null,
                    true));
    assertThat(counts[0]).isEqualTo(counts[1]).isPositive();
    counts =
        assertTimeoutPreemptively(
            Duration.ofSeconds(20),
            () ->
                geostEndsCounts(
                    new int[][][] {{{0, 1}, {low, low + 3}}, {{0, 1}, {low + 1, 5}}},
                    new int[][][] {{{0, 1, 0, 1}}},
                    null,
                    new int[] {0, 1},
                    null,
                    true));
    assertThat(counts[0]).isEqualTo(counts[1]).isPositive();
  }

  @Test
  void geostKeepsObjectsApartAtTheEndsOfTheIntegers() {
    // the outboxes of an obstacle covered only IntDomain.MIN_INT..MAX_INT in a dimension that is
    // not selected and in time, and their bounds next to an obstacle near the ends wrapped as ints:
    // overlaps were accepted
    int low = Integer.MIN_VALUE;
    int top = Integer.MAX_VALUE;
    int a = 2_000_000_000;
    int[][][][] coords = {
      {{{top - 5, top - 3}, {a, a + 1}}, {{top - 5, top - 3}, {top - 5, top - 3}}},
      {{{low, low + 1}, {0}}, {{low, top - 6, top - 5}, {0}}},
      {
        {{low, low + 1, low + 2, IntDomain.MAX_INT - 2}, {0}},
        {{low, low + 1, a, a + 1}, {low}},
        {{low, low + 1}, {low, low + 1, -a + 2}}
      },
    };
    int[][][][] shapes = {
      {{{0, 2, 0, 1}}},
      {{{0, 3, 0, 1}, {0, 1, 1, 2}}},
      {{{0, 2, 0, 1}}, {{1, 1, 0, 1}, {2, 1, 1, 3}}},
    };
    int[][][] starts = {null, {{2, 3}, {low + 1, low + 2, 2, 3}}, null};
    int[][] dims = {{0}, {0, 1}, {0, 1}};
    long[] expected = {8, 32, 640};
    for (int t = 0; t < coords.length; t++) {
      long[] counts = geostEndsCounts(coords[t], shapes[t], starts[t], dims[t], null);
      assertThat(counts[0]).as("instance %d", t).isEqualTo(counts[1]).isEqualTo(expected[t]);
    }
  }

  @Test
  void geostKeepsTheFrameOfAShapeWithHolesOverAWideDimensionNotSelected() {
    // the frame of an obstacle whose shape has holes spanned its whole domain, scaled by 4, in a
    // dimension that is not selected: a domain wider than 2^29 wrapped, the frame covered places
    // the obstacle may leave free, and solutions were lost
    int top = Integer.MAX_VALUE;
    int a = -2_000_000_000;
    long[] counts =
        geostEndsCounts(
            new int[][][] {{{0, top - 5, top - 3}, {0, 1}}, {{a + 1, a + 2, a + 3, a + 4}, {1}}},
            new int[][][] {{{0, 2, 0, 1}, {0, 2, 2, 1}}},
            null,
            new int[] {1},
            null);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(12);
  }

  @Test
  void geostRejectsBoxesBeyondTheIntegers() {
    // the sweep computes the boxes of an object in ints, so a box that can reach beyond them
    // wrapped: overlaps were accepted and solutions lost. Such an object is rejected
    int top = Integer.MAX_VALUE;
    int low = Integer.MIN_VALUE;
    assertThatThrownBy(
            () ->
                geostEndsCounts(
                    new int[][][] {{{top}, {top}}, {{top}, {1, 2}}, {{top}, {0}}},
                    new int[][][] {{{-1, 2, 0, 3}, {2, 2, 0, 1}}},
                    null,
                    new int[] {0, 1},
                    null))
        .isInstanceOf(IllegalArgumentException.class);
    assertThatThrownBy(
            () ->
                geostEndsCounts(
                    new int[][][] {{{low, low + 1}}, {{0}}},
                    new int[][][] {{{-2, 3}}},
                    null,
                    new int[] {0},
                    null))
        .isInstanceOf(IllegalArgumentException.class);
    // the end of a box at Integer.MAX_VALUE and its start at Integer.MIN_VALUE are kept
    long[] counts =
        geostEndsCounts(
            new int[][][] {{{low + 2, top - 3}}, {{low + 2, top - 3}}},
            new int[][][] {{{-2, 3}}},
            null,
            new int[] {0},
            null);
    assertThat(counts[0]).isEqualTo(counts[1]).isEqualTo(2);
  }

  @Test
  void reifiedInRemovesNoWideRangeValueByValueUnderLcg() {
    // set_in_reif(y, {-1, 2000000}, b) with b fixed in search: under lazy clause generation every
    // value of y removed between -1 and 2000000 was a != atom of its own; with values near 2^29
    // the enumeration ran out of memory. A large y now takes the bounds of its values in the set
    // and the holes come once it is small, in both directions of the reification
    IntervalDomain set = new IntervalDomain(-1, -1);
    set.unionAdapt(2_000_000, 2_000_000);
    for (int positive = 0; positive < 2; positive++) {
      Store store = new Store();
      IntVar y = new IntVar(store, "y", -5, 2_000_000);
      IntVar b = new IntVar(store, "b", 0, 1);
      store.impose(
          new Reified(new In(y, positive == 1 ? set : new IntervalDomain(-4, 1_999_999)), b));
      assertThat(store.consistency()).isTrue();
      AtomicTrail trail = new AtomicTrail(store);
      store.setLevel(store.level + 1);
      b.domain.in(store.level, b, positive, positive);
      assertThat(store.consistency()).isTrue();
      assertThat(trail.size()).isLessThan(10);
      assertThat(y.min()).isEqualTo(positive == 1 ? -1 : -5);
      assertThat(y.max()).isEqualTo(2_000_000);
      store.setLevel(store.level + 1);
      y.domain.inComplement(store.level, y, y.min());
      assertThat(store.consistency()).isTrue();
      assertThat(y.singleton(2_000_000)).isTrue();
      trail.detach();
    }
  }

  @Test
  void conditionalSelectCopiesNoHolesIntoALargeValueUnderLcg() {
    // if_then_else_int([c, true], [x1, x2], y): once c = 1 selects x1 in {-1, 2000000}, y took its
    // domain and under lazy clause generation every value removed between the two was an atom;
    // with values near 2^29 the enumeration ran out of memory
    Store store = new Store();
    IntVar c = new IntVar(store, "c", 0, 1);
    IntVar x1 = new IntVar(store, "x1", -1, -1);
    x1.addDom(2_000_000, 2_000_000);
    IntVar x2 = new IntVar(store, "x2", -10, -5);
    IntVar y = new IntVar(store, "y", -10, 2_000_000);
    store.impose(
        new ConditionalSelect(new IntVar[] {c, new IntVar(store, 1, 1)}, new IntVar[] {x1, x2}, y));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    c.domain.in(store.level, c, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(y.min()).isEqualTo(-1);
    assertThat(y.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    y.domain.inComplement(store.level, y, -1);
    assertThat(store.consistency()).isTrue();
    assertThat(y.singleton(2_000_000)).isTrue();
    assertThat(x1.singleton(2_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void countVarCopiesNoHolesIntoALargeValueUnderLcg() {
    // count_var([x1], y, c): once c = 1, y took the domain of x1 in {-1, 2000000} and under lazy
    // clause generation every value removed between the two was an atom; with values near 2^29
    // the search ran out of memory
    Store store = new Store();
    IntVar c = new IntVar(store, "c", 0, 1);
    IntVar x1 = new IntVar(store, "x1", -1, -1);
    x1.addDom(2_000_000, 2_000_000);
    IntVar y = new IntVar(store, "y", -10, 2_000_000);
    store.impose(new CountVar(new IntVar[] {x1}, c, y));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    c.domain.in(store.level, c, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(y.min()).isEqualTo(-1);
    assertThat(y.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    y.domain.inComplement(store.level, y, -1);
    assertThat(store.consistency()).isTrue();
    assertThat(y.singleton(2_000_000)).isTrue();
    assertThat(x1.singleton(2_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void memberCopiesNoHolesIntoALargeValueUnderLcg() {
    // member([x1, x2], y): once x2 <= -5 leaves only x1 in {-1, 2000000} for y >= -4, y took the
    // domain of x1 and under lazy clause generation every value removed between the two was an
    // atom; with values near 2^29 the enumeration ran out of memory
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", -1, -1);
    x1.addDom(2_000_000, 2_000_000);
    IntVar x2 = new IntVar(store, "x2", -10, 1_999_999);
    IntVar y = new IntVar(store, "y", -4, 2_000_000);
    store.impose(new Member(new IntVar[] {x1, x2}, y));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x2.domain.in(store.level, x2, -10, -5);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(y.min()).isEqualTo(-1);
    assertThat(y.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    y.domain.inComplement(store.level, y, -1);
    assertThat(store.consistency()).isTrue();
    assertThat(y.singleton(2_000_000)).isTrue();
    assertThat(x1.singleton(2_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void maxCopiesNoHolesIntoALargeVariableUnderLcg() {
    // jacop_maximum(m, [x1, x2]): once x2 <= -5 leaves x1 alone, x1 took the domain of m in {-1,
    // 2_000_000}
    // and under lazy clause generation every value removed between the two was an atom; with
    // values near 2^29 the enumeration ran out of memory
    Store store = new Store();
    IntVar m = new IntVar(store, "m", -1, -1);
    m.addDom(2_000_000, 2_000_000);
    IntVar x1 = new IntVar(store, "x1", -10, 2_000_000);
    IntVar x2 = new IntVar(store, "x2", -10, 10);
    store.impose(new Max(new IntVar[] {x1, x2}, m));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x2.domain.in(store.level, x2, -10, -5);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x1.min()).isEqualTo(-1);
    assertThat(x1.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    x1.domain.inComplement(store.level, x1, -1);
    assertThat(store.consistency()).isTrue();
    assertThat(x1.singleton(2_000_000)).isTrue();
    assertThat(m.singleton(2_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void minCopiesNoHolesIntoALargeVariableUnderLcg() {
    // jacop_minimum(m, [x1, x2]): once x2 >= 5 leaves x1 alone, x1 took the domain of m in {1,
    // -2_000_000}
    // and under lazy clause generation every value removed between the two was an atom; with
    // values near 2^29 the enumeration ran out of memory
    Store store = new Store();
    IntVar m = new IntVar(store, "m", 1, 1);
    m.addDom(-2_000_000, -2_000_000);
    IntVar x1 = new IntVar(store, "x1", -2_000_000, 10);
    IntVar x2 = new IntVar(store, "x2", -10, 10);
    store.impose(new Min(new IntVar[] {x1, x2}, m));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x2.domain.in(store.level, x2, 5, 10);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x1.min()).isEqualTo(-2_000_000);
    assertThat(x1.max()).isEqualTo(1);
    store.setLevel(store.level + 1);
    x1.domain.inComplement(store.level, x1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(x1.singleton(-2_000_000)).isTrue();
    assertThat(m.singleton(-2_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void maxSimpleCopiesNoHolesIntoALargeVariableUnderLcg() {
    // int_max(x1, x2, m): once x2 <= -5 leaves x1 alone, x1 took the domain of m in {-1, 2_000_000}
    // and under lazy clause generation every value removed between the two was an atom; with
    // values near 2^29 the enumeration ran out of memory
    Store store = new Store();
    IntVar m = new IntVar(store, "m", -1, -1);
    m.addDom(2_000_000, 2_000_000);
    IntVar x1 = new IntVar(store, "x1", -10, 2_000_000);
    IntVar x2 = new IntVar(store, "x2", -10, 10);
    store.impose(new MaxSimple(x1, x2, m));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x2.domain.in(store.level, x2, -10, -5);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x1.min()).isEqualTo(-1);
    assertThat(x1.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    x1.domain.inComplement(store.level, x1, -1);
    assertThat(store.consistency()).isTrue();
    assertThat(x1.singleton(2_000_000)).isTrue();
    assertThat(m.singleton(2_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void minSimpleCopiesNoHolesIntoALargeVariableUnderLcg() {
    // int_min(x1, x2, m): once x2 >= 5 leaves x1 alone, x1 took the domain of m in {1, -2_000_000}
    // and under lazy clause generation every value removed between the two was an atom; with
    // values near 2^29 the enumeration ran out of memory
    Store store = new Store();
    IntVar m = new IntVar(store, "m", 1, 1);
    m.addDom(-2_000_000, -2_000_000);
    IntVar x1 = new IntVar(store, "x1", -2_000_000, 10);
    IntVar x2 = new IntVar(store, "x2", -10, 10);
    store.impose(new MinSimple(x1, x2, m));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x2.domain.in(store.level, x2, 5, 10);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x1.min()).isEqualTo(-2_000_000);
    assertThat(x1.max()).isEqualTo(1);
    store.setLevel(store.level + 1);
    x1.domain.inComplement(store.level, x1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(x1.singleton(-2_000_000)).isTrue();
    assertThat(m.singleton(-2_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void elementVariableCopiesNoHolesIntoALargeValueUnderLcg() {
    // array_var_int_element(k, [x1, x2], v) :: domain: once k = 1 selects x1 in {-1, 2000000}, v
    // took its domain and under lazy clause generation every value removed between the two was
    // an atom; with values near 2^29 the enumeration ran out of memory
    Store store = new Store();
    IntVar k = new IntVar(store, "k", 1, 2);
    IntVar x1 = new IntVar(store, "x1", -1, -1);
    x1.addDom(2_000_000, 2_000_000);
    IntVar x2 = new IntVar(store, "x2", -10, 1_999_990);
    IntVar v = new IntVar(store, "v", -10, 2_000_000);
    store.impose(new ElementVariable(k, new IntVar[] {x1, x2}, v));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    k.domain.in(store.level, k, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(v.min()).isEqualTo(-1);
    assertThat(v.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    v.domain.inComplement(store.level, v, -1);
    assertThat(store.consistency()).isTrue();
    assertThat(v.singleton(2_000_000)).isTrue();
    assertThat(x1.singleton(2_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void elementVariableMovesWideSupportsByIntervalsUnderLcg() {
    // array_var_int_element(k, [x1, x3, x2], v) :: domain: once x2 <= -5 and then k != 3, the
    // values x2 supported were checked one by one for another support and removed from v one by
    // one; under lazy clause generation each was an atom, and with x2 up to 2^29 the run ran out
    // of memory
    Store store = new Store();
    IntVar k = new IntVar(store, "k", 1, 3);
    IntVar x1 = new IntVar(store, "x1", -1, -1);
    x1.addDom(2_000_000, 2_000_000);
    IntVar x3 = new IntVar(store, "x3", -2, -2);
    x3.addDom(1_999_999, 1_999_999);
    IntVar x2 = new IntVar(store, "x2", -10, 1_999_990);
    IntVar v = new IntVar(store, "v", -10, 2_000_000);
    store.impose(new ElementVariable(k, new IntVar[] {x1, x3, x2}, v));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x2.domain.in(store.level, x2, -10, -5);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(v.min()).isEqualTo(-10);
    assertThat(v.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    k.domain.inComplement(store.level, k, 3);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    assertThat(v.min()).isEqualTo(-2);
    assertThat(v.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    v.domain.in(store.level, v, -1, 1_999_999);
    assertThat(store.consistency()).isTrue();
    store.setLevel(store.level + 1);
    v.domain.inComplement(store.level, v, 1_999_999);
    assertThat(store.consistency()).isTrue();
    assertThat(v.singleton(-1)).isTrue();
    assertThat(k.singleton(1)).isTrue();
    trail.detach();
  }

  @Test
  void lexChainRemovesNoWideGapValueByValueUnderLcg() {
    // jacop_lex_chain_lesseq_int: between (z, 1999990) and (w, -1999990), once w = 1 the middle
    // vector (y1, y2) has no y2 strictly between -1999990 and 1999990; under lazy clause
    // generation every value removed from that gap was an atom, and with values near 2^29 the run
    // ran out of memory
    Store store = new Store();
    IntVar z = new IntVar(store, "z", 0, 1);
    IntVar w = new IntVar(store, "w", 1, 2);
    IntVar y1 = new IntVar(store, "y1", 0, 1);
    IntVar y2 = new IntVar(store, "y2", -2_000_000, 2_000_000);
    IntVar c1 = new IntVar(store, "c1", 1_999_990, 1_999_990);
    IntVar c2 = new IntVar(store, "c2", -1_999_990, -1_999_990);
    store.impose(new LexChain(new IntVar[][] {{z, c1}, {y1, y2}, {w, c2}}, false));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    w.domain.in(store.level, w, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    store.setLevel(store.level + 1);
    y1.domain.in(store.level, y1, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(y2.min()).isEqualTo(-2_000_000);
    assertThat(y2.max()).isEqualTo(-1_999_990);
    trail.detach();
  }

  @Test
  void countValuesRestrictsALargeVariableToTheBoundsOfTheValuesUnderLcg() {
    // global_cardinality_low_up([x0, x1, x2], [5, 1999990], [1, 1], [3, 3]): once x0 <= 51216
    // takes neither value, x1 and x2 must take them, and under lazy clause generation every value
    // removed between 5 and 1999990 was an atom; with values near 2^29 the run ran out of memory
    for (boolean bounds : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar[] x = new IntVar[3];
      for (int i = 0; i < 3; i++) {
        x[i] = new IntVar(store, "x" + i, -2_000_000, 2_000_000);
      }
      x[0].domain.inComplement(0, x[0], 5);
      int[] values = {5, 1_999_990};
      IntVar[] counters = {new IntVar(store, "c1", 1, 3), new IntVar(store, "c2", 1, 3)};
      store.impose(
          bounds
              ? new CountValuesBounds(x, new int[] {1, 1}, new int[] {3, 3}, values)
              : new CountValues(x, counters, values));
      assertThat(store.consistency()).isTrue();
      AtomicTrail trail = new AtomicTrail(store);
      store.setLevel(store.level + 1);
      x[0].domain.in(store.level, x[0], -2_000_000, 51_216);
      assertThat(store.consistency()).isTrue();
      assertThat(trail.size()).isLessThan(20);
      assertThat(x[1].min()).isEqualTo(5);
      assertThat(x[1].max()).isEqualTo(1_999_990);
      store.setLevel(store.level + 1);
      x[1].domain.in(store.level, x[1], 6, 1_999_989);
      assertThat(store.consistency()).isFalse();
      trail.detach();
    }
  }

  @Test
  void globalCardinalityRestrictsALargeVariableToTheBoundsOfTheValuesUnderLcg() {
    // global_cardinality([x0, x1, x2], [5, 1999990], [c1, c2]) :: domain: once x0 <= 51216 takes
    // neither value, x1 and x2 must take them, and under lazy clause generation every value
    // removed between 5 and 1999990 was an atom; with values near 2^29 the run ran out of memory
    Store store = new Store();
    IntVar[] x = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      x[i] = new IntVar(store, "x" + i, -2_000_000, 2_000_000);
    }
    x[0].domain.inComplement(0, x[0], 5);
    IntVar[] counters = {new IntVar(store, "c1", 1, 3), new IntVar(store, "c2", 1, 3)};
    store.impose(new GlobalCardinality(x, new int[] {5, 1_999_990}, counters));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x[0].domain.in(store.level, x[0], -2_000_000, 51_216);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    assertThat(x[1].min()).isEqualTo(5);
    assertThat(x[1].max()).isEqualTo(1_999_990);
    store.setLevel(store.level + 1);
    x[1].domain.in(store.level, x[1], 6, 1_999_989);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void interDistanceRemovesNoWideRegionValueByValueUnderLcg() {
    // inter_distance([x0, x1], 1000000): once x0 is in 0..10, x1 has no value within 10 - p + 1..p
    // -
    // 1, and under lazy clause generation every value removed from that region was an atom; with
    // values near 2^29 the run ran out of memory
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -2_000_000, 2_000_000);
    IntVar x1 = new IntVar(store, "x1", -2_000_000, 2_000_000);
    store.impose(new InterDistance(new IntVar[] {x0, x1}, 1_000_000));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x0.domain.in(store.level, x0, 0, 10);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    store.setLevel(store.level + 1);
    x1.domain.in(store.level, x1, -999_989, 999_999);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void amongPrunesALargeVariableByItsBoundsOnlyUnderLcg() {
    // among(n, [x0, x1], s): once n = 2 both variables took s, and once n = 0 both lost s; under
    // lazy clause generation every value removed between the values of s, or inside an interval of
    // s, was an atom, and with values near 2^29 the run ran out of memory
    for (int count : new int[] {2, 0}) {
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", -2_000_000, 2_000_000);
      IntVar x1 = new IntVar(store, "x1", -2_000_000, 2_000_000);
      IntVar n = new IntVar(store, "n", 0, 2);
      IntervalDomain s = new IntervalDomain();
      if (count == 2) {
        s.unionAdapt(-1_999_990, -1_999_990);
        s.unionAdapt(-2, -2);
        s.unionAdapt(1_999_990, 1_999_990);
      } else {
        s.unionAdapt(-1_999_990, 1_999_990);
      }
      store.impose(new Among(new IntVar[] {x0, x1}, s, n));
      assertThat(store.consistency()).isTrue();
      AtomicTrail trail = new AtomicTrail(store);
      store.setLevel(store.level + 1);
      n.domain.in(store.level, n, count, count);
      assertThat(store.consistency()).isTrue();
      assertThat(trail.size()).isLessThan(10);
      store.setLevel(store.level + 1);
      x0.domain.in(store.level, x0, -1, 5);
      assertThat(store.consistency()).isEqualTo(false);
      store.removeLevel(store.level);
      store.setLevel(store.level - 1);
      x1.domain.in(store.level, x1, -2, 5);
      assertThat(store.consistency()).isEqualTo(count == 2);
      trail.detach();
    }
  }

  @Test
  void amongVarPrunesALargeVariableByItsBoundsOnlyUnderLcg() {
    // among_var(n, [x0], [y0, y1]): once n = 1, x0 took the values of y0 in {-1999990, 1999990}
    // and y1 in {-2, 5}; under lazy clause generation every value removed between them was an
    // atom, and with values near 2^29 the run ran out of memory
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -2_000_000, 2_000_000);
    IntVar y0 = new IntVar(store, "y0", -1_999_990, -1_999_990);
    y0.addDom(1_999_990, 1_999_990);
    IntVar y1 = new IntVar(store, "y1", -2, -2);
    y1.addDom(5, 5);
    IntVar n = new IntVar(store, "n", 0, 2);
    store.impose(new AmongVar(new IntVar[] {x0}, new IntVar[] {y0, y1}, n));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    n.domain.in(store.level, n, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x0.min()).isEqualTo(-1_999_990);
    assertThat(x0.max()).isEqualTo(1_999_990);
    store.setLevel(store.level + 1);
    x0.domain.in(store.level, x0, -1, 4);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void countVarKeepsTheBoundsOfTheSupportedValuesOfALargeVariableUnderLcg() {
    // count_eq([x0, x1], y, c): once c = 1 and x1 can equal no value of y, x0 took the values of
    // y in {-1999997, 1..3}; under lazy clause generation every value removed between them was an
    // atom, and with values near 2^29 the run ran out of memory
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -2_000_000, 6);
    IntVar x1 = new IntVar(store, "x1", -1_999_996, -1_999_994);
    x1.addDom(1_999_982, 1_999_982);
    IntVar c = new IntVar(store, "c", 0, 1);
    IntVar y = new IntVar(store, "y", -1_999_997, -1_999_997);
    y.addDom(1, 3);
    store.impose(new CountVar(new IntVar[] {x0, x1}, c, y));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    c.domain.in(store.level, c, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x0.min()).isEqualTo(-1_999_997);
    assertThat(x0.max()).isEqualTo(3);
    store.setLevel(store.level + 1);
    x0.domain.in(store.level, x0, -5, 0);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void valuesKeepsTheBoundsOfTheSingletonValuesOfALargeVariableUnderLcg() {
    // nvalue(n, [x0, x1, x2]): once x1 = 2, x2 = -1999990 and n = 2, x0 took the values of the
    // singletons; under lazy clause generation every value removed between them was an atom, and
    // with values near 2^29 the run ran out of memory
    Store store = new Store();
    IntVar x0 = new IntVar(store, "x0", -2_000_000, 2_000_000);
    IntVar x1 = new IntVar(store, "x1", 2, 3);
    IntVar x2 = new IntVar(store, "x2", -1_999_991, -1_999_990);
    IntVar n = new IntVar(store, "n", 1, 4);
    store.impose(new Values(new IntVar[] {x0, x1, x2}, n));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x1.domain.in(store.level, x1, 2, 2);
    x2.domain.in(store.level, x2, -1_999_990, -1_999_990);
    n.domain.in(store.level, n, 2, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x0.min()).isEqualTo(-1_999_990);
    assertThat(x0.max()).isEqualTo(2);
    store.setLevel(store.level + 1);
    x0.domain.in(store.level, x0, -5, 1);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void powerKeepsTheBoundsOfTheSupportedValuesOfALargeBaseUnderLcg() {
    // int_pow(x, y, z): once y = 1, x took the values of z in {-3..-1, 5, 1999990}; under lazy
    // clause generation every value removed between them was an atom, and with values near 2^29
    // the run ran out of memory
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -2_000_000, 2_000_000);
    IntVar y = new IntVar(store, "y", 0, 3);
    IntVar z = new IntVar(store, "z", -3, -1);
    z.addDom(5, 5);
    z.addDom(1_999_990, 1_999_990);
    store.impose(new XexpYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    y.domain.in(store.level, y, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(x.min()).isEqualTo(-3);
    assertThat(x.max()).isEqualTo(1_999_990);
    store.setLevel(store.level + 1);
    x.domain.in(store.level, x, 6, 1_999_989);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void divisionAndRemainderMoveTheBoundsOfALargeDivisorOnceUnderLcg() {
    // int_mod(2000000, y, z): once z = 7, the only divisor is 1999993 (prime); the bounds of y were
    // searched 128 divisors per propagation, and under lazy clause generation every step was an
    // atom, so with values near 2^29 the run ran out of memory
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 2_000_000, 2_000_000);
    IntVar y = new IntVar(store, "y", 1, 2_100_000);
    IntVar z = new IntVar(store, "z", 7, 8);
    store.impose(new XmodYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    z.domain.in(store.level, z, 7, 7);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(y.singleton(1_999_993)).isTrue();
    trail.detach();

    // int_div(-1999992, y, z): once z = 0, y > 1999992 (the searches from both ends stop 128
    // divisors before it)
    store = new Store();
    x = new IntVar(store, "x", -1_999_992, -1_999_992);
    y = new IntVar(store, "y", 1, 2_100_000);
    z = new IntVar(store, "z", -1, 0);
    store.impose(new XdivYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    z.domain.in(store.level, z, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(y.min()).isBetween(1_999_864, 1_999_993);
    trail.detach();
  }

  @Test
  void xplusCeqZCopiesNoShiftedHolesIntoALargeVariableUnderLcg() {
    // int_lin_eq_reif([1, -1], [x, z], -7, b): once b = 1 in search z took x + 7 with x in {0,
    // 1e6, 2e6}, and under lazy clause generation every value removed between them was an atom
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 0);
    x.addDom(1_000_000, 1_000_000);
    x.addDom(2_000_000, 2_000_000);
    IntVar z = new IntVar(store, "z", 0, 2_000_007);
    BooleanVar b = new BooleanVar(store, "b");
    store.impose(new Reified(new XplusCeqZ(x, 7, z), b));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(z.min()).isEqualTo(7);
    assertThat(z.max()).isEqualTo(2_000_007);
    store.setLevel(store.level + 1);
    z.domain.in(store.level, z, 8, 2_000_006);
    assertThat(store.consistency()).isTrue();
    assertThat(x.singleton(1_000_000)).isTrue();
    assertThat(z.singleton(1_000_007)).isTrue();
    trail.detach();
  }

  @Test
  void xplusCneqZNegationCopiesNoShiftedHolesIntoALargeVariableUnderLcg() {
    // int_lin_ne_reif([1, -1], [x, z], -7, b): once b = 0 in search the negation made z = x + 7
    // with x in {0, 1e6, 2e6}, and under lazy clause generation every value removed between them
    // was an atom
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 0);
    x.addDom(1_000_000, 1_000_000);
    x.addDom(2_000_000, 2_000_000);
    IntVar z = new IntVar(store, "z", 0, 2_000_007);
    BooleanVar b = new BooleanVar(store, "b");
    store.impose(new Reified(new XplusCneqZ(x, 7, z), b));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(z.min()).isEqualTo(7);
    assertThat(z.max()).isEqualTo(2_000_007);
    store.setLevel(store.level + 1);
    z.domain.in(store.level, z, 8, 2_000_006);
    assertThat(store.consistency()).isTrue();
    assertThat(x.singleton(1_000_000)).isTrue();
    assertThat(z.singleton(1_000_007)).isTrue();
    trail.detach();
  }

  @Test
  void reifiedAllEqualCopiesNoHolesIntoALargeVariableUnderLcg() {
    // jacop_all_equal_int_reif([a, c, d], b): once b = 1 in search a and d took the domain of c in
    // {0, 1e6, 2e6}, and under lazy clause generation every value removed between them was an atom
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 2_000_000);
    IntVar c = new IntVar(store, "c", 0, 0);
    c.addDom(1_000_000, 1_000_000);
    c.addDom(2_000_000, 2_000_000);
    IntVar d = new IntVar(store, "d", 0, 2_000_000);
    BooleanVar b = new BooleanVar(store, "b");
    store.impose(new Reified(new AllEqual(new IntVar[] {a, c, d}), b));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    store.setLevel(store.level + 1);
    d.domain.in(store.level, d, 1, 1_999_999);
    assertThat(store.consistency()).isTrue();
    assertThat(a.singleton(1_000_000)).isTrue();
    assertThat(c.singleton(1_000_000)).isTrue();
    assertThat(d.singleton(1_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void alternativeUnifiesNoHolesIntoALargeMasterUnderLcg() {
    // jacop_alternative(true, s0, 1, [p1, p2], [s1, s2], [1, 1]): once p1 = 1 in search the master
    // start s0 in 0..2e6 took the domain of s1 in {0, 1e6, 2e6}, and under lazy clause generation
    // every value removed between them was an atom
    Store store = new Store();
    IntVar p0 = new IntVar(store, "p0", 1, 1);
    IntVar s0 = new IntVar(store, "s0", 0, 2_000_000);
    IntVar d0 = new IntVar(store, "d0", 1, 1);
    IntVar p1 = new IntVar(store, "p1", 0, 1);
    IntVar p2 = new IntVar(store, "p2", 0, 1);
    IntVar s1 = new IntVar(store, "s1", 0, 0);
    s1.addDom(1_000_000, 1_000_000);
    s1.addDom(2_000_000, 2_000_000);
    IntVar s2 = new IntVar(store, "s2", 3, 3);
    s2.addDom(1_999_997, 1_999_997);
    IntVar one = new IntVar(store, "one", 1, 1);
    store.impose(
        new Alternative(
            p0, s0, d0, new IntVar[] {p1, p2}, new IntVar[] {s1, s2}, new IntVar[] {one, one}));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    p1.domain.in(store.level, p1, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    assertThat(s0.min()).isEqualTo(0);
    assertThat(s0.max()).isEqualTo(2_000_000);
    store.setLevel(store.level + 1);
    s0.domain.in(store.level, s0, 1, 1_999_999);
    assertThat(store.consistency()).isTrue();
    assertThat(s0.singleton(1_000_000)).isTrue();
    assertThat(s1.singleton(1_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void sameKeepsOnlyTheBoundsOfMatchedValuesInALargeVariableUnderLcg() {
    // jacop_same([x1, x2], [y1, y2]) with y1 in {0, 2e6}: once y2 is cut to 0..1000 in search the
    // network fits and x1, x2 kept only the values y can match, and under lazy clause generation
    // every value removed between 1000 and 2e6 was an atom
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", 0, 2_000_000);
    IntVar x2 = new IntVar(store, "x2", 0, 2_000_000);
    IntVar y1 = new IntVar(store, "y1", 0, 0);
    y1.addDom(2_000_000, 2_000_000);
    IntVar y2 = new IntVar(store, "y2", 0, 2_000_000);
    store.impose(new Same(new IntVar[] {x1, x2}, new IntVar[] {y1, y2}));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    y2.domain.in(store.level, y2, 0, 1000);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    store.setLevel(store.level + 1);
    x1.domain.in(store.level, x1, 1001, 2_000_000);
    assertThat(store.consistency()).isTrue();
    assertThat(x1.singleton(2_000_000)).isTrue();
    assertThat(y1.singleton(2_000_000)).isTrue();
    assertThat(x2.max()).isLessThanOrEqualTo(1000);
    trail.detach();
  }

  @Test
  void sameRestrictsALargeVariableToTheBoundsOfAWideUnionUnderLcg() {
    // jacop_same([x1, x2, x3], [y1, y2, y3]) over too many values for the network: once x3 = 5 in
    // search each y took the union {0, 1, 5, 1999999, 2e6} of x, and under lazy clause generation
    // every value removed between them was an atom
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", 0, 0);
    x1.addDom(2_000_000, 2_000_000);
    IntVar x2 = new IntVar(store, "x2", 1, 1);
    x2.addDom(1_999_999, 1_999_999);
    IntVar x3 = new IntVar(store, "x3", 0, 2_000_000);
    IntVar[] y = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      y[i] = new IntVar(store, "y" + i, 0, 2_000_000);
    }
    store.impose(new Same(new IntVar[] {x1, x2, x3}, y));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x3.domain.in(store.level, x3, 5, 5);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    store.setLevel(store.level + 1);
    for (IntVar v : y) {
      v.domain.in(store.level, v, 2, 1_999_998);
    }
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void networkFlowCopiesNoShiftedHolesThroughANodeOfDegreeTwoUnderLcg() {
    // node b has arcs a->b (f1 in {0, 1e6, 2e6}), b->c (f2) and b->c (f3); once f3 = 0 in search
    // b has degree two and f2 took the domain of f1, and under lazy clause generation every value
    // removed between them was an atom
    Store store = new Store();
    IntVar f1 = new IntVar(store, "f1", 0, 0);
    f1.addDom(1_000_000, 1_000_000);
    f1.addDom(2_000_000, 2_000_000);
    IntVar f2 = new IntVar(store, "f2", 0, 2_000_000);
    IntVar f3 = new IntVar(store, "f3", 0, 2_000_000);
    IntVar f4 = new IntVar(store, "f4", 0, 2_000_000);
    NetworkBuilder net = new NetworkBuilder();
    Node a = net.addNode("a", 2_000_000);
    Node b = net.addNode("b", 0);
    Node c = net.addNode("c", -2_000_000);
    net.addArc(a, b, 1, f1);
    net.addArc(b, c, 1, f2);
    net.addArc(b, c, 1, f3);
    net.addArc(a, c, 1, f4);
    net.setCostVariable(new IntVar(store, "cost", 0, 100_000_000));
    store.impose(new NetworkFlow(net));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    f3.domain.in(store.level, f3, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(10);
    store.setLevel(store.level + 1);
    f2.domain.in(store.level, f2, 1, 1_999_999);
    assertThat(store.consistency()).isTrue();
    assertThat(f1.singleton(1_000_000)).isTrue();
    assertThat(f2.singleton(1_000_000)).isTrue();
    assertThat(f4.singleton(1_000_000)).isTrue();
    trail.detach();
  }

  @Test
  void usedByWithAVariableInBothListsRechecksItsOwnPruningUnderLcg() {
    // x2 is in both lists. As an element of y it loses 1 and 1000..30000, which under LCG moves
    // only its bounds (AtomicTrail) and keeps 1; as an element of x it keeps only 1, which x3
    // needs. UsedBy fixed x2 = 1 and x3 = 1 and was not run again on its own changes, so y used
    // two 1s of x, which has one. Without a trail the two prunings leave x2 empty.
    for (boolean lcg : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x4 = new IntVar(store, "x4", 0, 0);
      IntVar x1 = new IntVar(store, "x1", 3, 3);
      IntVar x2 = new IntVar(store, "x2", 0, 1);
      x2.addDom(3, 3);
      x2.addDom(1000, 30_000);
      IntVar x3 = new IntVar(store, "x3", 1, 2);
      AtomicTrail trail = lcg ? new AtomicTrail(store) : null;
      store.impose(new UsedBy(new IntVar[] {x4, x2, x1}, new IntVar[] {x2, x3}));
      assertThat(store.consistency()).as("lcg " + lcg).isFalse();
      if (trail != null) {
        trail.detach();
      }
    }
  }

  @Test
  void softGccKeepsOnlyTheBoundsOfTheCountedValuesInALargeVariableUnderLcg() {
    // once both hard counters are 1 in search the arcs of the values that are not counted are
    // closed and x1, x2 were restricted to {0, 500000}; under lazy clause generation every value
    // removed between them was an atom
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", -1_000_000, 1_000_000);
    IntVar x2 = new IntVar(store, "x2", -1_000_000, 1_000_000);
    IntVar h1 = new IntVar(store, "h1", 0, 1);
    IntVar h2 = new IntVar(store, "h2", 0, 1);
    IntVar s1 = new IntVar(store, "s1", 0, 2);
    IntVar s2 = new IntVar(store, "s2", 0, 2);
    IntVar cost = new IntVar(store, "cost", 0, 10);
    store.imposeDecomposition(
        new SoftGCC(
            new IntVar[] {x1, x2},
            new IntVar[] {h1, h2},
            new int[] {0, 500_000},
            new IntVar[] {s1, s2},
            cost,
            ViolationMeasure.VALUE_BASED));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    h1.domain.in(store.level, h1, 1, 1);
    h2.domain.in(store.level, h2, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    assertThat(x1.min()).isZero();
    assertThat(x1.max()).isEqualTo(500_000);
    int level = store.level;
    store.setLevel(level + 1);
    x1.domain.in(store.level, x1, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(x2.singleton(500_000)).isTrue();
    store.removeLevel(store.level);
    store.setLevel(level + 1);
    // a value that is not counted, left between the bounds, has no flow
    x1.domain.in(store.level, x1, 1, 499_999);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void reifiedXneqYCopiesOnlyTheBoundsOfASparseVariableIntoALargeOneUnderLcg() {
    // int_ne_reif(x, y, b) with b = 0 in search made x equal to y {-700000, 3, 7, 300000} by
    // intersecting the domains; under lazy clause generation every value removed between them was
    // an atom (a model of one int_ne_reif ran out of memory at -Xmx1g under free search)
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1_000_000, 1_000_000);
    IntVar y = new IntVar(store, "y", -700_000, -700_000);
    y.addDom(3, 3);
    y.addDom(7, 7);
    y.addDom(300_000, 300_000);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new XneqY(x, y), b));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    assertThat(x.min()).isEqualTo(-700_000);
    assertThat(x.max()).isEqualTo(300_000);
    store.setLevel(store.level + 1);
    x.domain.in(store.level, x, 8, 299_999);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void tableReifiedKeepsOnlyTheBoundsOfAColumnInALargeVariableUnderLcg() {
    // jacop_table_int_reif with b = 1 in search restricted each variable to the values of its
    // column; under lazy clause generation every value removed between them was an atom
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", -1_000_000, 1_000_000);
    IntVar x2 = new IntVar(store, "x2", -1_000_000, 1_000_000);
    IntVar b = new IntVar(store, "b", 0, 1);
    int[][] tuples = {{0, 500_000}, {500_000, 0}, {1_000_000, 1_000_000}};
    store.impose(new TableReified(new IntVar[] {x1, x2}, tuples, b));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    assertThat(x1.min()).isZero();
    assertThat(x1.max()).isEqualTo(1_000_000);
    store.setLevel(store.level + 1);
    x1.domain.in(store.level, x1, 0, 0);
    assertThat(store.consistency()).isTrue();
    // x2 may keep values of no tuple between its bounds, so the constraint stays and rejects them
    int level = store.level;
    store.setLevel(level + 1);
    x2.domain.in(store.level, x2, 7, 7);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(level + 1);
    store.setLevel(level + 1);
    x2.domain.in(store.level, x2, 500_000, 500_000);
    assertThat(store.consistency()).isTrue();
    trail.detach();
  }

  @Test
  void diffnRemovesAWideForbiddenRegionFromALargeOriginByItsBoundsOnlyUnderLcg() {
    // once the wide rectangle r1 is placed in search, the sweep removed the origins of r2 that
    // overlap it, 100000 values from the middle of a large domain: under lazy clause generation
    // every one was an atom
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", 0, 1_000_000);
    IntVar x2 = new IntVar(store, "x2", 0, 1_000_000);
    IntVar y1 = new IntVar(store, "y1", 0, 0);
    IntVar y2 = new IntVar(store, "y2", 0, 0);
    IntVar lx1 = new IntVar(store, "lx1", 100_000, 100_000);
    IntVar lx2 = new IntVar(store, "lx2", 10, 10);
    IntVar ly = new IntVar(store, "ly", 10, 10);
    store.impose(
        new Diffn(
            new IntVar[] {x1, x2},
            new IntVar[] {y1, y2},
            new IntVar[] {lx1, lx2},
            new IntVar[] {ly, ly}));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x1.domain.in(store.level, x1, 500_000, 500_000);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(1000);
    store.setLevel(store.level + 1);
    x2.domain.in(store.level, x2, 550_000, 550_000);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void diffnKRemovesAWideOverlapFromALargeOriginByItsBoundsOnlyUnderLcg() {
    // as for Diffn: once box a is placed in search, the origins of b that overlap its compulsory
    // part were removed from the middle of a large domain, one atom each under lazy clause
    // generation
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", 0, 1_000_000);
    IntVar x2 = new IntVar(store, "x2", 0, 1_000_000);
    IntVar y = new IntVar(store, "y", 0, 0);
    IntVar lx1 = new IntVar(store, "lx1", 100_000, 100_000);
    IntVar lx2 = new IntVar(store, "lx2", 10, 10);
    IntVar ly = new IntVar(store, "ly", 10, 10);
    store.impose(
        new DiffnK(new IntVar[][] {{x1, y}, {x2, y}}, new IntVar[][] {{lx1, ly}, {lx2, ly}}));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    x1.domain.in(store.level, x1, 500_000, 500_000);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(1000);
    store.setLevel(store.level + 1);
    x2.domain.in(store.level, x2, 550_000, 550_000);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void argExtremumNeverIndexesARepeatedVariable() {
    // arg_max([x, x]): the second x is never the first maximum. Left to the bounds, the index fixed
    // to it lowered x one value per pass, 24 s to fail over 10^9 values and one atom per value
    // under lazy clause generation (out of memory in a FlatZinc arg_max with -f)
    for (int kind = 0; kind < 3; kind++) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", -500_000_000, 500_000_000);
      IntVar y = new IntVar(store, "y", 0, 10);
      IntVar index = new IntVar(store, "index", 1, 3);
      IntVar[] list = {x, y, x};
      store.impose(
          switch (kind) {
            case 0 -> new ArgMax(list, index, 0);
            case 1 -> new ArgMin(list, index, 0);
            default -> new ArgMaxMonotone(list, new int[3][], new int[3], index, 0);
          });
      assertThat(store.consistency()).isTrue();
      assertThat(index.dom().toString()).isEqualTo("{1..2}");
      AtomicTrail trail = new AtomicTrail(store);
      store.setLevel(store.level + 1);
      index.domain.in(store.level, index, 1, 1);
      assertThat(store.consistency()).isTrue();
      assertThat(trail.size()).isLessThan(1000);
      trail.detach();
    }
  }

  /**
   * A cost network bound of a maximised objective whose upper bound is above the int range: the
   * bound was cast to int and wrapped to a negative one, which emptied the objective's domain, so a
   * model with solutions was reported unsatisfiable (-Dorg.jacop.cfn.gate=false on a weighted sum
   * with weights of 10^8).
   */
  @Test
  void costNetworkBoundAboveTheIntRangeDoesNotPruneAMaximisedObjective() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 1);
    IntVar z = new IntVar(store, "z", -10, 10);
    CostNetwork network = new CostNetwork(new int[][] {{0, 1}});
    // minus the objective costs at least -3 * 10^9, so z <= 3 * 10^9: no pruning
    network.addUnary(0, 0, -3_000_000_000L);
    network.addUnary(0, 1, -2_900_000_000L);
    store.impose(new CostNetworkBound(z, true, new IntVar[] {x}, network));
    assertThat(store.consistency()).isTrue();
    assertThat(z.max()).isEqualTo(10);
    assertThat(z.min()).isEqualTo(-10);
    assertThat(x.getSize()).isEqualTo(2);
  }

  /**
   * int_mod with a wide divisor: the bounds of y were searched 128 divisors per narrowing and the
   * narrowing repeated to its fixpoint, so a propagation took time in proportion to the width of y
   * (about 3 s for x = 536870909, a prime, with remainder 0). The search now jumps to the next
   * divisor that leaves a remainder in z.
   */
  @Test
  void remainderFindsTheBoundsOfAWideDivisorWithoutTryingEachDivisor() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(3),
        () -> {
          for (int prime : new int[] {536_870_909, 536_870_879, 536_870_869, 536_870_849}) {
            Store store = new Store();
            IntVar x = new IntVar(store, "x", prime, prime);
            IntVar y = new IntVar(store, "y", 2, prime - 1);
            IntVar z = new IntVar(store, "z", 0, 0);
            store.impose(new XmodYeqZ(x, y, z));
            assertThat(store.consistency()).isFalse();
          }
        });
    // 96402060 mod y >= 84009327 needs y > 96402060 (then the remainder is x): from y >= -4 the
    // search stopped 128 divisors short of it
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 96_402_060, 96_402_060);
    IntVar y = new IntVar(store, "y", -4, 536_870_000);
    IntVar z = new IntVar(store, "z", 84_009_327, 536_870_000);
    store.impose(new XmodYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isEqualTo(96_402_061);
    assertThat(z.singleton(96_402_060)).isTrue();
    // 536870000 = 2^4 5^4 53687 mod y = 0 with |y| in 2..536869999: the largest divisor below it is
    // 268435000 and the smallest is 2
    store = new Store();
    x = new IntVar(store, "x", 536_870_000, 536_870_000);
    y = new IntVar(store, "y", -536_869_999, 536_869_999);
    z = new IntVar(store, "z", 0, 0);
    store.impose(new XmodYeqZ(x, y, z));
    assertThat(store.consistency()).isTrue();
    assertThat(y.min()).isEqualTo(-268_435_000);
    assertThat(y.max()).isEqualTo(268_435_000);
  }

  /**
   * A strictly increasing list with a variable at two positions has no solution: the bound passes
   * found that out by moving the bounds of the variable one value per pass, so
   * strictly_increasing([a, a]) over a wide a took 16 s to fail.
   */
  @Test
  void strictlyIncreasingWithARepeatedVariableFailsAtOnce() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", -536_870_000, 536_870_000);
    IntVar b = new IntVar(store, "b", -536_870_000, 536_870_000);
    store.impose(new Increasing(new IntVar[] {a, b, a}, true));
    long changes = store.domainChanges();
    assertThat(store.consistency()).isFalse();
    assertThat(store.domainChanges() - changes).isLessThan(100);

    // non-strict: every variable between the two positions equals the repeated one
    store = new Store();
    a = new IntVar(store, "a", -536_870_000, 536_870_000);
    b = new IntVar(store, "b", 3, 10);
    store.impose(new Increasing(new IntVar[] {a, b, a}, false));
    assertThat(store.consistency()).isTrue();
    assertThat(a.min()).isEqualTo(3);
    assertThat(a.max()).isEqualTo(10);
  }

  /**
   * x ^ 1 = z: the propagation for a fixed exponent kept the values of x whose power is in z by a
   * pass over every value of x, so with a wide x one propagation took seconds (3 s for x and z in
   * -536870000..536870000 once y = 1). The values in common are now taken by intersection.
   */
  @Test
  void powerWithExponentOneIntersectsTheDomainsWithoutAPassOverEachValue() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(3),
        () -> {
          for (int k = 0; k < 4; k++) {
            Store store = new Store();
            IntVar x = new IntVar(store, "x", -536_870_000, 536_870_000 - k);
            IntVar y = new IntVar(store, "y", 1, 1);
            IntVar z = new IntVar(store, "z", -536_870_000 + k, 536_870_000);
            z.domain.inComplement(store.level, z, 7);
            store.impose(new XexpYeqZ(x, y, z));
            assertThat(store.consistency()).isTrue();
            assertThat(x.min()).isEqualTo(-536_870_000 + k);
            assertThat(z.max()).isEqualTo(536_870_000 - k);
            assertThat(x.domain.contains(7)).isFalse();
            assertThat(x.getSize()).isEqualTo(z.getSize());
          }
        });
  }

  @Test
  void depthFirstSearchExploresALongChainOfRightBranchesWithoutOverflowingTheStack()
      throws InterruptedException {
    // every right branch (x != v) was a recursive call of label, so trying the values of one
    // variable one after the other took a few frames per value: minimizing x in 1..100000 with the
    // largest value first, or all solutions of x, threw StackOverflowError after a few thousand
    // values (about 300,000 with the -Xss100M of fzn-jacop). Run on a thread with a 512 KB stack.
    int n = 100_000;
    long[] result = new long[3];
    Throwable[] error = new Throwable[1];
    Thread thread =
        new Thread(
            null,
            () -> {
              try {
                Store store = new Store();
                IntVar x = new IntVar(store, "x", 1, n);
                DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
                search.setPrintInfo(false);
                boolean found =
                    search.labeling(
                        store,
                        new InputOrderSelect<>(store, new IntVar[] {x}, new IndomainMax<>()),
                        x);
                result[0] = found ? search.getCostValue() : -1;

                store = new Store();
                x = new IntVar(store, "x", 1, n);
                search = new DepthFirstSearch<>();
                search.setPrintInfo(false);
                search.getSolutionListener().searchAll(true);
                search.getSolutionListener().recordSolutions(false);
                found =
                    search.labeling(
                        store,
                        new InputOrderSelect<>(store, new IntVar[] {x}, new IndomainMin<>()));
                result[1] = found ? 1 : 0;
                result[2] = search.getSolutionListener().solutionsNo();
              } catch (Throwable t) {
                error[0] = t;
              }
            },
            "small-stack",
            512 * 1024);
    thread.start();
    thread.join();
    assertThat(error[0]).isNull();
    assertThat(result[0]).isEqualTo(1);
    assertThat(result[1]).isEqualTo(1);
    assertThat(result[2]).isEqualTo(n);
  }

  /**
   * Tasks with the same start variable and positive durations overlap at that start, so their
   * resource uses together must fit under the limit. The time table sees no compulsory part while
   * the start is wide, so cumulative([s, t, s], [5, 3, 5], [1, 1, 1], 1) was not found infeasible
   * and the search walked the width of s (FlatZinc: UNKNOWN after 30 s). Each cumulative now fails
   * at once, bounds the limit and the resource uses by the load of the tasks sharing a start, and
   * leaves a task that may have no duration free.
   */
  @Test
  void cumulativeTasksSharingAStartFitUnderTheLimitTogether() {
    for (int kind = 0; kind < 5; kind++) {
      Store store = new Store();
      IntVar s = new IntVar(store, "s", 0, 100_000_005);
      IntVar t = new IntVar(store, "t", 0, 536_870_000);
      IntVar[] starts = {s, t, s};
      IntVar[] durations = {
        new IntVar(store, 5, 5), new IntVar(store, 3, 3), new IntVar(store, 5, 5)
      };
      IntVar[] uses = {new IntVar(store, 1, 1), new IntVar(store, 1, 1), new IntVar(store, 1, 1)};
      IntVar one = new IntVar(store, 1, 1);
      IntVar[] present = {one, one, one};
      IntVar limit = new IntVar(store, "limit", 0, 1);
      store.impose(cumulativeOfKind(kind, starts, durations, uses, limit, present));
      assertThat(store.consistency()).as("kind %d", kind).isFalse();
    }

    // limit 2: two tasks on s fit, three do not (not unary)
    for (int kind : new int[] {0, 1, 3}) {
      for (int n = 2; n <= 3; n++) {
        Store store = new Store();
        IntVar s = new IntVar(store, "s", 0, 100_000_005);
        IntVar t = new IntVar(store, "t", 0, 536_870_000);
        IntVar[] starts = n == 2 ? new IntVar[] {s, t, s} : new IntVar[] {s, t, s, s};
        IntVar[] durations = new IntVar[starts.length];
        IntVar[] uses = new IntVar[starts.length];
        IntVar[] present = new IntVar[starts.length];
        for (int i = 0; i < starts.length; i++) {
          durations[i] = new IntVar(store, 4, 4);
          uses[i] = new IntVar(store, 1, 1);
          present[i] = new IntVar(store, 1, 1);
        }
        durations[1] = new IntVar(store, 3, 3);
        IntVar limit = new IntVar(store, "limit", 0, 2);
        store.impose(cumulativeOfKind(kind, starts, durations, uses, limit, present));
        assertThat(store.consistency()).as("kind %d, %d tasks on s", kind, n).isEqualTo(n == 2);
        if (n == 2) {
          assertThat(limit.min()).isEqualTo(2);
        }
      }
    }

    // variable tasks: the uses of the tasks on s are bounded by what the others leave
    for (int kind : new int[] {0, 1, 3}) {
      Store store = new Store();
      IntVar s = new IntVar(store, "s", 0, 100_000_005);
      IntVar t = new IntVar(store, "t", 0, 536_870_000);
      IntVar d = new IntVar(store, "d", 1, 5);
      IntVar r = new IntVar(store, "r", 1, 4);
      IntVar u = new IntVar(store, "u", 2, 6);
      IntVar e = new IntVar(store, "e", 0, 4);
      IntVar w = new IntVar(store, "w", 3, 3);
      IntVar one = new IntVar(store, 1, 1);
      IntVar limit = new IntVar(store, "limit", 0, 5);
      store.impose(
          cumulativeOfKind(
              kind,
              new IntVar[] {s, t, s, s},
              new IntVar[] {d, new IntVar(store, 3, 3), new IntVar(store, 6, 6), e},
              new IntVar[] {r, new IntVar(store, 1, 1), u, w},
              limit,
              new IntVar[] {one, one, one, one}));
      assertThat(store.consistency()).as("kind %d", kind).isTrue();
      assertThat(limit.min()).as("kind %d", kind).isEqualTo(3);
      assertThat(r.max()).as("kind %d", kind).isEqualTo(3);
      assertThat(u.max()).as("kind %d", kind).isEqualTo(4);
      // the third task on s would need 3 more: it has no duration
      assertThat(e.max()).as("kind %d", kind).isEqualTo(0);
    }

    // a task that may have no duration does not overlap
    for (int kind = 0; kind < 5; kind++) {
      Store store = new Store();
      IntVar s = new IntVar(store, "s", 0, 100_000_005);
      IntVar t = new IntVar(store, "t", 0, 536_870_000);
      IntVar d = new IntVar(store, "d", 0, 5);
      IntVar one = new IntVar(store, 1, 1);
      IntVar limit = new IntVar(store, "limit", 0, 1);
      store.impose(
          cumulativeOfKind(
              kind,
              new IntVar[] {s, t, s},
              new IntVar[] {d, new IntVar(store, 3, 3), new IntVar(store, 5, 5)},
              new IntVar[] {one, one, one},
              limit,
              new IntVar[] {one, one, one}));
      assertThat(store.consistency()).as("kind %d", kind).isTrue();
      assertThat(d.max()).as("kind %d", kind).isEqualTo(0);
    }
  }

  private static Constraint cumulativeOfKind(
      int kind, IntVar[] s, IntVar[] d, IntVar[] r, IntVar limit, IntVar[] present) {
    return switch (kind) {
      case 0 -> new CumulativeBasic(s, d, r, limit);
      case 1 -> new Cumulative(s, d, r, limit);
      case 2 -> new CumulativeUnary(s, d, r, limit, true);
      case 3 -> new CumulativeOptional(s, d, r, limit, present);
      default -> new CumulativeUnaryOptional(s, d, r, limit, present, true, true);
    };
  }

  /**
   * Two rectangles or boxes with the same origin variables and positive lengths overlap at that
   * origin. The rules read the origins' bounds and see no overlap while the origins are wide, so
   * diffn([x, t, x], [y, y, y], [2, 3, 2], [2, 2, 2]) was not found infeasible and the search
   * walked the width of x and y (FlatZinc: UNKNOWN). Nooverlap, Diffn and DiffnK now fail at once,
   * set to 0 the only length that may be 0 of a box sharing the origin of a box with positive
   * lengths, and leave boxes that share only some origins alone. Nooverlap.pairwiseOnly, which a
   * proof uses, keeps the rules on bounds only (see VeriPbProofTest).
   */
  @Test
  void rectanglesSharingTheirOriginsDoNotBothHavePositiveLengths() {
    for (int kind = 0; kind < 6; kind++) {
      for (int test = 0; test < 3; test++) {
        Store store = new Store();
        IntVar x = new IntVar(store, "x", 0, 100_000_005);
        IntVar y = new IntVar(store, "y", 0, 100_000_005);
        IntVar t = new IntVar(store, "t", 0, 536_870_000);
        IntVar h = new IntVar(store, "h", 0, 3);
        IntVar two = new IntVar(store, 2, 2);
        // test 0: rectangles 0 and 2 share both origins; 1: their y length may be 0; 2: they share
        // only x
        IntVar[][] rect = {
          {x, y, two, two},
          {t, y, new IntVar(store, 3, 3), two},
          {x, test == 2 ? t : y, two, test == 1 ? h : two}
        };
        store.impose(rectanglesOfKind(kind, rect));
        boolean consistent = store.consistency();
        assertThat(consistent).as("kind %d, test %d", kind, test).isEqualTo(test != 0);
        if (test == 1) {
          assertThat(h.max()).as("kind %d", kind).isEqualTo(0);
        }
      }
    }
  }

  private static Constraint rectanglesOfKind(int kind, IntVar[][] rect) {
    IntVar[][] origin = new IntVar[rect.length][];
    IntVar[][] length = new IntVar[rect.length][];
    for (int i = 0; i < rect.length; i++) {
      origin[i] = new IntVar[] {rect[i][0], rect[i][1]};
      length[i] = new IntVar[] {rect[i][2], rect[i][3]};
    }
    return switch (kind) {
      case 0 -> new Nooverlap(rect, true);
      case 1 -> new Nooverlap(rect, false);
      case 2 -> new Diffn(rect, true);
      case 3 -> new Diffn(rect, false);
      case 4 -> new DiffnK(origin, length, true);
      default -> new DiffnK(origin, length, false);
    };
  }

  /**
   * Upper form of Cumulatives: tasks with the same start variable, present on the same machine and
   * with positive durations, all run at that start. The sweep sees no compulsory part while the
   * start is wide, so cumulatives([s, t, s], [5, 3, 5], [1, 1, 1], [0, 0, 0], [1]) was not found
   * infeasible. It now fails at once, but not when the tasks are on different machines, when
   * another task with a negative height may run there, or in the lower form.
   */
  @Test
  void cumulativesTasksSharingAStartOnOneMachineFitUnderTheBound() {
    for (int test = 0; test < 5; test++) {
      Store store = new Store();
      IntVar s = new IntVar(store, "s", 0, 100_000_005);
      IntVar t = new IntVar(store, "t", 0, 536_870_000);
      IntVar u = new IntVar(store, "u", 0, 536_870_000);
      IntVar[] starts = {s, t, s, u};
      IntVar[] durations = {
        new IntVar(store, 5, 5),
        new IntVar(store, 3, 3),
        new IntVar(store, 5, 5),
        new IntVar(store, 0, test == 3 ? 1_000_000 : 0)
      };
      IntVar[] heights = {
        new IntVar(store, 1, 1),
        new IntVar(store, 1, 1),
        new IntVar(store, 1, 1),
        new IntVar(store, -1, -1)
      };
      IntVar[] machines = {
        new IntVar(store, 0, 0),
        new IntVar(store, 0, 0),
        test == 2 ? new IntVar(store, 1, 1) : new IntVar(store, 0, 0),
        new IntVar(store, 0, 0)
      };
      IntVar[] bounds = {
        new IntVar(store, test == 1 ? 2 : 1, test == 1 ? 2 : 1), new IntVar(store, 1, 1)
      };
      // test 0: two unit tasks on s over bound 1; 1: bound 2; 2: on two machines; 3: a task of
      // height -1 may cover s; 4: the lower form
      store.impose(new Cumulatives(starts, durations, heights, machines, bounds, test != 4, 0));
      assertThat(store.consistency()).as("test %d", test).isEqualTo(test != 0);
    }
  }

  /**
   * LexOrder with one variable at the same position of both vectors: that position is always equal.
   * Forcing x[i] < y[i] on it moved its bounds one value per call, so [a] <lex [a] over
   * -500000000..500000000 was not refuted and the search walked the domain (out of memory under
   * LCG). The order is now that of the vectors without the position.
   */
  @Test
  void lexOrderWithOneVariableAtAPositionOfBothVectorsSkipsIt() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          Store store = new Store();
          IntVar a = new IntVar(store, "a", -500_000_000, 500_000_000);
          store.impose(new LexOrder(new IntVar[] {a}, new IntVar[] {a}, true));
          assertThat(store.consistency()).isFalse();

          // [b, a] < [c, a] is b < c
          store = new Store();
          a = new IntVar(store, "a", -500_000_000, 500_000_000);
          IntVar b = new IntVar(store, "b", 7, 7);
          IntVar c = new IntVar(store, "c", 7, 7);
          store.impose(new LexOrder(new IntVar[] {b, a}, new IntVar[] {c, a}, true));
          assertThat(store.consistency()).isFalse();
        });

    Store store;
    IntVar a;
    IntVar b;
    IntVar c;

    // [a, b] <= [a, c, d] is [b] <= [c, d]; [a, b, d] <= [a, c] is [b, d] <= [c], so b < c
    for (boolean longerY : new boolean[] {true, false}) {
      store = new Store();
      a = new IntVar(store, "a", 0, 2);
      b = new IntVar(store, "b", 0, 2);
      c = new IntVar(store, "c", 0, 2);
      IntVar d = new IntVar(store, "d", 0, 2);
      IntVar[] x = longerY ? new IntVar[] {a, b} : new IntVar[] {a, b, d};
      IntVar[] y = longerY ? new IntVar[] {a, c, d} : new IntVar[] {a, c};
      store.impose(new LexOrder(x, y, false));
      // b <= c: 6 pairs, times a and d; b < c: 3 pairs
      assertThat(countInOrder(store, a, b, c, d))
          .as("longer y %b", longerY)
          .isEqualTo(longerY ? 54 : 27);
    }
  }

  /**
   * LexChain [p, a] < [q, d] < [r, a] with p = q = r: no two neighbours share a position, but the
   * first and the last do, and the passes moved the bounds of a and d one value per pass (47 s over
   * -500000000..500000000 before failing).
   */
  @Test
  void lexChainWithAPositionSharedByVectorsFurtherApartDoesNotWalkTheDomain() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          Store store = new Store();
          IntVar p = new IntVar(store, "p", 0, 0);
          IntVar q = new IntVar(store, "q", 0, 0);
          IntVar r = new IntVar(store, "r", 0, 0);
          IntVar a = new IntVar(store, "a", -500_000_000, 500_000_000);
          IntVar d = new IntVar(store, "d", -500_000_000, 500_000_000);
          store.impose(new LexChain(new IntVar[][] {{p, a}, {q, d}, {r, a}}, true));
          assertThat(store.consistency()).isFalse();
        });

    // the same order as without the repetition: [b, a] <= [c, d] <= [e, a] over 0..1
    for (boolean strict : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar[] v = new IntVar[5];
      for (int i = 0; i < v.length; i++) {
        v[i] = new IntVar(store, "v" + i, 0, 1);
      }
      IntVar a = v[0];
      store.impose(new LexChain(new IntVar[][] {{v[1], a}, {v[2], v[3]}, {v[4], a}}, strict));
      int expected = 0;
      for (int t = 0; t < 32; t++) {
        int[] x = {t & 1, t >> 1 & 1, t >> 2 & 1, t >> 3 & 1, t >> 4 & 1};
        int first = Integer.compare(2 * x[1] + x[0], 2 * x[2] + x[3]);
        int second = Integer.compare(2 * x[2] + x[3], 2 * x[4] + x[0]);
        if (strict ? first < 0 && second < 0 : first <= 0 && second <= 0) {
          expected++;
        }
      }
      assertThat(countInOrder(store, v)).as("strict %b", strict).isEqualTo(expected);
    }
  }

  /**
   * LexChain with one vector twice in a strict chain, or two neighbours with one variable at one
   * position. The passes, repeated while a repeated variable changed, moved its bounds one value
   * per pass: [a, b] < [a, b] over -500000000..500000000 did not fail in reasonable time (out of
   * memory under LCG), nor [a, b] < [c, d] < [a, b], nor [b, a] < [c, a] once b = c.
   */
  @Test
  void lexChainWithARepeatedVectorOrASharedPositionDoesNotWalkTheDomain() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          for (int test = 0; test < 3; test++) {
            Store store = new Store();
            IntVar a = new IntVar(store, "a", -500_000_000, 500_000_000);
            IntVar b = new IntVar(store, "b", -500_000_000, 500_000_000);
            IntVar c =
                new IntVar(store, "c", test == 2 ? 7 : -500_000_000, test == 2 ? 7 : 500_000_000);
            IntVar d =
                new IntVar(store, "d", test == 2 ? 7 : -500_000_000, test == 2 ? 7 : 500_000_000);
            IntVar[][] x =
                switch (test) {
                  case 0 -> new IntVar[][] {{a, b}, {a, b}};
                  case 1 -> new IntVar[][] {{a, b}, {c, d}, {a, b}};
                  default -> new IntVar[][] {{c, a}, {d, a}};
                };
            store.impose(new LexChain(x, true));
            assertThat(store.consistency()).as("test %d", test).isFalse();
          }
        });

    // the same order as without the repetition: [a, b] <= [a, c] <= [d, c] over 0..2 is b <= c and
    // a <= d, and b < c and a < d for the strict chain
    for (boolean strict : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar a = new IntVar(store, "a", 0, 2);
      IntVar b = new IntVar(store, "b", 0, 2);
      IntVar c = new IntVar(store, "c", 0, 2);
      IntVar d = new IntVar(store, "d", 0, 2);
      store.impose(new LexChain(new IntVar[][] {{a, b}, {a, c}, {d, c}}, strict));
      assertThat(countInOrder(store, a, b, c, d))
          .as("strict %b", strict)
          .isEqualTo(strict ? 9 : 36);
    }
  }

  /**
   * Values (nvalue) with a repeated variable: the variable was counted at each of its positions, so
   * nvalue(3, [a, a, b]) over 0..100000000 was not refuted and the search walked the domains.
   */
  @Test
  void valuesCountsARepeatedVariableOnce() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 100_000_000);
    IntVar b = new IntVar(store, "b", 0, 100_000_000);
    store.impose(new Values(new IntVar[] {a, a, b}, new IntVar(store, "n", 3, 3)));
    assertThat(store.consistency()).isFalse();

    // n = 1 when a = b, else 2: 3 + 6 solutions over 1..3
    store = new Store();
    a = new IntVar(store, "a", 1, 3);
    b = new IntVar(store, "b", 1, 3);
    IntVar n = new IntVar(store, "n", 1, 3);
    store.impose(new Values(new IntVar[] {a, b, a}, n));
    assertThat(store.consistency()).isTrue();
    assertThat(n.max()).isEqualTo(2);
    assertThat(countInOrder(store, a, b, n)).isEqualTo(9);
  }

  /**
   * int_lin_eq_reif([1, 1], [x, y], 0, b) with b = 1 in search made x the mirror image of a sparse
   * y by intersecting the domains; under lazy clause generation every value removed between them
   * was an atom (the model of that one constraint ran out of memory at -Xmx1g).
   */
  @Test
  void reifiedXplusYeqCCopiesOnlyTheBoundsOfASparseMirrorIntoALargeVariableUnderLcg() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", -1_000_000, 1_000_000);
    IntVar y = new IntVar(store, "y", -700_000, -700_000);
    y.addDom(3, 3);
    y.addDom(7, 7);
    y.addDom(300_000, 300_000);
    IntVar b = new IntVar(store, "b", 0, 1);
    store.impose(new Reified(new XplusYeqC(x, y, 0), b));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    assertThat(x.min()).isEqualTo(-300_000);
    assertThat(x.max()).isEqualTo(700_000);
    store.setLevel(store.level + 1);
    x.domain.in(store.level, x, -2, 699_999);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  /**
   * Cumulatives removed the starts of a task that meet a forbidden stretch of time from the middle
   * of its domain; under lazy clause generation every value removed was an atom, so placing a long
   * task on the machine in search ran out of memory at -Xmx1g (task of 9e7 over a start of 1e8). As
   * in the single-resource sweep, the pruning now keeps to the bounds then.
   */
  @Test
  void cumulativesUnderLcgDoesNotRemoveAStretchFromTheMiddleOfAWideStart() {
    Store store = new Store();
    IntVar sA = new IntVar(store, "sA", 100_000, 100_000);
    IntVar sB = new IntVar(store, "sB", 0, 1_000_000);
    IntVar mA = new IntVar(store, "mA", 0, 1);
    IntVar one = new IntVar(store, 1, 1);
    store.impose(
        new Cumulatives(
            new IntVar[] {sA, sB},
            new IntVar[] {new IntVar(store, 500_000, 500_000), one},
            new IntVar[] {one, one},
            new IntVar[] {mA, new IntVar(store, 0, 0)},
            new IntVar[] {one, one},
            true,
            0));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    mA.domain.in(store.level, mA, 0, 0);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    store.setLevel(store.level + 1);
    sB.domain.in(store.level, sB, 300_000, 300_000);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  /**
   * Values removed the gaps between the ranges of values that keep the minimum number of values
   * from the middle of a variable; under lazy clause generation every value removed was an atom
   * (65,000 atoms for one node of nvalue(n, [x, y, z]) with x in 0..65000 once n = 2).
   */
  @Test
  void valuesUnderLcgDoesNotRemoveAGapFromTheMiddleOfALargeVariable() {
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 65_000);
    IntVar y = new IntVar(store, "y", 0, 10);
    IntVar z = new IntVar(store, "z", 64_990, 65_000);
    IntVar n = new IntVar(store, "n", 2, 3);
    store.impose(new Values(new IntVar[] {x, y, z}, n));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    n.domain.in(store.level, n, 2, 2);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    store.setLevel(store.level + 1);
    // a value in the gap needs three values
    x.domain.in(store.level, x, 30_000, 30_000);
    assertThat(store.consistency()).isFalse();
    trail.detach();
  }

  @Test
  void unaryTransitionWithManyTasksOnOneStartIsBuiltInQuadraticTime() {
    // the pairs of tasks sharing a start grew one pair at a time: 1000 optional tasks on one
    // start (a FlatZinc constant is one shared variable) took 147 s to build
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          int n = 1000;
          Store store = new Store();
          IntVar start = new IntVar(store, "s", 0, 0);
          IntVar zero = new IntVar(store, 0, 0);
          IntVar[] starts = new IntVar[n];
          IntVar[] durations = new IntVar[n];
          IntVar[] optional = new IntVar[n];
          for (int i = 0; i < n; i++) {
            starts[i] = start;
            durations[i] = zero;
            optional[i] = new IntVar(store, 0, 1);
          }
          store.impose(
              new UnaryTransition(starts, durations, new int[n], new int[][] {{0}}, optional));
          assertThat(store.consistency()).isTrue();
        });
  }

  /**
   * UnaryTransition with two tasks on one start variable: one precedes the other only if its
   * duration and the transition after it are 0. The pair rule reads only the bounds of the starts,
   * so disjunctive_setup([s, t, s], [5, 3, 5], ...) over 0..100000000 was not refuted and the
   * search walked the domain of s.
   */
  @Test
  void unaryTransitionTasksSharingAStartNeedAZeroDuration() {
    int[][] zero = {{0}};
    Store store = new Store();
    IntVar s = new IntVar(store, "s", 0, 100_000_000);
    IntVar t = new IntVar(store, "t", 0, 100_000_000);
    IntVar five = new IntVar(store, 5, 5);
    store.impose(
        new UnaryTransition(
            new IntVar[] {s, t, s},
            new IntVar[] {five, new IntVar(store, 3, 3), five},
            new int[3],
            zero));
    assertThat(store.consistency()).isFalse();

    // a duration that may be 0 is set to 0; an optional task is absent
    store = new Store();
    s = new IntVar(store, "s", 0, 100_000_000);
    IntVar d = new IntVar(store, "d", 0, 4);
    IntVar present = new IntVar(store, "p", 0, 1);
    IntVar one = new IntVar(store, 1, 1);
    store.impose(
        new UnaryTransition(
            new IntVar[] {s, s, s},
            new IntVar[] {new IntVar(store, 2, 2), d, new IntVar(store, 2, 2)},
            new int[3],
            zero,
            new IntVar[] {one, one, present}));
    assertThat(store.consistency()).isTrue();
    assertThat(d.max()).isZero();
    assertThat(present.max()).isZero();
  }

  @Test
  void cumulativesTakesAMachineVariableSharedByTasksOnOneStartOnce() {
    // the machine rule took the shared variable at each of its tasks, and each time scanned the
    // group and all tasks for each machine: 4000 tasks on one start and one machine variable took
    // about 10 s for 20 calls
    int n = 4000;
    int m = 20;
    for (boolean fits : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar start = new IntVar(store, "s", 0, 0);
      IntVar machine = new IntVar(store, "m", 1, m);
      IntVar one = new IntVar(store, 1, 1);
      IntVar[] starts = new IntVar[n];
      IntVar[] ones = new IntVar[n];
      IntVar[] machines = new IntVar[n];
      Arrays.fill(starts, start);
      Arrays.fill(ones, one);
      Arrays.fill(machines, machine);
      IntVar[] bounds = new IntVar[m];
      for (int k = 0; k < m; k++) {
        // all tasks fit on every machine, or on the last one only
        int bound = fits || k == m - 1 ? n : n - 1;
        bounds[k] = new IntVar(store, bound, bound);
      }
      store.impose(new Cumulatives(starts, ones, ones, machines, bounds, true, 1));
      assertTimeoutPreemptively(
          Duration.ofSeconds(5),
          () -> {
            assertThat(store.consistency()).isTrue();
            for (int k = 1; fits && k < m; k++) {
              store.setLevel(store.level + 1);
              store.impose(new XneqC(machine, k));
              assertThat(store.consistency()).isTrue();
            }
          });
      assertThat(machine.value()).isEqualTo(m);
    }
  }

  /**
   * Cumulatives tasks with one start variable and one machine variable are on one machine whatever
   * its value; the same-start rule needed the machine fixed, so cumulatives([s, t, s], ..., [m, m,
   * m], [1, 1]) with m in 0..1 walked the domain of s when the search did not fix m first. A
   * machine the tasks overload is now no value of the machine variable.
   */
  @Test
  void cumulativesTasksSharingAStartAndAMachineVariableFitUnderItsBound() {
    for (int test = 0; test < 2; test++) {
      Store store = new Store();
      IntVar s = new IntVar(store, "s", 0, 100_000_000);
      IntVar t = new IntVar(store, "t", 0, 100_000_000);
      IntVar m = new IntVar(store, "m", 0, 1);
      IntVar one = new IntVar(store, 1, 1);
      IntVar five = new IntVar(store, 5, 5);
      // test 0: bounds 1 and 1, no machine fits; 1: machine 1 has bound 2
      IntVar[] bounds = {one, new IntVar(store, test + 1, test + 1)};
      store.impose(
          new Cumulatives(
              new IntVar[] {s, t, s},
              new IntVar[] {five, new IntVar(store, 3, 3), five},
              new IntVar[] {one, one, one},
              new IntVar[] {m, m, m},
              bounds,
              true,
              0));
      assertThat(store.consistency()).as("test %d", test).isEqualTo(test == 1);
      if (test == 1) {
        assertThat(m.value()).isEqualTo(1);
      }
    }
  }

  /**
   * A variable at positions i &lt; j of IncreasingNValue makes x[i..j] equal, but each place was
   * filtered as a variable of its own, up to a fixpoint that removed one value per pass:
   * increasing_nvalue(2, [a, a]) over 0..400000 ran for minutes before it failed, and [a, b, a]
   * kept two distinct values possible.
   */
  @Test
  void increasingNValueWithARepeatedVariableTiesThePlacesBetween() {
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 5);
    IntVar b = new IntVar(store, "b", 2, 9);
    IntVar count = new IntVar(store, "count", 1, 3);
    store.impose(new IncreasingNValue(new IntVar[] {a, b, a}, count));
    assertThat(store.consistency()).isTrue();
    assertThat(new int[] {a.min(), a.max(), b.min(), b.max()}).containsExactly(2, 5, 2, 5);
    assertThat(count.singleton(1)).as("count %s", count).isTrue();

    assertTimeoutPreemptively(
        Duration.ofSeconds(10),
        () -> {
          Store wide = new Store();
          IntVar x = new IntVar(wide, "x", 0, 400_000);
          wide.impose(new IncreasingNValue(new IntVar[] {x, x}, new IntVar(wide, 2, 2)));
          assertThat(wide.consistency()).isFalse();
        });
  }

  /**
   * A variable at two positions of a strictly increasing sum would be below itself, but the bound
   * passes found that out by moving its bounds one value per pass: increasing_sum([a, b, a], s)
   * strict over -500000000..500000000 took 26 s to fail.
   */
  @Test
  void strictIncreasingSumWithARepeatedVariableFailsAtOnce() {
    assertTimeoutPreemptively(
        Duration.ofSeconds(5),
        () -> {
          Store store = new Store();
          IntVar a = new IntVar(store, "a", -500_000_000, 500_000_000);
          IntVar b = new IntVar(store, "b", -500_000_000, 500_000_000);
          IntVar s = new IntVar(store, "s", -536_870_000, 536_870_000);
          store.impose(new IncreasingSum(new IntVar[] {a, b, a}, s, true));
          assertThat(store.consistency()).isFalse();
        });
    // the non-strict order holds with a = b
    Store store = new Store();
    IntVar a = new IntVar(store, "a", 0, 9);
    IntVar b = new IntVar(store, "b", 3, 20);
    IntVar s = new IntVar(store, "s", 0, 100);
    store.impose(new IncreasingSum(new IntVar[] {a, b, a}, s, false));
    assertThat(store.consistency()).isTrue();
    assertThat(new int[] {a.min(), a.max(), b.min(), b.max()}).containsExactly(3, 9, 3, 9);
  }

  @Test
  void hybridTableKeepsItselfWhileALargeVariableHoldsUnsupportedValuesUnderLcg() {
    // jacop_short_table_int([b, x], [0, *, 1, 5, 1, 1999995]): b = 1 under lazy clause generation
    // removed the classes between 5 and 1999995 from x, an atom for every value; removed by the
    // bounds only, they stay in x, and the table must stay until x has left them
    Store store = new Store();
    IntVar b = new IntVar(store, "b", 0, 1);
    IntVar x = new IntVar(store, "x", 0, 2_000_000);
    Restriction[][] rows = {
      {Restriction.eq(0), Restriction.any()},
      {Restriction.eq(1), Restriction.le(5)},
      {Restriction.eq(1), Restriction.ge(1_999_995)}
    };
    store.impose(new HybridTable(new IntVar[] {b, x}, rows));
    assertThat(store.consistency()).isTrue();
    AtomicTrail trail = new AtomicTrail(store);
    store.setLevel(store.level + 1);
    b.domain.in(store.level, b, 1, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(trail.size()).isLessThan(20);
    assertThat(x.min()).isZero();
    assertThat(x.max()).isEqualTo(2_000_000);
    int level = store.level;
    store.setLevel(level + 1);
    x.domain.in(store.level, x, 7, 7);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(level + 1);
    store.setLevel(level + 1);
    x.domain.in(store.level, x, 6, 1_999_994);
    assertThat(store.consistency()).isFalse();
    store.removeLevel(level + 1);
    store.setLevel(level + 1);
    x.domain.in(store.level, x, 1_999_990, 2_000_000);
    assertThat(store.consistency()).isTrue();
    assertThat(x.min()).isEqualTo(1_999_995);
    trail.detach();
  }

  @Test
  void cumulativeUnaryRechecksATaskWhoseDurationIsAStartItPruned() {
    // s2 is the start of task 2 and the duration of tasks 1 and 3: task 3 may have no duration,
    // so the call set it aside, and then fixed s2 = 3 from task 2; task 3 = [0, 3) overlaps
    // task 0 = [2, 3), and the store accepted the schedule
    for (boolean profile : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar s0 = new IntVar(store, "s0", 2, 2);
      IntVar s1 = new IntVar(store, "s1", 0, 0);
      IntVar s2 = new IntVar(store, "s2", 0, 3);
      IntVar s3 = new IntVar(store, "s3", 0, 0);
      IntVar one = new IntVar(store, 1, 1);
      IntVar[] durations = {one, s2, new IntVar(store, 3, 3), s2};
      IntVar[] uses = {one, new IntVar(store, 0, 0), one, one};
      store.impose(
          new CumulativeUnary(new IntVar[] {s0, s1, s2, s3}, durations, uses, one, profile));
      assertThat(store.consistency()).as("profile " + profile).isFalse();
    }
  }

  @Test
  void nonStrictDiffnKIsImposedInLinearTime() {
    // the pruning event of each argument scanned all lengths: 40000 boxes took about 18 s to impose
    // non-strict against 0.4 s strict
    int n = 40_000;
    Store store = new Store();
    IntVar[][] origins = new IntVar[n][];
    IntVar[][] lengths = new IntVar[n][];
    for (int i = 0; i < n; i++) {
      origins[i] = new IntVar[] {new IntVar(store, 3 * i, 3 * i), new IntVar(store, 0, 0)};
      lengths[i] = new IntVar[] {new IntVar(store, 0, 2), new IntVar(store, 1, 2)};
    }
    DiffnK diffn = new DiffnK(origins, lengths, false);
    assertTimeoutPreemptively(Duration.ofSeconds(5), () -> store.impose(diffn));
    assertThat(diffn.getConsistencyPruningEvent(lengths[n - 1][1])).isEqualTo(IntDomain.ANY);
    assertThat(diffn.getConsistencyPruningEvent(origins[n - 1][0])).isEqualTo(IntDomain.BOUND);
  }

  @Test
  void nonStrictDiffnKWakesUpWhenALengthLosesAValueAboveZero() {
    // box 2 of length {0, 2} in x has no room next to boxes 0 and 1, so it must be empty; the
    // removal of 1 from {0..2} raised its smallest positive length without a bound event
    Store store = new Store();
    IntVar[][] origin = {
      {new IntVar(store, 1, 1), new IntVar(store, 2, 2)},
      {new IntVar(store, 0, 1), new IntVar(store, 1, 1)},
      {new IntVar(store, 0, 0), new IntVar(store, 1, 2)}
    };
    IntVar l20 = new IntVar(store, "l20", 0, 2);
    IntVar[][] length = {
      {new IntVar(store, 2, 2), new IntVar(store, 0, 2)},
      {new IntVar(store, 1, 2), new IntVar(store, 2, 2)},
      {l20, new IntVar(store, 1, 2)}
    };
    store.impose(new DiffnK(origin, length, false));
    assertThat(store.consistency()).isTrue();
    assertThat(l20.max()).isEqualTo(2);
    store.setLevel(store.level + 1);
    l20.domain.inComplement(store.level, l20, 1);
    assertThat(store.consistency()).isTrue();
    assertThat(l20.singleton(0)).isTrue();
  }

  @Test
  void cumulativeUnaryRechecksTheUsesWhenTheLimitIsAStartItPruned() {
    // l is the limit and the start of task a: the edge finding put a before b and fixed l = 3
    // after the call had compared the uses with the limit 4, and b using 4 > 3 was accepted
    for (boolean optional : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar l = new IntVar(store, "l", 3, 4);
      IntVar[] starts = {l, new IntVar(store, "sb", 4, 4)};
      IntVar[] durations = {new IntVar(store, 1, 1), new IntVar(store, 2, 2)};
      IntVar[] uses = {new IntVar(store, 3, 3), new IntVar(store, 4, 4)};
      IntVar present = new IntVar(store, 1, 1);
      store.impose(
          optional
              ? new CumulativeUnaryOptional(
                  starts, durations, uses, l, new IntVar[] {present, present})
              : new CumulativeUnary(starts, durations, uses, l));
      // l = 4: [4, 5) using 3 and [4, 6) using 4 exceed 4; l = 3: b alone exceeds 3
      boolean consistent = store.consistency();
      assertThat(consistent && l.singleton()).as("optional " + optional).isFalse();
    }
  }

  @Test
  void cumulativeUnaryOptionalRechecksATaskWhosePresenceIsAStartItPruned() {
    // s2 is the start of task 2 and the presence of task 0; without profile and edge finding the
    // optional overload made task 0 absent, which fixed s2 = 0, and the present tasks 1 = [0, 1)
    // and 2 = [0, 2) were accepted though they overlap
    for (boolean profile : new boolean[] {false, true}) {
      for (boolean edgeFind : new boolean[] {false, true}) {
        Store store = new Store();
        IntVar s0 = new IntVar(store, "s0", 0, 0);
        IntVar s1 = new IntVar(store, "s1", 0, 0);
        IntVar s2 = new IntVar(store, "s2", 0, 1);
        IntVar one = new IntVar(store, 1, 1);
        IntVar[] durations = {one, one, new IntVar(store, 2, 2)};
        store.impose(
            new CumulativeUnaryOptional(
                new IntVar[] {s0, s1, s2},
                durations,
                new IntVar[] {one, one, one},
                one,
                new IntVar[] {s2, one, one},
                profile,
                edgeFind));
        assertThat(store.consistency())
            .as("profile " + profile + ", edge finding " + edgeFind)
            .isFalse();
      }
    }
  }

  @Test
  void knapsackDpWithLimitZeroChecksFixedQuantities() {
    // with a limit of 0 table cells the dynamic program never ran, not even for fixed quantities:
    // q = 0 with profit 16 was accepted although its profit is 0
    for (boolean adaptive : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar q = new IntVar(store, "q", 0, 0);
      IntVar capacity = new IntVar(store, "c", 0, 0);
      IntVar profit = new IntVar(store, "p", 16, 16);
      store.impose(
          new KnapsackDP(new int[] {2}, new int[] {2}, new IntVar[] {q}, capacity, profit, 0)
              .adaptive(adaptive));
      assertThat(store.consistency()).as("adaptive " + adaptive).isFalse();
    }
  }

  @Test
  void diff2AndDisjointWithARepeatedOriginFailAtOnce() {
    // two rectangles on the same origin variables with positive lengths overlap there, but the
    // forbidden regions read the origins' bounds and the search walked their width (10^12 nodes)
    for (int k = 0; k < 4; k++) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 1_000_000);
      IntVar y = new IntVar(store, "y", 0, 1_000_000);
      IntVar t = new IntVar(store, "t", 0, 1_000_000);
      IntVar two = new IntVar(store, 2, 2);
      IntVar three = new IntVar(store, 3, 3);
      IntVar[][] rects = {{x, y, two, two}, {t, y, three, two}, {x, y, two, two}};
      store.impose(k < 2 ? new Diff2(rects, k == 0) : new Disjoint(rects, k == 2));
      assertThat(store.consistency()).as("case " + k).isFalse();
    }
    // with one rectangle of positive lengths, another one on its origin gets its only length that
    // may be 0 set to 0
    for (boolean disjoint : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 1_000_000);
      IntVar y = new IntVar(store, "y", 0, 1_000_000);
      IntVar l = new IntVar(store, "l", 0, 2);
      IntVar two = new IntVar(store, 2, 2);
      IntVar[][] rects = {{x, y, l, two}, {x, y, two, two}};
      store.impose(disjoint ? new Disjoint(rects) : new Diff2(rects));
      assertThat(store.consistency()).isTrue();
      assertThat(l.singleton(0)).as("disjoint " + disjoint + ": " + l).isTrue();
    }
  }

  @Test
  void multiCumulativeWithARepeatedStartFailsAtOnce() {
    // tasks that last on one start variable run together at that start, but the time table sees
    // no compulsory part while the start is wide and the search walked its width; on the second
    // resource the two tasks on s use 2 + 2 > 3
    for (int max : new int[] {3, 4}) {
      Store store = new Store();
      IntVar s = new IntVar(store, "s", 0, 1_000_000);
      IntVar t = new IntVar(store, "t", 0, 1_000_000);
      IntVar limit = new IntVar(store, "limit", 0, max);
      store.impose(
          new MultiCumulative(
              new IntVar[] {s, t, s},
              new int[] {5, 3, 5},
              new int[][] {{1, 1, 1}, {2, 1, 2}},
              new IntVar[] {new IntVar(store, 2, 2), limit}));
      assertThat(store.consistency()).as("limit 0.." + max).isEqualTo(max == 4);
    }
  }

  @Test
  void geostWithAShapeOfOnlyZeroSizeBoxesHasAnAreaOfZero() {
    // the internal check of Shape.area took an area of 0 for a negative one and threw under
    // jacop.asserts.enabled; a box of size 0 overlaps nothing, so all 9 * 9 placements hold
    Store store = new Store();
    List<Shape> shapes =
        List.of(
            new Shape(0, new int[] {0, 0}, new int[] {0, 0}),
            new Shape(1, new int[] {0, 0}, new int[] {1, 1}));
    IntVar[] x = new IntVar[4];
    List<GeostObject> objects = new ArrayList<>();
    for (int i = 0; i < 2; i++) {
      x[2 * i] = new IntVar(store, "x" + i, 0, 2);
      x[2 * i + 1] = new IntVar(store, "y" + i, 0, 2);
      objects.add(
          new GeostObject(
              i,
              new IntVar[] {x[2 * i], x[2 * i + 1]},
              new IntVar(store, i, i),
              new IntVar(store, 0, 0),
              new IntVar(store, 1, 1),
              new IntVar(store, 1, 1)));
    }
    store.impose(
        new Geost(objects, List.of(new NonOverlapping(objects, new int[] {0, 1})), shapes));

    assertThat(store.consistency()).isTrue();
    assertThat(shapes.get(0).area()).isZero();
    assertThat(noOfAllSolutions(store, x)).isEqualTo(81);
  }

  @Test
  void valueBasedSoftGccDecompositionCostsASoftLowerBoundAboveTheNumberOfVariables() {
    // one variable, value 2 counted once, soft bounds 3..4: x0 = 2 costs 3 - 1 = 2
    for (boolean primitive : new boolean[] {true, false}) {
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", -1, 3);
      IntVar h0 = new IntVar(store, "h0", 1, 1);
      IntVar h1 = new IntVar(store, "h1", 0, 1);
      IntVar cost = new IntVar(store, "cost", 2, 8);
      IntVar[] x = {x0};
      SoftGCC softGcc;
      if (primitive) {
        softGcc =
            new SoftGCC(
                x,
                new IntVar[] {h0},
                new int[] {2},
                new int[] {3},
                new int[] {4},
                cost,
                ViolationMeasure.VALUE_BASED);
        softGcc.primitiveDecomposition(store).forEach(store::impose);
      } else {
        // a value counted twice takes the primitive decomposition
        softGcc =
            new SoftGCC(
                x,
                new IntVar[] {h0, h1},
                new int[] {2, 2},
                new int[] {3, 0},
                new int[] {4, 1},
                cost,
                ViolationMeasure.VALUE_BASED);
        store.imposeDecomposition(softGcc);
      }
      assertThat(store.consistency()).isTrue();
      IntVar[] vars = primitive ? new IntVar[] {x0, cost} : new IntVar[] {x0, h1, cost};
      assertThat(noOfAllSolutions(store, vars)).isEqualTo(1);
    }
  }

  @Test
  void valueBasedSoftGccAcceptsNegativeSoftCountersAndBounds() {
    // jacop_softgcc([x1, x2], [1], [h1], [s1], c) with s1 in -2..-1: c = h1 - s1, 8 solutions
    Store store = new Store();
    IntVar x1 = new IntVar(store, "x1", 1, 2);
    IntVar x2 = new IntVar(store, "x2", 1, 2);
    IntVar h1 = new IntVar(store, "h1", 0, 2);
    IntVar s1 = new IntVar(store, "s1", -2, -1);
    IntVar c = new IntVar(store, "c", 0, 10);
    store.imposeDecomposition(
        new SoftGCC(
            new IntVar[] {x1, x2},
            new IntVar[] {h1},
            new int[] {1},
            new IntVar[] {s1},
            c,
            ViolationMeasure.VALUE_BASED));
    assertThat(store.consistency()).isTrue();
    assertThat(noOfAllSolutions(store, new IntVar[] {x1, x2, h1, s1, c})).isEqualTo(8);
    assertThat(c.min()).isEqualTo(1);

    // a soft lower bound near Integer.MIN_VALUE never binds: x0 = 0 costs 0, x0 = 1 costs 1 (the
    // capacity range -2147483647..0 of the zero-cost arc made the network fail at the root)
    for (int lower : new int[] {Integer.MIN_VALUE + 1, Integer.MIN_VALUE}) {
      store = new Store();
      IntVar y = new IntVar(store, "y", 0, 1);
      IntVar h = new IntVar(store, "h", 0, 1);
      IntVar yCost = new IntVar(store, "yCost", 0, IntDomain.MAX_INT);
      store.imposeDecomposition(
          new SoftGCC(
              new IntVar[] {y},
              new IntVar[] {h},
              new int[] {1},
              new int[] {lower},
              new int[] {0},
              yCost,
              ViolationMeasure.VALUE_BASED));
      assertThat(store.consistency()).isTrue();
      assertThat(noOfAllSolutions(store, new IntVar[] {y, h, yCost})).isEqualTo(2);
    }

    // soft bounds 5..5 and -3..-2: x0 = 1 costs 4 + 2, x0 = 2 costs 5 + 3
    store = new Store();
    IntVar x0 = new IntVar(store, "x0", 1, 2);
    IntVar[] hard = {new IntVar(store, "h0", 0, 1), new IntVar(store, "h1", 0, 1)};
    IntVar cost = new IntVar(store, "cost", 0, 20);
    store.imposeDecomposition(
        new SoftGCC(
            new IntVar[] {x0},
            hard,
            new int[] {1, 2},
            new int[] {5, -3},
            new int[] {5, -2},
            cost,
            ViolationMeasure.VALUE_BASED));
    assertThat(store.consistency()).isTrue();
    assertThat(cost.min()).isEqualTo(6);
    assertThat(noOfAllSolutions(store, new IntVar[] {x0, hard[0], hard[1], cost})).isEqualTo(2);
  }

  @Test
  void variableBasedSoftGccNeverMeetsANegativeSoftCounter() {
    // the counts (0, 1, 1 or 3) can meet s0 = 0 only: x1 = 0 with s = (0, 1, 1) costs 0 and with
    // s = (0, 2, 1) costs 1 (one variable moves to value 1 and leaves the uncounted values)
    for (boolean primitive : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x0 = new IntVar(store, "x0", 2, 2);
      IntVar x1 = new IntVar(store, "x1", -1, 0);
      IntVar x2 = new IntVar(store, "x2", 1, 1);
      IntVar h0 = new IntVar(store, "h0", 0, 0);
      IntVar h1 = new IntVar(store, "h1", 1, 1);
      IntVar h2 = new IntVar(store, "h2", 1, 1);
      h2.addDom(3, 3);
      IntVar s0 = new IntVar(store, "s0", -3, -3);
      s0.addDom(0, 0);
      s0.addDom(3, 3);
      IntVar s1 = new IntVar(store, "s1", 1, 2);
      IntVar s2 = new IntVar(store, "s2", 0, 1);
      s2.addDom(3, 3);
      IntVar cost = new IntVar(store, "cost", 0, 0);
      cost.addDom(2, 3);
      cost.addDom(8, 9);
      cost.addDom(14, 14);
      SoftGCC softGcc =
          new SoftGCC(
              new IntVar[] {x0, x1, x2},
              new IntVar[] {h0, h1, h2},
              new int[] {4, 1, 2},
              new IntVar[] {s0, s1, s2},
              cost,
              ViolationMeasure.VARIABLE_BASED);
      if (primitive) {
        softGcc.primitiveDecomposition(store).forEach(store::impose);
      } else {
        store.imposeDecomposition(softGcc);
      }
      IntVar[] vars = {x1, h2, s0, s1, s2, cost};
      assertThat(store.consistency()).isTrue();
      assertThat(noOfAllSolutions(store, vars)).isEqualTo(2);
    }

    // jacop_softgcc_var([x1, x2], [1], [h1], [s1], c) with s1 in -2..-1 has no solution
    Store store = new Store();
    IntVar[] x = {new IntVar(store, "x1", 1, 2), new IntVar(store, "x2", 1, 2)};
    IntVar h1 = new IntVar(store, "h1", 0, 2);
    IntVar s1 = new IntVar(store, "s1", -2, -1);
    IntVar c = new IntVar(store, "c", 0, 10);
    store.imposeDecomposition(
        new SoftGCC(
            x,
            new IntVar[] {h1},
            new int[] {1},
            new IntVar[] {s1},
            c,
            ViolationMeasure.VARIABLE_BASED));
    assertThat(store.consistency()).isFalse();
  }

  @Test
  void softGccRejectsASoftLowerBoundAboveItsSoftUpperBound() {
    // no count meets the soft bounds 1..0, yet the variable-based network costed x0 = 0 at 1 and
    // x0 = 1 at 0, the primitive decompositions answered other costs, and the value-based network
    // threw only when imposed
    for (ViolationMeasure measure :
        new ViolationMeasure[] {ViolationMeasure.VALUE_BASED, ViolationMeasure.VARIABLE_BASED}) {
      Store store = new Store();
      IntVar[] x = {new IntVar(store, "x0", 0, 1)};
      IntVar[] hard = {new IntVar(store, "h", 0, 1)};
      IntVar cost = new IntVar(store, "cost", 0, 10);
      assertThatThrownBy(
              () ->
                  new SoftGCC(x, hard, new int[] {1}, new int[] {1}, new int[] {0}, cost, measure))
          .isInstanceOf(IllegalArgumentException.class)
          .hasMessageContaining("soft lower bound 1 above soft upper bound 0");
      // without countedValue the values 0 and 1 of x0 are counted
      IntVar[] hards = {hard[0], new IntVar(store, "h0", 0, 1)};
      assertThatThrownBy(
              () -> new SoftGCC(x, hards, new int[] {0, 2}, new int[] {1, 1}, cost, measure))
          .isInstanceOf(IllegalArgumentException.class)
          .hasMessageContaining("soft lower bound 2 above soft upper bound 1");
      store.imposeDecomposition(
          new SoftGCC(x, hard, new int[] {1}, new int[] {1}, new int[] {1}, cost, measure));
      assertThat(store.consistency()).isTrue();
      assertThat(noOfAllSolutions(store, new IntVar[] {x[0], hard[0], cost})).isEqualTo(2);
    }
  }

  @Test
  void variableBasedSoftGccDecompositionAcceptsASoftLowerBoundNearMinValue() {
    // the soft lower bound counts as 0, so no variable must change: 4 solutions with cost 0, as
    // with the network; the decomposition computed softLower - count in int, which wrapped to a
    // shortage above n for count 1 and 2 and left only x0 = x1 = 0
    for (int lower : new int[] {Integer.MIN_VALUE, Integer.MIN_VALUE + 1}) {
      for (boolean primitive : new boolean[] {true, false}) {
        Store store = new Store();
        IntVar[] x = {new IntVar(store, "x0", 0, 1), new IntVar(store, "x1", 0, 1)};
        IntVar h = new IntVar(store, "h", 0, 2);
        IntVar cost = new IntVar(store, "cost", 0, IntDomain.MAX_INT);
        SoftGCC softGcc =
            new SoftGCC(
                x,
                new IntVar[] {h},
                new int[] {1},
                new int[] {lower},
                new int[] {1},
                cost,
                ViolationMeasure.VARIABLE_BASED);
        if (primitive) {
          softGcc.primitiveDecomposition(store).forEach(store::impose);
        } else {
          store.imposeDecomposition(softGcc);
        }
        assertThat(store.consistency()).isTrue();
        assertThat(noOfAllSolutions(store, new IntVar[] {x[0], x[1], h, cost})).isEqualTo(4);
      }
    }
  }

  @Test
  void softGccNetworkAcceptsSoftBoundsNearMaxValue() {
    // soft bounds 4..6 and 2147483646..2147483646 over two variables: no count meets them (and
    // the value-based cost exceeds MAX_INT), so there is no solution; the flows of the network
    // overflowed instead ("Bad capacity" with checks on), as they did for the soft bounds
    // Integer.MIN_VALUE..Integer.MIN_VALUE of the value-based network.
    for (ViolationMeasure measure :
        new ViolationMeasure[] {ViolationMeasure.VALUE_BASED, ViolationMeasure.VARIABLE_BASED}) {
      for (int[] bounds :
          new int[][] {
            {Integer.MAX_VALUE - 1, Integer.MAX_VALUE - 1}, {Integer.MIN_VALUE, Integer.MIN_VALUE}
          }) {
        Store store = new Store();
        IntVar[] x = new IntVar[2];
        for (int i = 0; i < 2; i++) {
          x[i] = new IntVar(store, "x" + i, 0, 0);
          x[i].addDom(2, 3);
        }
        IntVar[] hard = {new IntVar(store, "h0", 1, 1), new IntVar(store, "h1", 0, 0)};
        IntVar cost = new IntVar(store, "cost", 0, 1);
        cost.addDom(3, 7);
        store.imposeDecomposition(
            new SoftGCC(
                x,
                hard,
                new int[] {1, 2},
                new int[] {4, bounds[0]},
                new int[] {6, bounds[1]},
                cost,
                measure));
        if (store.consistency()) {
          assertThat(noOfAllSolutions(store, new IntVar[] {x[0], x[1], cost})).isZero();
        }
      }
    }
  }

  @Test
  void networkDecompositionKeepsAZeroFlowOnArcsOfNodesWithoutInOrOutArcs() {
    // C -> D with flow z in 0..3, both nodes of balance 0: the only flow is z = 0, which the
    // network flow keeps; the decomposition skipped nodes with arcs on one side only, so z was free
    for (boolean decomposed : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar z = new IntVar(store, "z", 0, 3);
      NetworkBuilder net = new NetworkBuilder(new IntVar(store, "cost", 0, 0));
      Node c = net.addNode("C", 0);
      Node d = net.addNode("D", 0);
      net.addArc(c, d, 0, z);
      if (decomposed) {
        net.primitiveDecomposition(store).forEach(store::impose);
      } else {
        store.impose(net.build());
      }
      assertThat(noOfAllSolutions(store, new IntVar[] {z})).as("decomposed " + decomposed).isOne();
    }
  }

  @Test
  void networkDecompositionBalancesFlowsWhoseSumLeavesTheIntegerRange() {
    // two arcs each way between S and A with flows 0 or 3e8: in = out at each node has 6 solutions,
    // one of them with 6e8 through each node; the decomposition summed the flows into a variable
    // of MIN_INT..MAX_INT and lost it
    int big = 300_000_000;
    for (boolean decomposed : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar[] f = new IntVar[4];
      for (int i = 0; i < 4; i++) {
        f[i] = new IntVar(store, "f" + i, 0, 0);
        f[i].addDom(big, big);
      }
      NetworkBuilder net = new NetworkBuilder(new IntVar(store, "cost", 0, 0));
      Node s = net.addNode("S", 0);
      Node a = net.addNode("A", 0);
      net.addArc(s, a, 0, f[0]);
      net.addArc(s, a, 0, f[1]);
      net.addArc(a, s, 0, f[2]);
      net.addArc(a, s, 0, f[3]);
      if (decomposed) {
        net.primitiveDecomposition(store).forEach(store::impose);
      } else {
        store.impose(net.build());
      }
      assertThat(noOfAllSolutions(store, f)).as("decomposed " + decomposed).isEqualTo(6);
    }
  }

  @Test
  void networkDecompositionCostsArcsWhoseWeightedFlowLeavesTheIntegerRange() {
    // S -> A with flow x in {0, 3e8} at weight w in 1..2 and A -> S with flow y at weight -1:
    // x = y and the cost is x * w - y, 4 solutions, one with x * w = 6e8; the decomposition made
    // x * w a variable of MIN_INT..MAX_INT and lost it, and now refuses the arc instead
    int big = 300_000_000;
    for (boolean decomposed : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 0);
      x.addDom(big, big);
      IntVar y = new IntVar(store, "y", 0, 0);
      y.addDom(big, big);
      IntVar w = new IntVar(store, "w", 1, 2);
      IntVar cost = new IntVar(store, "cost", -10, big + 10);
      NetworkBuilder net = new NetworkBuilder(cost);
      Node s = net.addNode("S", 0);
      Node a = net.addNode("A", 0);
      net.addArc(s, a, w, x);
      net.addArc(a, s, -1, y);
      if (decomposed) {
        assertThatThrownBy(() -> net.primitiveDecomposition(store))
            .isInstanceOf(IllegalArgumentException.class);
      } else {
        store.impose(net.build());
        assertThat(noOfAllSolutions(store, new IntVar[] {x, y, w, cost})).isEqualTo(4);
      }
    }
    // with x in {0, 2e8} the products fit: the decomposition keeps the 4 solutions
    Store store = new Store();
    IntVar x = new IntVar(store, "x", 0, 0);
    x.addDom(200_000_000, 200_000_000);
    IntVar y = new IntVar(store, "y", 0, 0);
    y.addDom(200_000_000, 200_000_000);
    IntVar w = new IntVar(store, "w", 1, 2);
    IntVar cost = new IntVar(store, "cost", -10, big);
    NetworkBuilder net = new NetworkBuilder(cost);
    Node s = net.addNode("S", 0);
    Node a = net.addNode("A", 0);
    net.addArc(s, a, w, x);
    net.addArc(a, s, -1, y);
    net.primitiveDecomposition(store).forEach(store::impose);
    assertThat(noOfAllSolutions(store, new IntVar[] {x, y, w, cost})).isEqualTo(4);
  }

  @Test
  void networkFlowRefusesBalancesBeyondInt() {
    // five arcs S -> A with flows -5e8 or 5e8 and balances 5e8, -5e8 have ten solutions; the
    // network simplex started S at 5e8 + 5 * 5e8, beyond int, and found none: the network is now
    // refused, as with four arcs (2.5e9), while three arcs (2e9) keep their three solutions
    for (int k = 3; k <= 5; k++) {
      Store store = new Store();
      NetworkBuilder net = new NetworkBuilder(new IntVar(store, "cost", 0, 0));
      Node s = net.addNode("S", 500_000_000);
      Node a = net.addNode("A", -500_000_000);
      IntVar[] f = new IntVar[k];
      for (int i = 0; i < k; i++) {
        f[i] = new IntVar(store, "f" + i, -500_000_000, -500_000_000);
        f[i].addDom(500_000_000, 500_000_000);
        net.addArc(s, a, 0, f[i]);
      }
      if (k > 3) {
        assertThatThrownBy(net::build).isInstanceOf(IllegalArgumentException.class);
      } else {
        store.impose(net.build());
        assertThat(noOfAllSolutions(store, f)).isEqualTo(3);
      }
    }
  }

  @Test
  void lexOfEmptyRowsComparesThemEqual() {
    // empty rows are equal, so Lex <= holds and Lex < fails, as for LexOrder; the two-row
    // decomposition threw ArrayIndexOutOfBoundsException and the automaton of three rows
    // NullPointerException (<=) or NegativeArraySizeException (<)
    for (int rows = 2; rows <= 4; rows++) {
      for (boolean lt : new boolean[] {false, true}) {
        Store store = new Store();
        IntVar z = new IntVar(store, "z", 0, 2);
        store.imposeDecomposition(new Lex(new IntVar[rows][0], lt));
        int expected = lt ? 0 : 3;
        assertThat(store.consistency() ? noOfAllSolutions(store, new IntVar[] {z}) : 0)
            .as("rows=%d lt=%b", rows, lt)
            .isEqualTo(expected);
      }
    }
  }

  @Test
  void pathCostBoundFailsSelectedEdgeItWouldRemove() {
    // edge 2-3 leads into the excluded node 3, so no path from 0 back to 0 uses it: the bound
    // removed it while open but accepted it once selected (and claimed satisfied), so the LCG
    // explanation checker found a "solution" to the clause of the removal
    for (int e2 = 0; e2 <= 1; e2++) {
      Store store = new Store();
      int[] from = {3, 2, 2, 0, 0};
      int[] to = {2, 1, 3, 1, 1};
      int[] w = {2, 1, 2, 3, 3};
      IntVar s = new IntVar(store, "s", 0, 0);
      IntVar t = new IntVar(store, "t", 0, 0);
      IntVar[] ns = {
        new IntVar(store, "n0", 1, 1),
        new IntVar(store, "n1", 1, 1),
        new IntVar(store, "n2", 1, 1),
        new IntVar(store, "n3", 0, 0)
      };
      IntVar[] es = {
        new IntVar(store, "e0", 0, 0),
        new IntVar(store, "e1", 1, 1),
        new IntVar(store, "e2", e2, 1),
        new IntVar(store, "e3", 1, 1),
        new IntVar(store, "e4", 1, 1)
      };
      // with every variable fixed the bound must not claim satisfaction either
      IntVar cost = new IntVar(store, "cost", e2 == 0 ? 1 : 11, 11);
      // BoundedPath.decompose adds PathCostBound (package-private) last
      List<Constraint> parts =
          new BoundedPath(from, to, w, s, t, ns, es, cost, 0, false).decompose(store);
      Constraint bound = parts.get(parts.size() - 1);
      assertThat(bound).isInstanceOf(SatisfiedPresent.class);
      store.impose(bound);
      if (e2 == 0) {
        assertThat(store.consistency()).isTrue();
        assertThat(es[2].max()).isZero();
      } else {
        assertThat(((SatisfiedPresent) bound).satisfied()).isFalse();
        assertThat(store.consistency()).isFalse();
      }
    }
  }

  // Constraint.removeConstraint() returned before it cleared the first run the store owes after a
  // level was removed when the constraint has no variables: the removed constraint ran again at
  // the next consistency call, and failed the store once its state had changed.
  @Test
  void removedEmptyScopeConstraintDoesNotRunAgain() {
    for (boolean empty : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 3);
      FailingTemporary c = empty ? new FailingTemporary() : new FailingTemporary(x);
      store.impose(c);
      store.setLevel(1);
      assertThat(store.consistency()).isTrue();
      store.removeLevel(1);
      store.setLevel(0);
      c.fail = true;
      c.removeConstraint();
      int runs = c.runs;
      assertThat(store.consistency()).as("empty scope " + empty).isTrue();
      assertThat(c.runs).as("empty scope " + empty).isEqualTo(runs);
      assertThat(c.firstRunOwed()).as("empty scope " + empty).isFalse();
      assertThat(x.dom().getSize()).isEqualTo(4);
    }
  }

  // A constraint without variables that removes itself in its own run keeps the first call the
  // store owes it after its level is removed: clearing it there listed the constraint once more in
  // the store's owed first calls every time the level was removed
  @Test
  void emptyScopeConstraintRemovedInItsOwnRunIsListedOnce() throws ReflectiveOperationException {
    Field owed = Store.class.getDeclaredField("undoneRunsSize");
    owed.setAccessible(true);
    for (boolean empty : new boolean[] {false, true}) {
      Store store = new Store();
      IntVar x = new IntVar(store, "x", 0, 3);
      FailingTemporary c = empty ? new FailingTemporary() : new FailingTemporary(x);
      c.removeItself = true;
      store.impose(c);
      for (int i = 1; i <= 100; i++) {
        store.setLevel(1);
        assertThat(store.consistency()).as("empty scope " + empty).isTrue();
        store.removeLevel(1);
        store.setLevel(0);
        assertThat(c.runs).as("empty scope " + empty).isEqualTo(i);
        assertThat(owed.getInt(store))
            .as("empty scope " + empty + ", cycle " + i)
            .isLessThanOrEqualTo(1);
      }
    }
  }

  /** A temporary constraint that counts its runs and fails once told to. */
  private static final class FailingTemporary extends Constraint {
    boolean fail;
    boolean removeItself;
    int runs;

    FailingTemporary(IntVar... xs) {
      numberId = 1;
      setScope(xs);
    }

    @Override
    public void consistency(Store store) {
      runs++;
      if (fail) {
        throw Store.failException;
      }
      if (removeItself) {
        removeConstraint();
      }
    }

    @Override
    public int getDefaultConsistencyPruningEvent() {
      return IntDomain.ANY;
    }

    @Override
    public String toString() {
      return "FailingTemporary";
    }
  }
}
