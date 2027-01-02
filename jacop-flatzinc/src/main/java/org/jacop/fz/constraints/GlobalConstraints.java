/*
 * GlobalConstraints.java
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

package org.jacop.fz.constraints;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.BiConsumer;
import org.jacop.constraints.AllDifferentLists;
import org.jacop.constraints.AllEqual;
import org.jacop.constraints.Alldiff;
import org.jacop.constraints.AlldifferentExcept;
import org.jacop.constraints.AlldifferentExceptZero;
import org.jacop.constraints.Alternative;
import org.jacop.constraints.Among;
import org.jacop.constraints.AmongVar;
import org.jacop.constraints.AndBool;
import org.jacop.constraints.ArgMax;
import org.jacop.constraints.ArgMin;
import org.jacop.constraints.Assignment;
import org.jacop.constraints.AtLeast;
import org.jacop.constraints.AtMost;
import org.jacop.constraints.CardinalityMatrix;
import org.jacop.constraints.ChannelReif;
import org.jacop.constraints.Circuit;
import org.jacop.constraints.Conditional;
import org.jacop.constraints.ConditionalSelect;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.Count;
import org.jacop.constraints.CountBounds;
import org.jacop.constraints.CountValues;
import org.jacop.constraints.CountValuesBounds;
import org.jacop.constraints.CountVar;
import org.jacop.constraints.DecomposedConstraint;
import org.jacop.constraints.Decreasing;
import org.jacop.constraints.Deviation;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.ExtensionalSupportMdd;
import org.jacop.constraints.GCC;
import org.jacop.constraints.GlobalCardinality;
import org.jacop.constraints.IfThen;
import org.jacop.constraints.IfThenElse;
import org.jacop.constraints.IfThenElseBool;
import org.jacop.constraints.Implies;
import org.jacop.constraints.In;
import org.jacop.constraints.Increasing;
import org.jacop.constraints.InterDistance;
import org.jacop.constraints.LexChain;
import org.jacop.constraints.LexOrder;
import org.jacop.constraints.LinearInt;
import org.jacop.constraints.Max;
import org.jacop.constraints.Member;
import org.jacop.constraints.Min;
import org.jacop.constraints.MultiInterDistance;
import org.jacop.constraints.Or;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.constraints.Same;
import org.jacop.constraints.SeqPrecedeChain;
import org.jacop.constraints.Sequence;
import org.jacop.constraints.SoftAlldifferent;
import org.jacop.constraints.SoftGCC;
import org.jacop.constraints.Sort;
import org.jacop.constraints.Span;
import org.jacop.constraints.Spread;
import org.jacop.constraints.StockingCost;
import org.jacop.constraints.Stretch;
import org.jacop.constraints.Subcircuit;
import org.jacop.constraints.SubcircuitCost;
import org.jacop.constraints.SumBool;
import org.jacop.constraints.SumInt;
import org.jacop.constraints.SymmetricAlldifferent;
import org.jacop.constraints.SymmetricGCC;
import org.jacop.constraints.TableCliques;
import org.jacop.constraints.UsedBy;
import org.jacop.constraints.ValuePrecede;
import org.jacop.constraints.Values;
import org.jacop.constraints.ViolationMeasure;
import org.jacop.constraints.WeightedSubcircuits;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.XgtC;
import org.jacop.constraints.XgteqC;
import org.jacop.constraints.XgteqY;
import org.jacop.constraints.XltY;
import org.jacop.constraints.XlteqC;
import org.jacop.constraints.XlteqY;
import org.jacop.constraints.XmulCeqZ;
import org.jacop.constraints.XmulYeqZ;
import org.jacop.constraints.XneqY;
import org.jacop.constraints.XplusCeqZ;
import org.jacop.constraints.XplusClteqZ;
import org.jacop.constraints.XplusYeqC;
import org.jacop.constraints.XplusYeqZ;
import org.jacop.constraints.XplusYlteqZ;
import org.jacop.constraints.cumulative.Cumulative;
import org.jacop.constraints.cumulative.CumulativeBasic;
import org.jacop.constraints.cumulative.CumulativeOptional;
import org.jacop.constraints.cumulative.CumulativeUnary;
import org.jacop.constraints.cumulative.CumulativeUnaryOptional;
import org.jacop.constraints.cumulative.Cumulatives;
import org.jacop.constraints.cumulative.HornFlow;
import org.jacop.constraints.cumulative.UnaryTransition;
import org.jacop.constraints.diffn.Diffn;
import org.jacop.constraints.diffn.DiffnK;
import org.jacop.constraints.diffn.Nooverlap;
import org.jacop.constraints.geost.Dbox;
import org.jacop.constraints.geost.ExternalConstraint;
import org.jacop.constraints.geost.Geost;
import org.jacop.constraints.geost.GeostObject;
import org.jacop.constraints.geost.InArea;
import org.jacop.constraints.geost.NonOverlapping;
import org.jacop.constraints.geost.Shape;
import org.jacop.constraints.knapsack.Knapsack;
import org.jacop.constraints.netflow.NetworkBuilder;
import org.jacop.constraints.netflow.NetworkFlow;
import org.jacop.constraints.netflow.simplex.Node;
import org.jacop.constraints.regular.CostMdd;
import org.jacop.constraints.regular.CostRegular;
import org.jacop.constraints.regular.Regular;
import org.jacop.constraints.table.BinaryBitTable;
import org.jacop.constraints.table.HybridTable;
import org.jacop.constraints.table.NegativeTable;
import org.jacop.constraints.table.Restriction;
import org.jacop.constraints.table.TableCompressor;
import org.jacop.constraints.table.TableReified;
import org.jacop.core.BooleanVar;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.Interval;
import org.jacop.core.IntervalDomain;
import org.jacop.core.IntervalEnumeration;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.floats.constraints.PeqC;
import org.jacop.floats.constraints.PeqQ;
import org.jacop.floats.core.FloatVar;
import org.jacop.fz.ASTScalarFlatExpr;
import org.jacop.fz.FzConsole;
import org.jacop.fz.ParserTreeConstants;
import org.jacop.fz.SimpleNode;
import org.jacop.jasat.lcg.LcgSolver;
import org.jacop.prob.constraints.ChanceSum;
import org.jacop.prob.constraints.ChanceTable;
import org.jacop.prob.constraints.ProbMdd;
import org.jacop.prob.constraints.ScenarioChance;
import org.jacop.prob.dist.Dist;
import org.jacop.prob.num.ProbArith;
import org.jacop.set.constraints.AdisjointB;
import org.jacop.set.constraints.AeqB;
import org.jacop.set.constraints.AeqS;
import org.jacop.set.core.SetVar;
import org.jacop.util.fsm.Fsm;
import org.jacop.util.fsm.FsmState;
import org.jacop.util.fsm.FsmTransition;

/**
 * Generation of global constraints in flatzinc.
 *
 * @author Krzysztof Kuchcinski
 */
class GlobalConstraints implements ParserTreeConstants {

  // default value of the boolean system properties that switch off a filtering rule
  private static final String FALSE = "false";

  // smallest circuit or subcircuit that gets the implied Alldistinct without ::domain
  static final int CIRCUIT_ALLDISTINCT_MIN_SIZE = 30;

  // the most values that jacop_same and jacop_used_by count one by one under --proof
  private static final int SAME_PROOF_VALUES = 1 << 16;

  final Store store;
  final Support support;

  // the two-dimensional diffn constraints read so far: x, y, lx, ly
  private final List<IntVar[][]> diffnProjections = new ArrayList<>();

  // the tasks of the cumulative constraints read so far, see taskKey
  private final Set<List<IntVar>> cumulativeTasks = new HashSet<>();

  // Tables with the same tuples (after the filtering by the domains) share one tuple array, the
  // reformulation of the table and, through the first HybridTable posted for them, the bit-sets
  // built from the tuples. Models such as CrazyFrog post one large binary table on a thousand pairs
  // of variables, and pigeonsPlus (XCSP 2017) one table of 5.8 million rows on eight lists of eight
  // variables, which ran out of 4 GB when each table had its own tuples and cells.
  private final Map<TableTuples, int[][]> internedTables = new HashMap<>();
  private final Map<int[][], HybridTable> tableByTuples = new IdentityHashMap<>();
  private final Map<int[][], TableReformulation.Result> reformulations = new IdentityHashMap<>();
  // the binary tables of the reformulations above, by their pairs, so that the many tables over
  // one relation share the index of each binary part
  private final Map<int[][], HybridTable> binaryParts = new IdentityHashMap<>();

  // The first HybridTable posted for the rows of a short table, compared by content.
  private final Map<ShortTableRows, HybridTable> shortTables = new HashMap<>();

  /** The rows of a short table and its star value, compared by content. */
  private record ShortTableRows(List<int[]> rows, int star, int hash) {
    ShortTableRows(List<int[]> rows, int star) {
      this(rows, star, hash(rows, star));
    }

    private static int hash(List<int[]> rows, int star) {
      int h = star;
      for (int[] row : rows) {
        h = 31 * h + Arrays.hashCode(row);
      }
      return h;
    }

    @Override
    public boolean equals(Object o) {
      if (!(o instanceof ShortTableRows(List<int[]> otherRows, int otherStar, int otherHash))
          || otherHash != hash
          || otherStar != star
          || otherRows.size() != rows.size()) {
        return false;
      }
      for (int i = 0; i < rows.size(); i++) {
        if (!Arrays.equals(rows.get(i), otherRows.get(i))) {
          return false;
        }
      }
      return true;
    }

    @Override
    public int hashCode() {
      return hash;
    }

    @Override
    public String toString() {
      return "ShortTableRows[rows=" + rows.size() + ", star=" + star + ", hash=" + hash + "]";
    }
  }

  /** The tuples of a table, compared by content. */
  private record TableTuples(int[][] tuples, int hash) {
    TableTuples(int[][] tuples) {
      this(tuples, Arrays.deepHashCode(tuples));
    }

    @Override
    public boolean equals(Object o) {
      return o instanceof TableTuples(int[][] otherTuples, int otherHash)
          && otherHash == hash
          && Arrays.deepEquals(otherTuples, tuples);
    }

    @Override
    public String toString() {
      return "TableTuples[tuples=" + Arrays.deepToString(tuples) + ", hash=" + hash + "]";
    }

    @Override
    public int hashCode() {
      return hash;
    }
  }

  boolean useDisjunctions;
  boolean useCumulativeUnary;
  ArrayList<Pair> duplicates;

  public GlobalConstraints(Support support) {
    this.store = support.store;
    this.support = support;
  }

  /**
   * Filters out entries where the boolean variable is false (max == 0) from parallel arrays.
   *
   * @param b the boolean variable array
   * @param x the corresponding value array
   * @return a pair of filtered arrays: [filteredB, filteredX]
   */
  private static IntVar[][] filterFalseEntries(IntVar[] b, IntVar[] x) {
    ArrayList<IntVar> bn = new ArrayList<>();
    ArrayList<IntVar> xn = new ArrayList<>();
    for (int i = 0; i < b.length; i++) {
      if (b[i].max() != 0) {
        bn.add(b[i]);
        xn.add(x[i]);
      }
    }
    return new IntVar[][] {bn.toArray(new IntVar[0]), xn.toArray(new IntVar[0])};
  }

  /**
   * Checks for duplicate variables in the given array and throws a FailException if any are found.
   *
   * @param vars the array of variables to check
   */
  private static void checkForDuplicateVariables(IntVar[] vars) {
    HashSet<IntVar> varSet = new HashSet<>();
    for (IntVar value : vars) {
      if (varSet.contains(value)) {
        // problem unsatisfied since the same variables are on the list;
        // cannot get different values.
        throw Store.failException;
      } else {
        varSet.add(value);
      }
    }
  }

  void gen_jacop_cumulative(SimpleNode node) {

    IntVar[] str = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] dur = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] res = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));

    nonNegativeLimitOfTasks(str, b);
    nonNegative(dur);
    nonNegative(res);
    cumulativeTasks.add(taskKey(str, dur, res));
    poseCumulative(str, dur, res, b);
  }

  /**
   * Prunes the limit of a cumulative over at least one task to b &ge; 0, as the decompositions of
   * the MiniZinc standard library do (fzn_cumulative, and fzn_cumulative_opt's time decomposition):
   * the load at a time no task covers is 0 and must fit within the limit. Over no task the limit
   * stays free.
   */
  private void nonNegativeLimitOfTasks(IntVar[] str, IntVar b) {
    if (str.length > 0 && b.min() < 0) {
      b.domain.inMin(store.level, b, 0);
    }
  }

  private void poseCumulative(IntVar[] str, IntVar[] dur, IntVar[] res, IntVar b) {

    IntVar[][] sdr = filterCumulativeTasks(str, dur, res);
    IntVar[] s = sdr[0];
    IntVar[] d = sdr[1];
    IntVar[] r = sdr[2];

    b = nonNegativeLimit(b);

    if (cumulativeResourceSumWithinCapacity(r, b)) {
      return;
    }

    if (s.length == 1) {
      if (d[0].min() > 0) {
        support.pose(new XlteqY(r[0], b));
      } else {
        // a task that may have zero duration does not need to fit within the limit
        support.delayedConstraints.add(new CumulativeBasic(s, d, r, b));
      }
      return;
    }
    if (s.length == 0) {
      return;
    }
    if (support.options.proof() != null) {
      // --proof: the time table, which unit propagation over the time-indexed encoding states, and
      // over fixed tasks the energy and edge-finding rules, whose reasons the proof derives as sums
      // of the encoding's lines over an overloaded window
      if (allVarGround(d) && allVarGround(r)) {
        support.delayedConstraints.add(configureCumulative(new Cumulative(s, d, r, b)));
      } else {
        support.delayedConstraints.add(new CumulativeBasic(s, d, r, b));
      }
      return;
    }
    if (poseInterDistance(s, d, r, b)) {
      return;
    }
    if (b.max() == 1) {
      poseCumulativeUnaryBranch(s, d, r, b);
      return;
    }

    int[] minNext = computeResourceMinAndNextMin(r);
    int min = minNext[0];
    int nextMin = minNext[1];
    boolean unaryPossible =
        (min > b.max() / 2) || (nextMin > b.max() / 2 && min + nextMin > b.max());

    if (unaryPossible) {
      poseCumulativeUnaryPossible(s, d, r, b);
    } else if (allVarGround(d) && allVarGround(r)) {
      poseCumulativeGround(s, d, r, b);
    } else {
      poseCumulativeBasicWithImplied(s, d, r, b);
    }
  }

  /**
   * Returns the limit max(b, 0) for a limit b that may be negative: a running task uses at least 1,
   * so a negative limit holds only while no task runs, as the limit max(b, 0) does; the propagators
   * take no negative limit.
   */
  private IntVar nonNegativeLimit(IntVar b) {
    if (b.min() >= 0) {
      return b;
    }
    IntVar zero = support.dictionary.getConstant(0);
    if (b.max() <= 0) {
      return zero;
    }
    IntVar limit = new IntVar(support.store, 0, b.max());
    support.pose(new Max(new IntVar[] {b, zero}, limit));
    return limit;
  }

  /**
   * The mode of the inter-distance detection, from the system property {@code
   * org.jacop.fz.interDistance}: {@code true} (the default) replaces a cumulative of tasks with one
   * length and one resource use by InterDistance or MultiInterDistance, {@code add} posts them next
   * to the cumulative, {@code false} turns the detection off.
   *
   * @return the mode: true, add or false.
   */
  static String interDistanceMode() {
    return System.getProperty("org.jacop.fz.interDistance", "true").toLowerCase();
  }

  /**
   * A cumulative whose tasks have one fixed length p &gt; 1 and one fixed resource use k, with a
   * fixed capacity b, is multi_inter_distance(s, b / k, p): at most b / k starts in any window of
   * p. With b / k = 1 it is inter_distance(s, p).
   *
   * @return true if the cumulative is replaced.
   */
  private boolean poseInterDistance(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {
    String mode = interDistanceMode();
    if ("false".equals(mode) || !b.singleton() || !d[0].singleton() || !r[0].singleton()) {
      return false;
    }
    int p = d[0].value();
    int k = r[0].value();
    if (p < 2 || k < 1) {
      return false;
    }
    for (int i = 1; i < s.length; i++) {
      if (!d[i].singleton(p) || !r[i].singleton(k)) {
        return false;
      }
    }
    int m = b.value() / k;
    if (m == 0) {
      // no task fits under the capacity
      throw Store.failException;
    }
    if (m >= s.length) {
      return false;
    }
    if (support.options.debug()) {
      FzConsole.println(
          "% cumulative of " + s.length + " tasks of length " + p + " as inter-distance, m = " + m);
    }
    support.delayedConstraints.add(
        m == 1 ? new InterDistance(s, p) : new MultiInterDistance(s, m, p));
    return !"add".equals(mode);
  }

  private IntVar[][] filterCumulativeTasks(IntVar[] str, IntVar[] dur, IntVar[] res) {
    ArrayList<IntVar> start = new ArrayList<>();
    ArrayList<IntVar> duration = new ArrayList<>();
    ArrayList<IntVar> resource = new ArrayList<>();
    for (int i = 0; i < str.length; i++) {
      if (!res[i].singleton(0) && !dur[i].singleton(0)) {
        start.add(str[i]);
        duration.add(dur[i]);
        resource.add(res[i]);
      }
    }
    return new IntVar[][] {
      start.toArray(new IntVar[0]), duration.toArray(new IntVar[0]), resource.toArray(new IntVar[0])
    };
  }

  private boolean cumulativeResourceSumWithinCapacity(IntVar[] r, IntVar b) {
    long resSum = 0;
    for (IntVar v : r) {
      resSum += v.max();
    }
    return resSum <= b.min();
  }

  private void poseCumulativeUnaryBranch(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {
    if (allVarOne(d) && allVarOne(r)) {
      // the same start variable twice means two overlapping tasks
      checkForDuplicateVariables(s);
      support.pose(new Alldiff(s));
      // a limit 0..1: each task of use 1 runs, so the limit is 1
      support.pose(new XgteqC(b, 1));
    } else {
      support.delayedConstraints.add(new CumulativeUnary(s, d, r, b, true));
    }
  }

  private int[] computeResourceMinAndNextMin(IntVar[] r) {
    int min = Math.min(r[0].min(), r[1].min());
    int nextMin = Math.max(r[0].min(), r[1].min());
    for (int i = 2; i < r.length; i++) {
      if (r[i].min() < min) {
        nextMin = min;
        min = r[i].min();
      } else if (r[i].min() < nextMin) {
        nextMin = r[i].min();
      }
    }
    return new int[] {min, nextMin};
  }

  private void poseCumulativeUnaryPossible(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {
    if (allVarOne(d)) {
      // the same start variable twice means two overlapping tasks
      checkForDuplicateVariables(s);
      support.pose(new Alldiff(s));
      for (IntVar intVar : r) {
        support.pose(new XlteqY(intVar, b));
      }
    } else {
      support.delayedConstraints.add(new CumulativeUnary(s, d, r, b, true));
    }
  }

  private void poseCumulativeGround(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {
    HashSet<Integer> diff = new HashSet<>();
    for (IntVar e : r) {
      diff.add(e.min());
    }
    double n = r.length;
    double k = diff.size();
    Cumulative cumul = new Cumulative(s, d, r, b);
    if (2 * n * n < n * k * Math.log10(n) / Math.log10(2.0)) {
      cumul.doQuadraticEdgeFind(true);
    }
    support.delayedConstraints.add(configureCumulative(cumul));
    applyCumulativeImpliedOptions(s, d, r, b);
  }

  private void poseCumulativeBasicWithImplied(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {
    if (Boolean.parseBoolean(System.getProperty("fz_cumulative_variable_basic", FALSE))) {
      support.delayedConstraints.add(new CumulativeBasic(s, d, r, b));
    } else {
      // edge finding and the energy rules use minimal durations and resource use, so they are
      // sound for variable tasks too; if edge finding is switched on, use the quadratic one
      // since the number of distinct minimal resource uses, which the O(kn log n) one depends
      // on, changes during search
      Cumulative cumul = new Cumulative(s, d, r, b);
      cumul.doQuadraticEdgeFind(true);
      support.delayedConstraints.add(configureCumulative(cumul));
    }
    applyCumulativeImpliedOptions(s, d, r, b);
    if (timeIndexedCumulative(s, d, r)) {
      // redundant: local search does not evaluate it
      support.implied(() -> poseTimeIndexedCumulative(s, d, r, b));
    }
  }

  // the most (task, time point) pairs of the time-indexed decomposition of a cumulative
  private static final int TIME_INDEXED_PAIRS =
      Integer.getInteger("org.jacop.fz.cumulativeTimeIndexedPairs", 4000);

  /**
   * Whether a cumulative with variable durations also gets the time-resource decomposition, from
   * the system property {@code org.jacop.fz.cumulativeTimeIndexed}: {@code lcg} (the default) under
   * lazy clause generation only, {@code true} always, {@code false} never. It is posted only when
   * the resource uses are fixed and the tasks have at most {@code
   * org.jacop.fz.cumulativeTimeIndexedPairs} (task, time point) pairs.
   *
   * <p>The cumulative propagators take the earliest end of a task as its earliest start plus its
   * shortest duration. When another constraint bounds the end of the task, such as a stockpile that
   * stays until it is reclaimed, the part [latest start, earliest end) of the task is compulsory,
   * but no cumulative rule sees it. The decomposition states the task's presence at each time point
   * through the literals of its start and of its end, and lazy clause generation learns from them
   * (Schutt, Feydy, Stuckey and Wallace, Why cumulative decomposition is not as bad as it sounds,
   * CP 2009). XCSP 2024 Cargo-22 proves its optimum in 4 s and Cargo-10 in 62-154 s, which no 600 s
   * run proved before.
   */
  private boolean timeIndexedCumulative(IntVar[] s, IntVar[] d, IntVar[] r) {
    String mode = System.getProperty("org.jacop.fz.cumulativeTimeIndexed", "lcg").toLowerCase();
    if (!("true".equals(mode) || "lcg".equals(mode) && support.options.lcg())) {
      return false;
    }
    if (allVarGround(d) || !allVarGround(r)) {
      return false;
    }
    long pairs = 0;
    for (int i = 0; i < s.length; i++) {
      pairs += Math.max(0L, (long) s[i].max() + d[i].max() - s[i].min());
    }
    return pairs <= TIME_INDEXED_PAIRS;
  }

  /**
   * Posts, for each time point t, the sum of the resource uses of the tasks that run at t, task i
   * running at t when s[i] &lt;= t &lt; s[i] + d[i], at most the capacity.
   */
  private void poseTimeIndexedCumulative(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {
    int n = s.length;
    IntVar[] end = new IntVar[n];
    // the time points of the tasks' windows s.min..s.max + d.max - 1 only, in long: the gaps
    // between far-apart tasks are not walked, and a window may end at Integer.MAX_VALUE
    List<long[]> windows = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      if (d[i].max() > 0 && r[i].value() > 0) {
        windows.add(
            new long[] {
              s[i].min(), Math.min(Integer.MAX_VALUE, (long) s[i].max() + d[i].max() - 1)
            });
      }
    }
    windows.sort((w1, w2) -> Long.compare(w1[0], w2[0]));
    int points = 0;
    long next = Long.MIN_VALUE;
    for (long[] window : windows) {
      for (long time = Math.max(next, window[0]); time <= window[1]; time++) {
        int t = (int) time;
        List<Integer> tasks = new ArrayList<>();
        long most = 0;
        for (int i = 0; i < n; i++) {
          if (d[i].max() > 0
              && r[i].value() > 0
              && s[i].min() <= t
              && t < (long) s[i].max() + d[i].max()) {
            tasks.add(i);
            most += r[i].value();
          }
        }
        if (most <= b.min()) {
          continue;
        }
        points++;
        IntVar[] running = new IntVar[tasks.size() + 1];
        int[] uses = new int[tasks.size() + 1];
        for (int k = 0; k < tasks.size(); k++) {
          int i = tasks.get(k);
          if (end[i] == null) {
            end[i] =
                new IntVar(
                    support.store, s[i].min() + Math.max(0, d[i].min()), s[i].max() + d[i].max());
            support.pose(new XplusYeqZ(s[i], d[i], end[i]));
          }
          IntVar started = new IntVar(support.store, 0, 1);
          support.pose(new Reified(new XlteqC(s[i], t), started));
          IntVar notEnded = new IntVar(support.store, 0, 1);
          support.pose(new Reified(new XgtC(end[i], t), notEnded));
          running[k] = new IntVar(support.store, 0, 1);
          support.poseDc(new AndBool(new IntVar[] {started, notEnded}, running[k]));
          uses[k] = r[i].value();
        }
        running[tasks.size()] = b;
        uses[tasks.size()] = -1;
        support.pose(new LinearInt(running, uses, "<=", 0));
      }
      next = Math.max(next, window[1] + 1);
    }
    if (support.options.debug()) {
      FzConsole.println(
          "% cumulative of "
              + n
              + " tasks with variable durations, time-indexed at "
              + points
              + " points");
    }
  }

  /**
   * Sets the filtering rules of a cumulative constraint from the system properties
   * fz_cumulative_ttef (time-table edge finding), fz_cumulative_ttdr (time-table disjunctive
   * reasoning), fz_cumulative_ef (edge finding, off by default), fz_cumulative_quad_ef (quadratic
   * edge finding), fz_cumulative_overload (overload check), fz_cumulative_heef (horizontally
   * elastic edge finding, off by default) and fz_cumulative_adaptive (skipping the time-table
   * energy rules while they prune nothing, on by default).
   */
  static <T extends Cumulative> T configureCumulative(T c) {
    String p = System.getProperty("fz_cumulative_ttef");
    if (p != null) {
      c.doTimeTableEdgeFind(Boolean.parseBoolean(p));
    }
    p = System.getProperty("fz_cumulative_ttdr");
    if (p != null) {
      c.doTimeTableDisjunctive(Boolean.parseBoolean(p));
    }
    // time-table edge finding with time-table disjunctive reasoning solved more cumulative
    // benchmarks than with edge finding added, which cost more time than its pruning gained
    c.doEdgeFind(Boolean.parseBoolean(System.getProperty("fz_cumulative_ef", FALSE)));
    p = System.getProperty("fz_cumulative_quad_ef");
    if (p != null) {
      c.doQuadraticEdgeFind(Boolean.parseBoolean(p));
    }
    // on the cumulative benchmarks, skipping the time-table energy rules while they prune nothing
    // solved more instances and found better objectives, mainly on RCPSP where they rarely prune
    c.doAdaptiveEnergyReasoning(
        Boolean.parseBoolean(System.getProperty("fz_cumulative_adaptive", "true")));
    p = System.getProperty("fz_cumulative_overload");
    if (p != null) {
      c.doOverload(Boolean.parseBoolean(p));
    }
    c.doHorizontallyElasticEdgeFind(
        Boolean.parseBoolean(System.getProperty("fz_cumulative_heef", FALSE)));
    return c;
  }

  private void applyCumulativeImpliedOptions(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {
    poseHornFlow(s, d, r, b);
    String p = System.getProperty("fz_cumulative_use_disjunctions");
    if (p != null) {
      useDisjunctions = Boolean.parseBoolean(p);
    }
    p = System.getProperty("fz_cumulative_use_unary");
    if (p != null) {
      useCumulativeUnary = Boolean.parseBoolean(p);
    }
    // both are redundant: local search does not evaluate them
    if (useCumulativeUnary) {
      support.implied(() -> impliedCumulativeUnaryConstraints(s, d, r, b));
    }
    if (useDisjunctions) {
      support.implied(() -> impliedDisjunctionConstraints(s, d, r, b));
    }
  }

  /**
   * Adds the preemptive flow check {@link HornFlow} to a cumulative, as set by the system property
   * fz_cumulative_flow: {@code unit} for cumulatives whose tasks all use one unit (Horn's
   * P|r_j,d_j,pmtn| relaxation), {@code true} for every cumulative, {@code false} (the default) for
   * none.
   */
  private void poseHornFlow(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {
    String mode = System.getProperty("fz_cumulative_flow", FALSE);
    boolean unit = Arrays.stream(r).allMatch(v -> v.singleton(1));
    if ("true".equals(mode) || "unit".equals(mode) && unit) {
      // redundant: local search does not evaluate it
      support.implied(() -> support.delayedConstraints.add(new HornFlow(s, d, r, b)));
    }
  }

  void impliedCumulativeUnaryConstraints(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {

    int limit = b.max() / 2 + 1;

    ArrayList<IntVar> start = new ArrayList<>();
    ArrayList<IntVar> dur = new ArrayList<>();
    ArrayList<IntVar> res = new ArrayList<>();

    for (int i = 0; i < r.length; i++) {
      if (r[i].min() >= limit) {
        start.add(s[i]);
        dur.add(d[i]);
        res.add(r[i]);
      }
    }
    // use CumulativeUnary for tasks that have resource capacity greater than half of the cumulative
    // capacity bound.
    if (start.size() > 1) {
      support.delayedConstraints.add(new CumulativeUnary(start, dur, res, b, false));
    }
  }

  void impliedDisjunctionConstraints(IntVar[] s, IntVar[] d, IntVar[] r, IntVar b) {

    // use pairwaise task disjunction constraints for all pairs of tasks that have sum of resource
    // capacities
    // greater than the cumulative capacity bound.
    for (int i = 0; i < s.length; i++) {
      for (int j = i + 1; j < s.length; j++) {
        // a task of duration 0 uses nothing and may sit inside the other task
        if (r[i].min() + r[j].min() > b.max() && d[i].min() > 0 && d[j].min() > 0) {
          if (d[i].singleton() && d[j].singleton()) {
            support.pose(
                new Or(
                    new XplusClteqZ(s[i], d[i].value(), s[j]),
                    new XplusClteqZ(s[j], d[j].value(), s[i])));
          } else {
            support.pose(
                new Or(new XplusYlteqZ(s[i], d[i], s[j]), new XplusYlteqZ(s[j], d[j], s[i])));
          }
        }
      }
    }
  }

  void gen_jacop_circuit(SimpleNode node) {
    genCircuit(node, 1);
  }

  void gen_jacop_circuit_offset(SimpleNode node) {
    genCircuit(node, support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1)));
  }

  private void genCircuit(SimpleNode node, int offset) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    // successors must all be different, so the same variable (or constant) twice is infeasible
    checkForDuplicateVariables(v);

    support.pose(new Circuit(v, offset));

    // Circuit propagates all-different on values only
    addImpliedAlldistinct(v);
  }

  void gen_jacop_subcircuit(SimpleNode node) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    // successors must all be different, so the same variable (or constant) twice is infeasible
    checkForDuplicateVariables(v);
    subcircuit(v);

    // the successors of a subcircuit are all different too (x[i] = i is unique to i)
    addImpliedAlldistinct(v);
  }

  // under --proof a decomposition by positions, whose encoding unit propagation follows; the cut
  // and dominance reasons of Subcircuit it does not. The decomposition does not state that the
  // successors differ, and --proof implies -b, which leaves out the implied Alldistinct, so the
  // all-different is posted here: without it two nodes could share a successor (tpp and mario
  // proved optima below the true ones). The successors leave the positions open, and only fixed
  // positions rule out a second cycle, so the positions are search variables: a search that is not
  // lazy clause generation (-a, or the hand-over after a slow LCG) labelled the successors alone
  // and accepted two cycles (mario_t_hard_5 proved 4482 with nodes 1 and 2 on a cycle of their
  // own).
  private void subcircuit(IntVar[] v) {
    if (support.options.proof() == null) {
      support.pose(new Subcircuit(v));
      return;
    }
    IntVar[] position = new IntVar[v.length];
    for (Constraint c : Subcircuit.decomposition(store, v, position)) {
      support.pose(c);
    }
    for (IntVar p : position) {
      support.dictionary.addSearchVar(p);
    }
    support.pose(new Alldiff(v));
  }

  // jacop_subcircuit_cost(x, d, cost): a subcircuit of x numbered from 1 whose cost is
  // sum(i)(d[i, x[i]]), with d given row by row
  void gen_jacop_subcircuit_cost(SimpleNode node) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[][] costs = matrix(support.getIntArray((SimpleNode) node.jjtGetChild(1)), v.length);
    IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    checkForDuplicateVariables(v);
    subcircuit(v);
    addImpliedAlldistinct(v);
    if (support.options.proof() == null) {
      if (Arrays.asList(v).contains(cost)) {
        // SubcircuitCost needs a cost apart from the successors
        IntVar copy = new IntVar(store, cost.dom().cloneLight());
        support.pose(new XeqY(cost, copy));
        cost = copy;
      }
      support.pose(new SubcircuitCost(v, costs, cost));
      return;
    }
    // the cost as a sum of elements, which a proof states
    IntVar[] terms = new IntVar[v.length + 1];
    int[] weights = new int[v.length + 1];
    for (int i = 0; i < v.length; i++) {
      terms[i] =
          new IntVar(
              store,
              Arrays.stream(costs[i]).min().orElse(0),
              Arrays.stream(costs[i]).max().orElse(0));
      support.pose(new ElementInteger(v[i], costs[i], terms[i], 0));
      weights[i] = 1;
    }
    terms[v.length] = cost;
    weights[v.length] = -1;
    support.pose(new LinearInt(terms, weights, "==", 0));
  }

  // jacop_weighted_subcircuits(next, tour, d, tourCost, cost, offset)
  void gen_jacop_weighted_subcircuits(SimpleNode node) {
    IntVar[] next = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] tour = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int[][] costs = matrix(support.getIntArray((SimpleNode) node.jjtGetChild(2)), next.length);
    IntVar[] tourCost = support.getVarArray((SimpleNode) node.jjtGetChild(3));
    IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(4));
    int offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(5));
    if (tourCost.length == 0) {
      // no tour: every node is left out, next[i] points to itself and tour[i] = 0
      if (tour.length != next.length) {
        throw new IllegalArgumentException(
            "WeightedSubcircuits needs a tour and a cost row for each of the "
                + next.length
                + " nodes");
      }
      long sum = 0;
      for (int i = 0; i < next.length; i++) {
        if ((long) offset + i > IntDomain.MAX_INT) {
          throw Store.failException;
        }
        support.pose(new XeqC(next[i], offset + i));
        support.pose(new XeqC(tour[i], 0));
        sum += costs[i][i];
      }
      if (sum < IntDomain.MIN_INT || sum > IntDomain.MAX_INT) {
        throw Store.failException;
      }
      support.pose(new XeqC(cost, (int) sum));
      return;
    }
    checkForDuplicateVariables(next);
    // posted with the other all different constraints, which over wide domains take Alldiff: an
    // Alldistinct over a declared var int keeps arrays of 2^30 values and ran out of memory
    support.parameterListForAlldistincts.add(next);
    // tour, tourCost and cost may share variables (or equal constants) with each other and with
    // next; WeightedSubcircuits needs distinct variables, so repeated ones become equal copies
    Set<IntVar> seen = new HashSet<>(Arrays.asList(next));
    IntVar[] tourVars = distinctCopies(tour, seen);
    IntVar[] tourCostVars = distinctCopies(tourCost, seen);
    IntVar costVar = distinctCopies(new IntVar[] {cost}, seen)[0];
    support.pose(new WeightedSubcircuits(next, tourVars, costs, tourCostVars, costVar, offset));
  }

  private static int[][] matrix(int[] values, int n) {
    if (values == null || values.length != n * n) {
      throw new IllegalArgumentException("the cost matrix needs " + n + " x " + n + " values");
    }
    int[][] m = new int[n][n];
    for (int i = 0; i < n; i++) {
      System.arraycopy(values, i * n, m[i], 0, n);
    }
    return m;
  }

  /**
   * Adds the implied Alldistinct (GAC all-different) on the successors of a circuit or subcircuit
   * under ::domain, and by default when there are at least CIRCUIT_ALLDISTINCT_MIN_SIZE successors.
   * On the benchmarks it cut time by up to 2x from 30 nodes up, while below that it saved few
   * failures and cost up to 19% more time (vehicle routing, small TSP, circuit enumeration). Option
   * -b leaves it out.
   */
  private void addImpliedAlldistinct(IntVar[] v) {
    if (!support.options.getBoundConsistency()
        && (support.domainConsistency || v.length >= CIRCUIT_ALLDISTINCT_MIN_SIZE)) {
      support.addImpliedAlldistinct(v);
    }
  }

  /** Returns true if variable domains are considered sparse (density <= 0.5). */
  private static boolean isSparseDomains(IntVar[] v) {
    float q = 0;
    int n = 0;
    for (IntVar intVar : v) {
      if (!intVar.singleton()) {
        q += intVar.getSize() / (float) (intVar.max() - intVar.min() + 1);
        n++;
      }
    }
    return n > 0 && q / n <= 0.5;
  }

  /**
   * The largest number of values, from the system property {@code org.jacop.fz.alldiffDomainSize}
   * (64 by default), of an all_different over dense domains that gets domain consistency
   * (Alldistinct) instead of bounds consistency (Alldiff). Bounds consistency does not see the
   * holes that other constraints make, as in sudoku, where the domain-consistent one needs a tenth
   * of the failures; over small domains it costs little more.
   *
   * @return the number of values.
   */
  static int alldiffDomainSize() {
    return Integer.getInteger("org.jacop.fz.alldiffDomainSize", 64);
  }

  /**
   * Tells whether an all-different list reads as successors numbered from 1 where a node may point
   * to itself: every variable takes values in 1..n, its own index among them, and some variable can
   * point to another node.
   */
  static boolean successorList(IntVar[] v) {
    int n = v.length;
    if (n < 4) {
      return false;
    }
    boolean moves = false;
    int loops = 0;
    for (int i = 0; i < n; i++) {
      if (v[i].min() < 1 || v[i].max() > n) {
        return false;
      }
      if (v[i].domain.contains(i + 1)) {
        loops++;
      }
      moves |= !v[i].singleton();
    }
    return moves && loops >= n - 2;
  }

  void gen_jacop_alldiff(SimpleNode node) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));

    if (v.length == 0 || v.length == 1) {
      return;
    }
    if (v.length == 2) {
      support.pose(new XneqY(v[0], v[1]));
      return;
    }

    checkForDuplicateVariables(v);
    support.alldifferentLists.add(v);
    if (successorList(v)) {
      support.dictionary.addLnsSuccessors(v);
    }

    IntervalDomain dom = new IntervalDomain();
    for (IntVar vv : v) {
      dom = (IntervalDomain) dom.union(vv.dom());
    }
    // a large all_different over sparse domains (successor arrays) keeps domain consistency:
    // bounds consistency prunes nothing inside them
    boolean useAlldiff =
        v.length > 100 && !isSparseDomains(v)
            || (support.boundsConsistency || support.options.getBoundConsistency())
                && !isSparseDomains(v)
                && dom.getSize() > alldiffDomainSize();
    // over the limits, an all_different whose variables elements or tables channel keeps domain
    // consistency: those constraints make holes that bounds consistency does not see
    if (useAlldiff && support.alldiffChannels != null) {
      support.alldiffsChecked++;
      if (AlldiffChannels.domainConsistent(
          v, support.alldiffChannels, dom.getSize(), AlldiffChannels.rule())) {
        support.alldiffsChannelled++;
        useAlldiff = false;
      }
    }
    if (useAlldiff) {
      support.pose(new Alldiff(v));
    } else {
      support.parameterListForAlldistincts.add(v);
    }
  }

  void gen_jacop_softalldiff(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar s = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    int useDecomp = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    // 0 if false, 1 if true
    ViolationMeasure usedMeasure =
        useDecomp == 0 ? ViolationMeasure.VARIABLE_BASED : ViolationMeasure.DECOMPOSITION_BASED;
    SoftAlldifferent sa = new SoftAlldifferent(x, s, usedMeasure);
    support.poseDc(sa);
  }

  void gen_jacop_softgcc(SimpleNode node) {
    genSoftGcc(node, ViolationMeasure.VALUE_BASED);
  }

  void gen_jacop_softgcc_var(SimpleNode node) {
    genSoftGcc(node, ViolationMeasure.VARIABLE_BASED);
  }

  private void genSoftGcc(SimpleNode node, ViolationMeasure measure) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] values = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] hardCounters = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    IntVar[] soft_counters = support.getVarArray((SimpleNode) node.jjtGetChild(3));
    IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(4));

    SoftGCC sgcc = new SoftGCC(x, hardCounters, values, soft_counters, cost, measure);
    support.poseDc(sgcc);
  }

  void gen_jacop_alldistinct(SimpleNode node) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    // we do not not pose Alldistinct directly because of possible inconsistency with its
    // initialization; we collect all vectors and pose it at the end when all constraints are posed

    checkForDuplicateVariables(v);

    support.parameterListForAlldistincts.add(v);
    support.alldifferentLists.add(v);
  }

  void gen_jacop_same(SimpleNode node, boolean usedBy) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    if (support.options.proof() == null) {
      support.pose(usedBy ? new UsedBy(x, y) : new Same(x, y));
      return;
    }
    // --proof: the counts of every value, whose encodings the proof has
    if (!usedBy && x.length != y.length) {
      throw Store.failException;
    }
    poseCountsOfCommonValues(x, y, usedBy);
  }

  // every y takes the value of some x (and under same every x that of some y), so the values
  // counted are the common ones: y declared var int then counts only the values of x
  // a y without a value of x is not narrowed to an empty domain here, which would fail before
  // anything is posed and leave no proof: a posed In fails instead
  private void poseCountsOfCommonValues(IntVar[] x, IntVar[] y, boolean usedBy) {
    IntDomain xs = unionOf(x);
    for (IntVar v : y) {
      support.narrowOrPoseIn(v, xs);
    }
    IntDomain ys = unionOf(y).intersect(xs);
    if (ys.getSize() > SAME_PROOF_VALUES) {
      // both sides unbounded: a count per value cannot be stated
      support.pose(usedBy ? new UsedBy(x, y) : new Same(x, y));
      return;
    }
    TreeSet<Integer> values = new java.util.TreeSet<>();
    for (ValueEnumeration e = ys.valueEnumeration(); e.hasMoreElements(); ) {
      values.add(e.nextElement());
    }
    for (int value : values) {
      IntVar cx = new IntVar(store, 0, x.length);
      IntVar cy = new IntVar(store, 0, y.length);
      support.pose(new Count(x, cx, value));
      support.pose(new Count(y, cy, value));
      support.pose(usedBy ? new XgteqY(cx, cy) : new XeqY(cx, cy));
    }
    if (!usedBy) {
      IntDomain counted = setOf(values);
      for (IntVar v : x) {
        support.narrowOrPoseIn(v, counted);
      }
    }
  }

  private static IntDomain unionOf(IntVar[] vars) {
    IntDomain union = new IntervalDomain();
    for (IntVar v : vars) {
      union = union.union(v.dom());
    }
    return union;
  }

  private static IntDomain setOf(Set<Integer> values) {
    IntervalDomain d = new IntervalDomain();
    for (int v : values) {
      d.unionAdapt(v, v);
    }
    return d;
  }

  // the row and column sums are posted by the predicate; this adds the flow that links them
  void gen_jacop_symmetric_gcc(SimpleNode node) {
    IntVar[] flat = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int columns = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar[] rowCount = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    IntVar[] colCount = support.getVarArray((SimpleNode) node.jjtGetChild(3));
    if (flat.length > 0 && support.options.proof() == null) {
      support.pose(new SymmetricGCC(rows(flat, columns), rowCount, colCount));
    }
  }

  // the cardinalities of the rows and columns are posted by the predicate; this adds the flows
  void gen_jacop_cardinality_matrix(SimpleNode node) {
    IntVar[] flat = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int columns = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int[] values = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    IntVar[] rowCount = support.getVarArray((SimpleNode) node.jjtGetChild(3));
    IntVar[] colCount = support.getVarArray((SimpleNode) node.jjtGetChild(4));
    if (flat.length > 0 && values.length > 0 && support.options.proof() == null) {
      support.pose(
          new CardinalityMatrix(
              rows(flat, columns),
              values,
              rows(rowCount, values.length),
              rows(colCount, values.length)));
    }
  }

  // a row-major array as rows of the given length
  private static IntVar[][] rows(IntVar[] flat, int columns) {
    IntVar[][] result = new IntVar[columns == 0 ? 0 : flat.length / columns][];
    for (int r = 0; r < result.length; r++) {
      result[r] = Arrays.copyOfRange(flat, r * columns, r * columns + columns);
    }
    return result;
  }

  // the predicate posts the cost sum and, when the periods are bounded, a gcc for the capacity;
  // StockingCost adds the cost reasoning and fails when the produced orders exceed the capacity,
  // which is the only capacity check for periods without a finite lower bound
  void gen_jacop_stocking_cost(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] due = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] h = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
    int capacity = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(4));
    if (x.length > 0) {
      support.pose(new StockingCost(x, due, h, cost, capacity));
    }
  }

  void gen_jacop_alldifferent_except_0(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));

    // no duplicated variables allowed in this constraint and,
    // if present, they get value 0 (the only allowed to be duplicated)
    IntVar[] xs = new IntVar[x.length];
    HashSet<IntVar> varSet = new HashSet<>();
    for (int i = 0; i < x.length; i++) {
      if (varSet.contains(x[i])) {
        IntVar tmp = new IntVar(store, 0, 0);
        x[i].domain.in(store.level, x[i], 0, 0);
        support.pose(new XeqY(x[i], tmp));
        xs[i] = tmp;
      } else {
        xs[i] = x[i];
        varSet.add(x[i]);
      }
    }

    support.pose(new AlldifferentExceptZero(xs));
  }

  void gen_jacop_alldifferent_except(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntDomain s = support.getSetLiteral(node, 1);

    // no duplicated variables allowed in this constraint and,
    // if present, they get value 0 (the only allowed to be duplicated)
    IntVar[] xs = new IntVar[x.length];
    HashSet<IntVar> varSet = new HashSet<>();
    for (int i = 0; i < x.length; i++) {
      if (varSet.contains(x[i])) {
        IntVar tmp = new IntVar(store, IntDomain.MIN_INT, IntDomain.MAX_INT);
        tmp.domain.in(store.level, tmp, s);
        support.pose(new XeqY(x[i], tmp));
        xs[i] = tmp;
      } else {
        xs[i] = x[i];
        varSet.add(x[i]);
      }
    }

    support.pose(new AlldifferentExcept(xs, s));
  }

  /**
   * Posts all_different on optional variables: x holds the values and occurs whether each variable
   * is present. A present variable keeps its value and an absent one takes a value below every
   * domain, which AlldifferentExcept leaves out.
   */
  void gen_jacop_alldifferent_opt(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] occurs = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    // the value of an absent variable: below or above every domain if the range allows it,
    // otherwise a value no domain holds; without such a value the pairs are posted one by one
    long min = IntDomain.MAX_INT;
    long max = IntDomain.MIN_INT;
    for (IntVar v : x) {
      min = Math.min(min, v.min());
      max = Math.max(max, v.max());
    }
    int dummy;
    if (min - 1 >= IntDomain.MIN_INT) {
      dummy = (int) (min - 1);
    } else if (max + 1 <= IntDomain.MAX_INT) {
      dummy = (int) (max + 1);
    } else {
      IntDomain union = new IntervalDomain();
      for (IntVar v : x) {
        union.unionAdapt(v.dom());
      }
      IntDomain free = new IntervalDomain(IntDomain.MIN_INT, IntDomain.MAX_INT).subtract(union);
      if (free.isEmpty()) {
        for (int i = 0; i < x.length; i++) {
          for (int j = i + 1; j < x.length; j++) {
            support.pose(
                new Or(
                    new PrimitiveConstraint[] {
                      new XeqC(occurs[i], 0), new XeqC(occurs[j], 0), new XneqY(x[i], x[j])
                    }));
          }
        }
        return;
      }
      dummy = free.min();
    }

    ArrayList<IntVar> values = new ArrayList<>();
    Set<IntVar> seen = new HashSet<>();
    for (int i = 0; i < x.length; i++) {
      if (occurs[i].singleton(0)) {
        continue;
      }
      IntVar xi = x[i];
      if (seen.contains(xi)) {
        IntVar copy = new IntVar(store, xi.dom().cloneLight());
        support.pose(new XeqY(xi, copy));
        xi = copy;
      }
      seen.add(x[i]);
      if (occurs[i].singleton(1)) {
        values.add(xi);
      } else {
        IntDomain dom = new IntervalDomain();
        dom.unionAdapt(xi.dom());
        dom.unionAdapt(dummy, dummy);
        IntVar y = new IntVar(store, dom);
        support.pose(new IfThenElse(new XeqC(occurs[i], 1), new XeqY(xi, y), new XeqC(y, dummy)));
        values.add(y);
      }
    }
    if (values.size() > 1) {
      support.pose(new AlldifferentExcept(values, new IntervalDomain(dummy, dummy)));
    }
  }

  void gen_jacop_among_var(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] s = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar v = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    IntVar[] rest = notAmong(x, s);
    if (rest.length < x.length && support.options.proof() == null) {
      v = countBeyond(v, x.length - rest.length, rest.length);
      x = rest;
      if (x.length == 0) {
        return;
      }
    }
    if (countWithRepeats(x, v, (list, n) -> delayAmongVar(list, s, n))) {
      return;
    }
    delayAmongVar(x, s, v);
  }

  // AmongVar(x, s, v) posted with the other delayed constraints
  private void delayAmongVar(IntVar[] x, IntVar[] s, IntVar v) {
    // we do not not pose AmongVar directly because of possible inconsistency with its
    // initialization; we collect all constraints and pose them at the end when all other
    // constraints are posed

    // AmongVar must not have the same variable twice; repeated variables or constants (that
    // share one variable) are replaced by copies
    Set<IntVar> seen = new HashSet<>();
    IntVar[] xx = distinctCopies(x, seen);
    IntVar[] ss = distinctCopies(s, seen);
    IntVar vv = distinctCopies(new IntVar[] {v}, seen)[0];

    support.delayedConstraints.add(new AmongVar(xx, ss, vv));
  }

  // the variables of x that are no variable of s: a position of x that holds a variable of s is
  // always among s, and AmongVar, which gets a copy of it, counted it only once both were fixed
  private static IntVar[] notAmong(IntVar[] x, IntVar[] s) {
    Set<IntVar> values = Collections.newSetFromMap(new IdentityHashMap<>());
    values.addAll(Arrays.asList(s));
    return Arrays.stream(x).filter(xi -> !values.contains(xi)).toArray(IntVar[]::new);
  }

  // the count of the other positions, n - always over 0..others; n itself when there are none
  private IntVar countBeyond(IntVar n, int always, int others) {
    if (others == 0) {
      n.domain.inValue(store.level, n, always);
      return n;
    }
    IntVar rest = new IntVar(store, 0, others);
    support.pose(new XplusCeqZ(rest, always, n));
    return rest;
  }

  void gen_jacop_among(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntDomain s = support.getSetLiteral(node, 1);
    IntVar v = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    countOutOfRange((ASTScalarFlatExpr) node.jjtGetChild(2), x.length);
    // Among must not have the same variable twice; repeated variables or constants (that
    // share one variable) are replaced by copies
    Set<IntVar> seen = new HashSet<>();
    IntVar[] xx = distinctCopies(x, seen);
    IntVar vv = distinctCopies(new IntVar[] {v}, seen)[0];

    if (zeroOneCount(x, s.contains(0), s.contains(1), v)) {
      return;
    }

    // interval by interval: value by value took 15 s for 0..1000000000
    IntervalDomain setImpl = new IntervalDomain();
    for (int i = 0; i < s.noIntervals(); i++) {
      setImpl.unionAdapt(new IntervalDomain(s.leftElement(i), s.rightElement(i)));
    }

    support.pose(new Among(xx, setImpl, vv));
  }

  /**
   * Counts over 0/1 variables as a sum: n = sum(x) when the ones are counted, n = |x| - sum(x) when
   * the zeros are. Among and Count propagate the same bounds, but the linear relaxation reads only
   * linear constraints, and the counts are the rows of set partitioning and covering models (XCSP3
   * BusScheduling: among(x, {1}) = 1 over 3,829 Booleans, minimize sum(x)), where the root LP is
   * what proves the optimum. Lists with a variable twice, or with the count among them, keep the
   * counting propagators.
   *
   * @param x the variables
   * @param zero whether value 0 is counted
   * @param one whether value 1 is counted
   * @param n the count
   * @return false, posting nothing, when some variable is not 0/1
   */
  private boolean zeroOneCount(IntVar[] x, boolean zero, boolean one, IntVar n) {
    if (x.length < 2 || "false".equalsIgnoreCase(System.getProperty("org.jacop.fz.zeroOneCount"))) {
      return false;
    }
    Set<IntVar> distinct = new HashSet<>();
    for (IntVar xi : x) {
      if (xi.min() < 0 || xi.max() > 1 || xi == n || !distinct.add(xi)) {
        return false;
      }
    }
    if (zero == one) {
      int c = zero ? x.length : 0;
      n.domain.inValue(store.level, n, c);
      return true;
    }
    if (one) {
      support.pose(new SumBool(x, "==", n));
    } else {
      // the zeros: sum(x) + n = |x|
      IntVar[] vars = Arrays.copyOf(x, x.length + 1);
      vars[x.length] = n;
      int[] w = new int[vars.length];
      Arrays.fill(w, 1);
      support.pose(new LinearInt(vars, w, "==", x.length));
    }
    return true;
  }

  void gen_jacop_gcc(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] c = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int indexMin = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));

    // c[i] counts value indexMin + i, and x takes only counted values
    int[] cover = new int[c.length];
    for (int i = 0; i < c.length; i++) {
      cover[i] = indexMin + i;
    }
    proveClosedGccFailure(x, cover, c);
    poseClosedGcc(x, cover, c);
    if (domainConsistent()) {
      poseCountValues(x, cover, c, true);
    }
  }

  void gen_jacop_global_cardinality_closed(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] cover = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] counter = support.getVarArray((SimpleNode) node.jjtGetChild(2));

    proveClosedGccFailure(x, cover, counter);
    poseClosedGcc(x, cover, counter);
    if (domainConsistent()) {
      poseCountValues(x, cover, counter, true);
    }
  }

  void gen_jacop_global_cardinality_low_up_closed(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] cover = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] low = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int[] up = support.getIntArray((SimpleNode) node.jjtGetChild(3));

    IntVar[] counter = new IntVar[cover.length];
    for (int i = 0; i < cover.length; i++) {
      // a count is in 0..n, whatever bounds beyond JaCoP's range the model gives
      int min = Math.max(0, low[i]);
      int max = Math.min(x.length, up[i]);
      counter[i] = counter(i, min, max, x.length);
    }

    proveClosedGccFailure(x, cover, counter);
    poseClosedGcc(x, cover, counter);

    if (domainConsistent()) {
      poseGlobalCardinality(x, cover, low, up);
    }
  }

  // the counter of cover value i within min..max; with no count there (min > max) the model fails,
  // under --proof by a posed In over a counter in 0..n, which the proof derives
  private IntVar counter(int i, int min, int max, int n) {
    if (min <= max) {
      return new IntVar(store, store.freshVariableId("counter" + i), min, max);
    }
    if (support.options.proof() == null) {
      throw Store.failException;
    }
    IntVar c = new IntVar(store, store.freshVariableId("counter" + i), 0, n);
    support.pose(new In(c, new IntervalDomain()));
    return c;
  }

  /*
   * Under --proof, the failures poseClosedGcc would get by emptying a domain before anything is
   * posed, which leave no proof, come from a posed In, which the proof derives: an x with no cover
   * value, and a counter without 0 of a cover value no x can take (every counter when x is empty).
   */
  private void proveClosedGccFailure(IntVar[] x, int[] cover, IntVar[] counter) {
    if (support.options.proof() == null) {
      return;
    }
    IntervalDomain coverDomain = new IntervalDomain();
    for (int v : cover) {
      coverDomain.unionAdapt(v, v);
    }
    IntDomain union = new IntervalDomain();
    for (IntVar v : x) {
      support.narrowOrPoseIn(v, coverDomain);
      union = union.union(v.dom());
    }
    for (int i = 0; i < cover.length; i++) {
      if (!union.contains(cover[i]) && !counter[i].domain.contains(0)) {
        support.pose(new In(counter[i], new IntervalDomain(0, 0)));
      }
    }
  }

  /** Whether the constraint asks for domain consistency, with ::domain. */
  private boolean domainConsistent() {
    return support.domainConsistency && !support.options.getBoundConsistency();
  }

  /**
   * Poses the domain consistent GlobalCardinality with fixed bounds; a repeated value is counted
   * once within the intersection of its bounds.
   */
  private void poseGlobalCardinality(IntVar[] x, int[] values, int[] lb, int[] ub) {
    if (lb.length != values.length || ub.length != values.length) {
      throw new IllegalArgumentException(
          "global cardinality needs one lower and one upper bound for each value");
    }
    Map<Integer, int[]> bounds = new LinkedHashMap<>();
    for (int i = 0; i < values.length; i++) {
      int[] b = bounds.putIfAbsent(values[i], new int[] {lb[i], ub[i]});
      if (b != null) {
        b[0] = Math.max(b[0], lb[i]);
        b[1] = Math.min(b[1], ub[i]);
      }
    }
    support.pose(
        new GlobalCardinality(
            x,
            bounds.keySet().stream().mapToInt(Integer::intValue).toArray(),
            bounds.values().stream().mapToInt(b -> b[0]).toArray(),
            bounds.values().stream().mapToInt(b -> b[1]).toArray()));
  }

  /**
   * Posts GCC over x restricted to the cover values, where counter[i] counts the occurrences of
   * cover[i]. The cover may be unsorted, may repeat values and may contain values no variable can
   * take, and x may repeat variables. GCC itself needs distinct non-singleton variables and one
   * counter for each value of the union of the variable domains, in increasing order of values.
   */
  private void poseClosedGcc(IntVar[] x, int[] cover, IntVar[] counter) {
    IntervalDomain coverDomain = new IntervalDomain();
    for (int v : cover) {
      coverDomain.unionAdapt(v, v);
    }
    for (IntVar v : x) {
      v.domain.in(store.level, v, coverDomain);
    }

    IntVar[] xs = new IntVar[x.length];
    Set<IntVar> seen = new HashSet<>();
    for (int i = 0; i < x.length; i++) {
      if (!x[i].singleton() && !seen.add(x[i])) {
        xs[i] = new IntVar(store, x[i].dom().cloneLight());
        support.pose(new XeqY(x[i], xs[i]));
      } else {
        xs[i] = x[i];
      }
    }

    // a repeated cover value is counted once and its counters are made equal
    Map<Integer, IntVar> counterOf = new HashMap<>();
    for (int i = 0; i < cover.length; i++) {
      IntVar first = counterOf.putIfAbsent(cover[i], counter[i]);
      if (first != null && first != counter[i]) {
        support.pose(new XeqY(first, counter[i]));
      }
    }

    support.binPackingCardinality.addCounters(x, counterOf);

    // a counter of a value no variable can take is zero; it may also be one of the variables, so
    // the union is recomputed until no counter is fixed any more
    IntDomain union;
    boolean changed;
    do {
      union = new IntervalDomain();
      for (IntVar v : xs) {
        union.unionAdapt(v.dom());
      }
      changed = false;
      for (Map.Entry<Integer, IntVar> e : counterOf.entrySet()) {
        IntVar zero = e.getValue();
        if (!union.contains(e.getKey()) && !zero.singleton(0)) {
          zero.domain.inValue(store.level, zero, 0);
          changed = true;
        }
      }
    } while (changed);
    if (xs.length == 0) {
      return;
    }

    IntVar[] gccCounter = new IntVar[union.getSize()];
    int k = 0;
    for (ValueEnumeration e = union.valueEnumeration(); e.hasMoreElements(); ) {
      gccCounter[k++] = counterOf.get(e.nextElement());
    }
    if (support.options.proof() != null) {
      CardinalityDetector.separateCounters(support, xs, gccCounter);
    }
    support.pose(new GCC(xs, gccCounter));
  }

  void gen_jacop_diff2(SimpleNode node) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));

    IntVar[][] r = new IntVar[v.length / 4][4];
    for (int i = 0; i < r.length; i++) {
      System.arraycopy(v, 4 * i, r[i], 0, 4);
    }

    support.pose(
        support.options.proof() != null
            ? new Nooverlap(r, false).pairwiseOnly()
            : new Diffn(r, false));
  }

  void gen_jacop_diff2_strict(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] lx = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    IntVar[] ly = support.getVarArray((SimpleNode) node.jjtGetChild(3));

    if (diffnFixedAxis(x, y, lx, ly) || diffnFixedAxis(y, x, ly, lx)) {
      return;
    }
    support.pose(diffn(x, y, lx, ly, true));
    diffnProjections.add(new IntVar[][] {x, y, lx, ly});
  }

  /**
   * How a strict diffn with one axis fixed (origins and lengths) is posted, from {@code
   * org.jacop.fz.diffnFixedAxis}: {@code off} keeps the Diffn global; {@code pairs} posts, for each
   * two rectangles that overlap along the fixed axis, the disjunction that they are apart along the
   * other ({@code o_i + l_i <= o_j \/ o_j + l_j <= o_i}, as MiniZinc's decomposition does); {@code
   * unary} posts a unary resource over the other axis for each maximal set of rectangles that
   * overlap along the fixed axis (the maximal cliques of an interval graph, Gilmore and Hoffman, "A
   * characterization of comparability graphs and of interval graphs", Canadian Journal of
   * Mathematics 16, 1964), the default; {@code both} posts both. Rectangles of length 0 along
   * either axis are kept apart pairwise, as a unary resource lets them sit inside another task.
   *
   * @return the mode
   */
  private static String diffnFixedAxisMode() {
    return System.getProperty("org.jacop.fz.diffnFixedAxis", "unary");
  }

  /**
   * Posts a strict diffn whose rectangles are fixed along one axis ({@code fo}, {@code fl}) as
   * constraints along the other ({@code o}, {@code l}), see {@link #diffnFixedAxisMode()}. Once the
   * fixed axis is known, rectangles that do not overlap along it never meet, and the others are
   * exactly the pairs of tasks of a disjunctive scheduling problem along the other axis. Under lazy
   * clause generation the failures of Diffn are explained by the bounds of all rectangles, while
   * each pair or unary resource explains its own. On the 15 accap instances of the MiniZinc
   * Challenge (2019, 2022, 2024), 300 s, unary resources give better objectives with default search
   * on 10 and worse on 3, and free search proves 11 instead of 9 in 1,449 s instead of 2,443 s.
   *
   * @return false when the constraint is not of this kind or the mode is off (nothing posted)
   */
  private boolean diffnFixedAxis(IntVar[] fo, IntVar[] o, IntVar[] fl, IntVar[] l) {
    String mode = diffnFixedAxisMode();
    boolean pairs = "pairs".equals(mode) || "both".equals(mode);
    boolean unary = "unary".equals(mode) || "both".equals(mode);
    if (!pairs && !unary || support.options.proof() != null) {
      return false;
    }
    if (fo.length < 2
        || !allVarGround(fo)
        || !allVarGround(fl)
        || negativeMin(fl)
        || negativeMin(l)) {
      return false;
    }
    int n = fo.length;
    for (int i = 0; i < n; i++) {
      for (int j = i + 1; j < n; j++) {
        long si = fo[i].value();
        long sj = fo[j].value();
        // a unary resource lets a task of length 0 sit inside another, a strict diffn does not
        if (si < sj + fl[j].value()
            && sj < si + fl[i].value()
            && (pairs || !inCliques(fl[i], l[i]) || !inCliques(fl[j], l[j]))) {
          poseApart(o[i], l[i], o[j], l[j]);
        }
      }
    }
    if (unary) {
      poseFixedAxisCliques(fo, o, fl, l);
    }
    return true;
  }

  // the rectangles the unary resources of poseFixedAxisCliques cover: positive lengths on both axes
  private static boolean inCliques(IntVar fixedLength, IntVar length) {
    return fixedLength.value() > 0 && length.min() > 0;
  }

  // o1 + l1 <= o2 \/ o2 + l2 <= o1, with one Boolean choosing the side
  private void poseApart(IntVar o1, IntVar l1, IntVar o2, IntVar l2) {
    IntVar before = new IntVar(support.store, 0, 1);
    IntVar after = new IntVar(support.store, 0, 1);
    support.pose(new XplusYeqC(before, after, 1));
    support.pose(new Implies(before, precedes(o1, l1, o2)));
    support.pose(new Implies(after, precedes(o2, l2, o1)));
  }

  private static PrimitiveConstraint precedes(IntVar o1, IntVar l1, IntVar o2) {
    return l1.singleton() ? new XplusClteqZ(o1, l1.value(), o2) : new XplusYlteqZ(o1, l1, o2);
  }

  // a unary resource over the free axis for each maximal set of positive-length intervals of the
  // fixed axis sharing a point (the sets open just before an interval ends), over the rectangles
  // with positive lengths on both axes; diffnFixedAxis keeps the others apart pairwise
  private void poseFixedAxisCliques(IntVar[] fo, IntVar[] o, IntVar[] fl, IntVar[] l) {
    int n = fo.length;
    List<long[]> events = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      if (inCliques(fl[i], l[i])) {
        events.add(new long[] {fo[i].value(), 1, i});
        events.add(new long[] {(long) fo[i].value() + fl[i].value(), 0, i});
      }
    }
    // at equal points ends come first: [a, b) and [b, c) do not overlap
    events.sort((a, b) -> a[0] != b[0] ? Long.compare(a[0], b[0]) : Long.compare(a[1], b[1]));
    TreeSet<Integer> open = new TreeSet<>();
    boolean grown = false;
    IntVar one = support.dictionary.getConstant(1);
    for (long[] e : events) {
      int i = (int) e[2];
      if (e[1] == 1) {
        open.add(i);
        grown = true;
        continue;
      }
      if (grown && open.size() > 1) {
        IntVar[] s = new IntVar[open.size()];
        IntVar[] d = new IntVar[open.size()];
        IntVar[] r = new IntVar[open.size()];
        int k = 0;
        for (int t : open) {
          s[k] = o[t];
          d[k] = l[t];
          r[k++] = one;
        }
        support.delayedConstraints.add(new CumulativeUnary(s, d, r, one, true));
      }
      grown = false;
      open.remove(i);
    }
  }

  // under --proof the pairwise rule alone, which unit propagation over its encoding reaches; the
  // profile and area rules of Diffn it does not
  private Constraint diffn(IntVar[] x, IntVar[] y, IntVar[] lx, IntVar[] ly, boolean strict) {
    if (support.options.proof() != null) {
      return new Nooverlap(x, y, lx, ly, strict).pairwiseOnly();
    }
    return Diffn.builder().origin1(x).origin2(y).length1(lx).length2(ly).strict(strict).build();
  }

  void gen_jacop_list_diff2(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] lx = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    IntVar[] ly = support.getVarArray((SimpleNode) node.jjtGetChild(3));

    support.pose(diffn(x, y, lx, ly, false));
    diffnProjections.add(new IntVar[][] {x, y, lx, ly});
  }

  /**
   * Whether diffn also gets a cumulative per axis, from the system property {@code
   * fz_diffn_cumulative} (true by default).
   *
   * @return true if the projections are posted.
   */
  static boolean diffnCumulativeEnabled() {
    return Boolean.parseBoolean(System.getProperty("fz_diffn_cumulative", "true"));
  }

  /**
   * Poses, for each two-dimensional diffn, a cumulative per axis: the rectangles crossing a line
   * across one axis are disjoint along the other, so their lengths along it fit in the span of all
   * rectangles along it. A projection is skipped when the model already has a cumulative over the
   * same tasks and heights, as rectangle packing models often do, or when the rectangles are fixed
   * along the other axis and do not all cross one line along it. Called after the whole model is
   * read, before the delayed constraints are imposed.
   */
  void poseDiffnProjections() {
    if (!diffnCumulativeEnabled()) {
      return;
    }
    for (IntVar[][] d : diffnProjections) {
      IntVar[] x = d[0];
      IntVar[] y = d[1];
      IntVar[] lx = d[2];
      IntVar[] ly = d[3];
      if (x.length < 2 || negativeMin(lx) || negativeMin(ly)) {
        continue;
      }
      // with the other axis fixed, rectangles apart along it never meet and diffn knows it; the
      // projection then only adds cost (accap), unless all of them cross one line (filters)
      // the projections are redundant: local search does not evaluate them
      if (!fixedApart(y, ly)
          && !cumulativeTasks.contains(taskKey(x, lx, ly))
          && spanFitsInt(y, ly)) {
        support.implied(() -> poseCumulative(x, lx, ly, span(y, ly)));
      }
      if (!fixedApart(x, lx)
          && !cumulativeTasks.contains(taskKey(y, ly, lx))
          && spanFitsInt(x, lx)) {
        support.implied(() -> poseCumulative(y, ly, lx, span(x, lx)));
      }
    }
    diffnProjections.clear();
  }

  // whether all intervals [o, o + l) are fixed and not all of them share a point
  private boolean fixedApart(IntVar[] o, IntVar[] l) {
    if (!allVarGround(o) || !allVarGround(l)) {
      return false;
    }
    long lastStart = Long.MIN_VALUE;
    long firstEnd = Long.MAX_VALUE;
    for (int i = 0; i < o.length; i++) {
      lastStart = Math.max(lastStart, o[i].value());
      firstEnd = Math.min(firstEnd, (long) o[i].value() + l[i].value());
    }
    return lastStart >= firstEnd;
  }

  private static boolean negativeMin(IntVar[] v) {
    for (IntVar e : v) {
      if (e.min() < 0) {
        return true;
      }
    }
    return false;
  }

  // the identity of the tasks of a cumulative: its starts, durations and resource uses
  private static List<IntVar> taskKey(IntVar[] s, IntVar[] d, IntVar[] r) {
    List<IntVar> key = new ArrayList<>(3 * s.length);
    key.addAll(Arrays.asList(s));
    key.addAll(Arrays.asList(d));
    key.addAll(Arrays.asList(r));
    return key;
  }

  /** A variable equal to max(o[i] + l[i]) - min(o[i]), the span of the intervals along one axis. */
  // first + span = last adds bounds in int, up to twice the distance from the lowest origin to the
  // highest end
  private static boolean spanFitsInt(IntVar[] o, IntVar[] l) {
    long low = Long.MAX_VALUE;
    long high = Long.MIN_VALUE;
    for (int i = 0; i < o.length; i++) {
      low = Math.min(low, o[i].min());
      high = Math.max(high, (long) o[i].max() + l[i].max());
    }
    return 2 * (high - low) <= Integer.MAX_VALUE;
  }

  private IntVar span(IntVar[] o, IntVar[] l) {
    Store localStore = support.store;
    IntVar[] end = new IntVar[o.length];
    int low = IntDomain.MAX_INT;
    int high = IntDomain.MIN_INT;
    for (int i = 0; i < o.length; i++) {
      low = Math.min(low, o[i].min());
      high = Math.max(high, o[i].max() + l[i].max());
      if (l[i].singleton(0)) {
        end[i] = o[i];
      } else {
        end[i] = new IntVar(localStore, o[i].min() + l[i].min(), o[i].max() + l[i].max());
        support.pose(new XplusYeqZ(o[i], l[i], end[i]));
      }
    }
    IntVar first = new IntVar(localStore, low, high);
    IntVar last = new IntVar(localStore, low, high);
    IntVar span = new IntVar(localStore, 0, Math.max(0, high - low));
    support.pose(new Min(o, first));
    support.pose(new Max(end, last));
    support.pose(new XplusYeqZ(first, span, last));
    return span;
  }

  void gen_jacop_diffn_k(SimpleNode node) {
    IntVar[] posn = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] size = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int k = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    boolean strict = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3)) != 0;
    if (posn.length == 0) {
      // no boxes (of no dimensions when k = 0): nothing overlaps
      return;
    }

    int n = posn.length / k;
    IntVar[][] origin = new IntVar[n][k];
    IntVar[][] length = new IntVar[n][k];
    for (int i = 0; i < n; i++) {
      System.arraycopy(posn, k * i, origin[i], 0, k);
      System.arraycopy(size, k * i, length[i], 0, k);
    }

    DiffnK c = new DiffnK(origin, length, strict);
    c.doProjection(Boolean.parseBoolean(System.getProperty("fz_diffnk_projection", FALSE)));
    c.doSlices(Boolean.parseBoolean(System.getProperty("fz_diffnk_slices", FALSE)));
    support.pose(c);
    if (!strict) {
      support.nonStrictDiffnK.add(c);
    }
  }

  void gen_jacop_count(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int y = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    countOutOfRange((ASTScalarFlatExpr) node.jjtGetChild(2), x.length);
    if (c.singleton(0)) {
      for (IntVar v : x) {
        v.domain.inComplement(store.level, v, y);
      }
      return;
    } else if (c.singleton(x.length)) {
      for (IntVar v : x) {
        v.domain.inValue(store.level, v, y);
      }
      return;
    }

    if ((y == 0 || y == 1) && zeroOneCount(x, y == 0, y == 1, c)) {
      return;
    }
    if (countWithRepeats(x, c, (list, n) -> poseCount(list, n, y))) {
      return;
    }

    ArrayList<IntVar> xs = new ArrayList<>();
    for (IntVar v : x) {
      if (v.domain.contains(y)) { // y >= v.min() && y <= v.max())
        xs.add(v);
      }
    }
    if (xs.isEmpty()) {
      c.domain.inValue(store.level, c, 0);
    } else {
      counts
          .computeIfAbsent(List.of(x), k -> new ArrayList<>())
          .add(new PendingCount(y, c, xs, support.constraintPriority));
    }
  }

  /** A jacop_count constraint waiting for {@link #poseCounts()}. */
  private record PendingCount(int value, IntVar counter, List<IntVar> list, int priority) {}

  /** The jacop_count constraints of the model, by the list they count over. */
  private final Map<List<IntVar>, List<PendingCount>> counts = new LinkedHashMap<>();

  /**
   * Poses the jacop_count constraints collected by gen_jacop_count. The counts of different values
   * over the same list become one CountValues, as in magicseq with its n counts over one list: one
   * propagator scans the list once for all values, where n Count constraints are each queued on
   * every change of a list variable and each scan the list.
   */
  void poseCounts() {
    int priority = support.constraintPriority;
    for (Map.Entry<List<IntVar>, List<PendingCount>> e : counts.entrySet()) {
      List<PendingCount> group = e.getValue();
      if (group.size() == 1) {
        PendingCount pc = group.get(0);
        support.constraintPriority = pc.priority();
        IntVar c = pc.counter();
        if (c.singleton()) {
          support.poseCount(pc.list(), pc.value(), null, c.value(), c.value());
        } else {
          support.poseCount(pc.list(), pc.value(), c, 0, 0);
        }
      } else {
        support.constraintPriority = -1;
        int[] values = new int[group.size()];
        IntVar[] counters = new IntVar[group.size()];
        for (int i = 0; i < values.length; i++) {
          values[i] = group.get(i).value();
          counters[i] = group.get(i).counter();
        }
        poseCountValues(e.getKey().toArray(new IntVar[0]), values, counters, false);
      }
    }
    support.constraintPriority = priority;
    counts.clear();
  }

  void gen_jacop_count_reif(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int y = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));

    IntVar counted = countedWithRepeats(x, (list, n) -> poseCount(list, n, y));
    if (counted != null) {
      support.pose(new Reified(new XeqY(counted, c), b));
      return;
    }
    support.pose(new Reified(new Count(x, c, y), b));
  }

  void gen_count_eq_imp(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));

    IntVar counted =
        y.singleton()
            ? countedWithRepeats(x, (list, n) -> poseCount(list, n, y.value()))
            : countedVarWithRepeats(x, y);
    if (counted != null) {
      // as gen_jacop_count_reif: Implies took the repeated variable at each position apart
      support.pose(new Implies(b, new XeqY(counted, c)));
      return;
    }
    if (y.singleton()) {
      support.pose(new Implies(b, new Count(x, c, y.value())));
    } else {
      support.pose(new Implies(b, new CountVar(x, c, y)));
    }
  }

  void gen_jacop_count_bounds(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int value = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int lb = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int ub = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));

    support.pose(new CountBounds(x, value, lb, ub));
  }

  void gen_jacop_count_values(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] values = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] counters = support.getVarArray((SimpleNode) node.jjtGetChild(2));

    poseCountValues(x, values, counters, domainConsistent());
  }

  /**
   * Poses CountValues, or CountValuesBounds when every counter is fixed, or the domain consistent
   * GlobalCardinality when domain is true. A repeated value is counted once and its counters are
   * made equal.
   */
  private void poseCountValues(IntVar[] x, int[] values, IntVar[] counters, boolean domain) {
    Map<Integer, Integer> firstPosition = new LinkedHashMap<>();
    for (int i = 0; i < values.length; i++) {
      Integer first = firstPosition.putIfAbsent(values[i], i);
      if (first != null && counters[first] != counters[i]) {
        support.pose(new XeqY(counters[first], counters[i]));
      }
    }
    if (firstPosition.size() < values.length) {
      int[] positions = firstPosition.values().stream().mapToInt(Integer::intValue).toArray();
      int[] uniqueValues = new int[positions.length];
      IntVar[] uniqueCounters = new IntVar[positions.length];
      for (int i = 0; i < positions.length; i++) {
        uniqueValues[i] = values[positions[i]];
        uniqueCounters[i] = counters[positions[i]];
      }
      values = uniqueValues;
      counters = uniqueCounters;
    }

    if (domain) {
      support.pose(new GlobalCardinality(x, values, counters));
    } else if (allVarGround(counters)) {
      int[] lb = new int[counters.length];
      int[] ub = new int[counters.length];
      for (int i = 0; i < counters.length; i++) {
        lb[i] = counters[i].min();
        ub[i] = counters[i].max();
      }
      support.pose(new CountValuesBounds(x, lb, ub, values));
    } else if (!support.poseCountValuesSplit(x, counters, values)) {
      support.pose(new CountValues(x, counters, values));
    }
  }

  void gen_jacop_count_values_bounds(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] values = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] lb = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int[] ub = support.getIntArray((SimpleNode) node.jjtGetChild(3));

    // a repeated cover value is counted once within the intersection of its bounds
    Map<Integer, int[]> bounds = new LinkedHashMap<>();
    for (int i = 0; i < values.length; i++) {
      int[] b = bounds.putIfAbsent(values[i], new int[] {lb[i], ub[i]});
      if (b != null) {
        b[0] = Math.max(b[0], lb[i]);
        b[1] = Math.min(b[1], ub[i]);
      }
    }
    if (bounds.size() < values.length) {
      values = bounds.keySet().stream().mapToInt(Integer::intValue).toArray();
      lb = bounds.values().stream().mapToInt(b -> b[0]).toArray();
      ub = bounds.values().stream().mapToInt(b -> b[1]).toArray();
    }

    int n = x.length;
    long z = Arrays.stream(lb).filter(v -> v == 0).count();
    long m = Arrays.stream(ub).filter(v -> v == n).count();
    // " + n);

    // skip constraint since lb is 0 and ub is the length of the
    // list => does not constraint anything
    if (m == ub.length && z == lb.length) {
      if (support.options.debug()) {
        String s = "% SKIPPED " + new CountValuesBounds(x, lb, ub, values);
        FzConsole.println(s.replace("\n", "\n% "));
      }
      return;
    }

    support.binPackingCardinality.addBounds(x, bounds);
    if (domainConsistent()) {
      poseGlobalCardinality(x, values, lb, ub);
    } else {
      support.pose(new CountValuesBounds(x, lb, ub, values));
    }
  }

  void gen_jacop_count_var(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    countOutOfRange((ASTScalarFlatExpr) node.jjtGetChild(2), x.length);
    if (c.singleton(0)) {
      for (IntVar v : x) {
        support.pose(new XneqY(v, y));
      }
      return;
    } else if (c.singleton(x.length)) {
      for (IntVar v : x) {
        support.pose(new XeqY(v, y));
      }
      return;
    }
    if (countWithRepeats(x, c, (list, n) -> poseCountVar(list, n, y))) {
      return;
    }

    ArrayList<IntVar> xs = new ArrayList<>();
    for (IntVar v : x) {
      if (v.domain.isIntersecting(y.domain)) {
        xs.add(v);
      }
    }
    if (xs.isEmpty()) {
      c.domain.inValue(store.level, c, 0);
    } else if (y.singleton()) {
      support.pose(new Count(xs, c, y.value()));
    } else {
      support.pose(new CountVar(xs, c, y));
    }
  }

  void gen_jacop_count_var_reif(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));

    IntVar counted = countedVarWithRepeats(x, y);
    if (counted != null) {
      support.pose(new Reified(new XeqY(counted, c), b));
      return;
    }
    support.pose(new Reified(new CountVar(x, c, y), b));
  }

  /** Poses count(x, y) + k {@literal <=} c (count_geq, count_gt with a variable value or count). */
  void gen_jacop_count_var_le(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    int k = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));

    support.pose(new XplusClteqZ(countOf(x, y), k, c));
  }

  /** Poses count(x, y) {@literal >=} c + k (count_leq, count_lt with a variable value or count). */
  void gen_jacop_count_var_ge(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    int k = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));

    support.pose(new XplusClteqZ(c, k, countOf(x, y)));
  }

  /** Returns a variable equal to the number of variables of x equal to y. */
  private IntVar countOf(IntVar[] x, IntVar y) {
    ArrayList<IntVar> xs = new ArrayList<>();
    for (IntVar v : x) {
      if (v.domain.isIntersecting(y.domain)) {
        xs.add(v);
      }
    }
    IntVar counter = new IntVar(store, 0, xs.size());
    if (xs.isEmpty()) {
      return counter;
    }
    if (y.singleton()) {
      support.pose(new Count(xs, counter, y.value()));
    } else {
      support.pose(new CountVar(xs, counter, y));
    }
    return counter;
  }

  /**
   * Poses the count of a list in which a variable is repeated as the count of the variables that
   * occur once plus, for each repeated variable, the count of it alone times its number of
   * positions, so that count([x, x, y], 5, k) is 2 * [x = 5] + [y = 5] = k. The counting
   * constraints take each variable once, so the second x was another position (or a copy x' = x)
   * and the pair counted 0, 1 or 2: with k = 1 and y != 5 the search took the values of x one by
   * one. Not under a proof, and nothing is posted when no variable that is not fixed is repeated.
   *
   * @param x the counted list
   * @param n the count
   * @param count poses the count of a list of distinct variables as a variable
   * @return whether the count was posted
   */
  private boolean countWithRepeats(IntVar[] x, IntVar n, BiConsumer<IntVar[], IntVar> count) {
    if (!repeatsOutsideProof(x)) {
      return false;
    }
    Map<IntVar, Integer> positions = new LinkedHashMap<>();
    for (IntVar v : x) {
      positions.merge(v, 1, Integer::sum);
    }
    List<IntVar> once = new ArrayList<>();
    List<IntVar> terms = new ArrayList<>();
    List<Integer> weights = new ArrayList<>();
    for (Map.Entry<IntVar, Integer> e : positions.entrySet()) {
      if (e.getValue() == 1 || e.getKey().singleton()) {
        // a fixed variable counts at each of its positions
        once.addAll(Collections.nCopies(e.getValue(), e.getKey()));
      } else {
        IntVar alone = new IntVar(store, 0, 1);
        count.accept(new IntVar[] {e.getKey()}, alone);
        terms.add(alone);
        weights.add(e.getValue());
      }
    }
    if (!once.isEmpty()) {
      IntVar rest = new IntVar(store, 0, once.size());
      count.accept(once.toArray(new IntVar[0]), rest);
      terms.add(rest);
      weights.add(1);
    }
    terms.add(n);
    weights.add(-1);
    support.pose(new LinearInt(terms, weights, "==", 0));
    return true;
  }

  /**
   * The count of a list in which a variable that is not fixed is repeated, posted as {@link
   * #countWithRepeats} does, as a new variable for a reified count, or null when none is repeated
   * or under a proof. The reified counting constraints take the repeated variable once at each
   * position too: b = 0 with count([0, x, x], 3) = 0 leaves x = 3 only, which their negation did
   * not see, and the search took the 4 * 10^7 values of x one by one.
   *
   * @param x the counted list
   * @param count poses the count of a list of distinct variables as a variable
   * @return the count, or null
   */
  private IntVar countedWithRepeats(IntVar[] x, BiConsumer<IntVar[], IntVar> count) {
    if (!repeatsOutsideProof(x)) {
      return null;
    }
    IntVar n = new IntVar(store, 0, x.length);
    countWithRepeats(x, n, count);
    return n;
  }

  /**
   * The count of y in x as a new variable when y is in x or a variable of x is repeated, for a
   * reified count, or null otherwise or under a proof: each position of y in x counts 1 whatever
   * the value, and the others are counted as {@link #countedWithRepeats} does. CountVar under
   * Reified took a position of y as any other: b = 0 with count_var([x], x) = 1 was not seen to
   * fail, and the search took the values of x one by one.
   *
   * @param x the counted list
   * @param y the counted value
   * @return the count, or null
   */
  private IntVar countedVarWithRepeats(IntVar[] x, IntVar y) {
    IntVar[] rest = Arrays.stream(x).filter(v -> v != y).toArray(IntVar[]::new);
    int self = x.length - rest.length;
    if (support.options.proof() != null || self == 0 && !repeatsOutsideProof(x)) {
      return null;
    }
    IntVar others = countedWithRepeats(rest, (list, n) -> poseCountVar(list, n, y));
    if (others == null) {
      others = new IntVar(store, 0, rest.length);
      if (rest.length > 0) {
        poseCountVar(rest, others, y);
      }
    }
    IntVar n = new IntVar(store, self, self + rest.length);
    support.pose(new XplusCeqZ(others, self, n));
    return n;
  }

  // whether a variable of x that is not fixed is repeated, when not under a proof
  private boolean repeatsOutsideProof(IntVar[] x) {
    Set<IntVar> seen = new HashSet<>();
    return support.options.proof() == null
        && Arrays.stream(x).anyMatch(v -> !v.singleton() && !seen.add(v));
  }

  // the count of value in x between lo and hi, as countWithRepeats (atleast, atmost)
  private boolean boundedCountWithRepeats(IntVar[] x, int lo, int hi, int value) {
    return repeatsOutsideProof(x)
        && countWithRepeats(x, new IntVar(store, lo, hi), (list, n) -> poseCount(list, n, value));
  }

  private void poseCount(IntVar[] x, IntVar n, int value) {
    support.pose(new Count(x, n, value));
  }

  private void poseCountVar(IntVar[] x, IntVar n, IntVar value) {
    support.pose(value.singleton() ? new Count(x, n, value.value()) : new CountVar(x, n, value));
  }

  // a count of n variables is in 0..n whatever their domains, so the failure the constraint
  // raises proves unsatisfiability even when a domain was narrowed to JaCoP's range
  private void unsatisfiableByArguments() {
    support.dictionary.unsatisfiableByArguments();
  }

  private void countOutOfRange(ASTScalarFlatExpr count, int n) {
    if (count.getType() == 0 && (count.getInt() < 0 || count.getInt() > n)) {
      unsatisfiableByArguments();
    }
  }

  void gen_jacop_atleast(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int y = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int c = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));

    if (c > x.length) {
      unsatisfiableByArguments();
    }
    if (c > 0 && c <= x.length && boundedCountWithRepeats(x, c, x.length, y)) {
      return;
    }
    support.pose(new AtLeast(x, c, y));
  }

  void gen_jacop_atleast_reif(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int y = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int c = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));

    IntVar counted = countedWithRepeats(x, (list, n) -> poseCount(list, n, y));
    if (counted != null) {
      support.pose(new Reified(new XgteqC(counted, c), b));
      return;
    }
    support.pose(new Reified(new AtLeast(x, c, y), b));
  }

  void gen_jacop_atmost(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int y = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int c = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));

    if (c < 0) {
      unsatisfiableByArguments();
    }
    if (c >= 0 && c < x.length && boundedCountWithRepeats(x, 0, c, y)) {
      return;
    }
    support.pose(new AtMost(x, c, y));
  }

  void gen_jacop_atmost_reif(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int y = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int c = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));

    IntVar counted = countedWithRepeats(x, (list, n) -> poseCount(list, n, y));
    if (counted != null) {
      support.pose(new Reified(new XlteqC(counted, c), b));
      return;
    }
    support.pose(new Reified(new AtMost(x, c, y), b));
  }

  void gen_jacop_nvalue(SimpleNode node) {
    IntVar n = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    List<IntVar[]> blocks = NVALUE_BLOCKS ? valueBlocks(x) : List.of();
    if (blocks.size() < 2) {
      support.pose(new Values(x, n));
      return;
    }
    // no value is shared by two blocks, so the distinct values are the sum of each block's
    IntVar[] counts = new IntVar[blocks.size() + 1];
    int[] weights = new int[counts.length];
    for (int k = 0; k < blocks.size(); k++) {
      IntVar[] block = blocks.get(k);
      IntDomain values = new IntervalDomain();
      for (IntVar v : block) {
        values.unionAdapt(v.domain);
      }
      counts[k] = new IntVar(store, 1, Math.min(block.length, values.getSize()));
      weights[k] = 1;
      support.pose(new Values(block, counts[k]));
    }
    counts[blocks.size()] = n;
    weights[blocks.size()] = -1;
    support.pose(new LinearInt(counts, weights, "==", 0));
  }

  /**
   * Whether jacop_nvalue counts the distinct values of each block of its variables separately and
   * sums the counts, when the variables fall into blocks whose domains share no value: {@code
   * org.jacop.fz.nvalueBlocks} (default true). The bound of each count then comes from its own
   * block (the lower bounds of Values, Bessiere, Hebrard, Hnich, Kiziltan and Walsh, Filtering
   * algorithms for the NValue constraint, Constraints 11(4), 2006, hold per block and add up), and
   * a learnt clause or a core over one block leaves the others out. In MiniZinc Challenge
   * gfd-schedule the items of each kind take their group from a range of their own: the proof that
   * 2018 n200f5d50m40k6 needs 17 groups, refuting 16 groups without deadline penalty, took LCG more
   * than 250,000 conflicts without an end under one count and 1,153 failures with one count per
   * kind.
   */
  private static final boolean NVALUE_BLOCKS =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.nvalueBlocks", "true"));

  /**
   * The variables in blocks whose domains, as intervals from min to max, do not overlap, in the
   * order of their smallest values; a single block when they all overlap.
   */
  static List<IntVar[]> valueBlocks(IntVar[] x) {
    if (x.length < 2) {
      return List.<IntVar[]>of(x);
    }
    IntVar[] sorted = x.clone();
    Arrays.sort(sorted, (a, b) -> Integer.compare(a.min(), b.min()));
    List<IntVar[]> blocks = new ArrayList<>();
    int start = 0;
    int max = sorted[0].max();
    for (int i = 1; i < sorted.length; i++) {
      if (sorted[i].min() > max) {
        blocks.add(Arrays.copyOfRange(sorted, start, i));
        start = i;
      }
      max = Math.max(max, sorted[i].max());
    }
    blocks.add(Arrays.copyOfRange(sorted, start, sorted.length));
    return blocks;
  }

  void gen_jacop_minimum_arg_int(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar index = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    int offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));

    support.pose(new ArgMin(x, index, offset - 1));
  }

  void gen_jacop_minimum(SimpleNode node) {
    IntVar n = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    support.pose(new Min(x, n));
  }

  void gen_jacop_maximum_arg_int(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar index = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    int offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));

    support.pose(new ArgMax(x, index, offset - 1));
  }

  void gen_jacop_maximum(SimpleNode node) {
    IntVar n = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    support.pose(new Max(x, n));
  }

  void gen_jacop_member(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));

    if (x.length == 0) {
      // nothing is a member of an empty array
      throw Store.failException;
    }

    int ground = 0;
    IntDomain d = new IntervalDomain();
    for (IntVar intVar : x) {
      if (intVar.singleton()) {
        ground++;
        d.unionAdapt(intVar.domain);
      }
    }
    if (ground == x.length) {
      y.domain.in(store.level, y, d);
      return;
    }

    if (x.length == 1) {
      support.pose(new XeqY(x[0], y));
      return;
    }

    support.pose(new Member(x, y));
  }

  void gen_jacop_member_reif(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    support.pose(new Reified(new Member(x, y), b));
  }

  void gen_jacop_table_int(SimpleNode node) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] tbl = support.mergedTables.remove(node);
    if (tbl == null) {
      tbl = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    }
    poseTableRows(v, tbl);
  }

  /**
   * It posts a positive table given by its rows flattened row by row, as jacop_table_int does.
   *
   * @param v the variables.
   * @param tbl the rows, flattened row by row.
   */
  void poseTableRows(IntVar[] v, int[] tbl) {
    int size = v.length;
    if (size == 0) {
      // the row count of a table without columns is lost: an empty array has no rows
      throw Store.failException;
    }
    if (size == 2) {
      support.permutationElementSums.addTable(v, tbl);
    }
    int[][] t = filterFeasibleTuples(tbl, v, size);
    if (t.length == 0) {
      // no tuple is allowed by the domains
      throw Store.failException;
    }

    TableVarsTuples reduced = removeGroundVariablesFromTable(v, t, size);
    v = reduced.vars;
    t = reduced.tuples;

    if (v.length == 0) {
      return;
    }

    t = deduplicateTableRows(t);

    int[] vu = uniqueIndex(v);
    if (vu.length != v.length) {
      poseTableWithUniqueVars(v, t, vu);
    } else {
      t = internedTables.computeIfAbsent(new TableTuples(t), TableTuples::tuples);
      tableByTuples.putIfAbsent(t, null);
      if (v.length <= TableCliques.MAX_ARITY) {
        support.dictionary.addTable(v, t);
      }
      poseImpliedTableSums(v, t);
      poseTableBySize(v, t);
    }
  }

  /**
   * Whether a table posts the sums of columns that are the same in all its rows, {@code
   * org.jacop.fz.tableSums} (default true).
   *
   * @return true unless the property is false.
   */
  static boolean tableSums() {
    return Boolean.parseBoolean(System.getProperty("org.jacop.fz.tableSums", "true"));
  }

  /** The fewest columns of a posted constant column sum. */
  static final int MIN_TABLE_SUM_TERMS = 3;

  /** The most rows times columns squared a table is scanned for constant column sums. */
  static final long TABLE_SUMS_WORK = 10_000_000L;

  // the column subsets with a constant sum of each table, by identity of its (interned) rows
  private final Map<int[][], int[][]> tableSums = new IdentityHashMap<>();

  int impliedTableSums;

  /**
   * It posts, as a redundant constraint, the sum of the columns of a table that is the same in
   * every row: all columns, or all but one. XCSP3 BACP models give each course a row per period
   * with its credit in the column of that period, so the credit columns sum to the credit; the sum
   * links the period loads to the total and the linear relaxation then bounds the largest load
   * (Bacp-m1-08a, XCSP 2018: unproved in 240 s, proved in 0.2 s). CP-SAT's presolve finds such sums
   * too.
   */
  private void poseImpliedTableSums(IntVar[] v, int[][] t) {
    int k = v.length;
    if (!tableSums()
        || support.options.proof() != null
        || k < 3
        || t.length < 2
        || (long) t.length * k * k > TABLE_SUMS_WORK) {
      return;
    }
    int[][] sums = tableSums.computeIfAbsent(t, GlobalConstraints::constantColumnSums);
    for (int[] sum : sums) {
      if ((sum[0] < 0 ? k : k - 1) < MIN_TABLE_SUM_TERMS) {
        // a sum of two columns says no more than the table does about them, and it changed the
        // search of StripPacking-C1P3 (XCSP 2018, w + h of a rotated item) from 4 s to none
        continue;
      }
      // sum[0] is the column left out (-1 for none), sum[1] the constant
      IntVar[] x = new IntVar[sum[0] < 0 ? k : k - 1];
      int[] w = new int[x.length];
      for (int c = 0, i = 0; c < k; c++) {
        if (c != sum[0]) {
          x[i] = v[c];
          w[i++] = 1;
        }
      }
      if (impliedTableSums++ == 0
          && (support.options.debug() || support.options.searchStatistics())) {
        FzConsole.println("%%%mzn-stat: impliedTableSums=1\n%%%mzn-stat-end");
      }
      support.pose(new LinearInt(x, w, "==", sum[1]));
    }
  }

  // {left-out column or -1, constant} of each sum of all columns, or all columns but one, that is
  // the same in every row and not implied by a constant column (that one is fixed anyway)
  private static int[][] constantColumnSums(int[][] t) {
    int k = t[0].length;
    long[] total = new long[t.length];
    for (int r = 0; r < t.length; r++) {
      for (int c = 0; c < k; c++) {
        total[r] += t[r][c];
      }
    }
    boolean[] constantColumn = new boolean[k];
    for (int c = 0; c < k; c++) {
      constantColumn[c] = true;
      for (int[] row : t) {
        if (row[c] != t[0][c]) {
          constantColumn[c] = false;
          break;
        }
      }
    }
    List<int[]> found = new ArrayList<>();
    boolean allConstant = true;
    for (long s : total) {
      allConstant &= s == total[0];
    }
    if (allConstant && fitsInt(total[0])) {
      found.add(new int[] {-1, (int) total[0]});
    } else {
      for (int out = 0; out < k; out++) {
        if (constantColumn[out]) {
          continue;
        }
        long first = total[0] - t[0][out];
        boolean same = fitsInt(first);
        for (int r = 1; r < t.length && same; r++) {
          same = total[r] - t[r][out] == first;
        }
        if (same) {
          found.add(new int[] {out, (int) first});
        }
      }
    }
    return found.toArray(new int[0][]);
  }

  private static boolean fitsInt(long value) {
    return value >= Integer.MIN_VALUE && value <= Integer.MAX_VALUE;
  }

  /**
   * Whether short tables whose rows each fix one 0/1 variable are posted as clauses, {@code
   * org.jacop.fz.shortTableClauses} (default true).
   */
  static final boolean SHORT_TABLE_CLAUSES =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.shortTableClauses", "true"));

  /**
   * Whether negative tables over 0/1 variables are posted as clauses, {@code
   * org.jacop.fz.negativeTableClauses} (default true).
   */
  static final boolean NEGATIVE_TABLE_CLAUSES =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.negativeTableClauses", "true"));

  int negativeTableClauses;

  // every constraint of the model is a clause or a negative table: only then the tables become
  // clauses, as a model with other constraints (StillLife: sums and tables) was 1.4-3x slower
  // with its single-row negative tables as clauses
  boolean clauseModel;

  /** The most rows of a negative table over 0/1 variables posted as clauses. */
  static final int NEGATIVE_TABLE_CLAUSE_ROWS = 64;

  /**
   * Posts a negative table over 0/1 variables as one clause per row: a forbidden row is the clause
   * that some variable differs from its value in the row. XCSP writes the pigeon-hole problem so
   * (hole-10 of the 2017 competition: 561 tables forbidding (1, 1) for two pigeons in one hole); as
   * clauses, the clause refutation of the root LP sees the at-most-one cliques and proves it at
   * once, as CP-SAT does, where the binary tables took millions of failures.
   *
   * @param node the jacop_negative_table_int node: x and the rows flattened row by row.
   * @param clause posts the clause of the positive and the negative literals
   * @return false when the table is not over 0/1 variables and was not posted
   */
  boolean negativeTableAsClauses(SimpleNode node, BiConsumer<IntVar[], IntVar[]> clause) {
    if (!NEGATIVE_TABLE_CLAUSES || !clauseModel || support.options.proof() != null) {
      return false;
    }
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] tbl = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int size = v.length;
    if (size == 0
        || tbl.length / size > NEGATIVE_TABLE_CLAUSE_ROWS
        || Arrays.stream(v).anyMatch(x -> x.min() < 0 || x.max() > 1)) {
      return false;
    }
    if (negativeTableClauses++ == 0
        && (support.options.debug() || support.options.searchStatistics())) {
      FzConsole.println("%%%mzn-stat: negativeTableClauses=1\n%%%mzn-stat-end");
    }
    for (int r = 0; r + size <= tbl.length; r += size) {
      List<IntVar> positive = new ArrayList<>();
      List<IntVar> negative = new ArrayList<>();
      boolean possible = true;
      for (int c = 0; c < size && possible; c++) {
        int value = tbl[r + c];
        if (value == 0) {
          positive.add(v[c]);
        } else if (value == 1) {
          negative.add(v[c]);
        } else {
          // the row cannot match: nothing is forbidden
          possible = false;
        }
      }
      if (possible) {
        clause.accept(positive.toArray(new IntVar[0]), negative.toArray(new IntVar[0]));
      }
    }
    return true;
  }

  /**
   * Posts as a clause a short table over 0/1 variables whose every row fixes one variable and
   * leaves the others free: the table then allows x[j] = v for one of its rows, the disjunction of
   * these literals. XCSP writes CNF formulas so (Crypto1 of the 2022 competition: 31,334 tables of
   * up to 7 rows over 1,906 Booleans, a key-recovery attack written as clauses), and as a clause
   * the relation is watched by two literals and is a clause of the SAT solver under LCG, while a
   * {@link HybridTable} is woken by every column and is no clause of LCG (it has stars).
   *
   * @param node the jacop_short_table_int node: x, the rows flattened row by row, and star.
   * @param clause posts the clause of the positive and the negative literals; not called when the
   *     table holds on every assignment
   * @return false when the table is not such a clause and was not posted
   */
  boolean shortTableAsClause(SimpleNode node, BiConsumer<IntVar[], IntVar[]> clause) {
    if (!SHORT_TABLE_CLAUSES) {
      return false;
    }
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int size = v.length;
    if (size == 0 || Arrays.stream(v).anyMatch(x -> x.min() < 0 || x.max() > 1)) {
      return false;
    }
    int[] tbl = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    // the star is any value the rows do not use otherwise, 0 too (a table whose values are all 1
    // gets star 0 from the XCSP translation): an entry equal to it matches every value
    int star = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int rows = tbl.length / size;
    int[] columns = new int[rows];
    for (int i = 0; i < rows; i++) {
      columns[i] = fixedColumn(tbl, size * i, size, star);
      if (columns[i] == MANY_FIXED) {
        return false;
      }
    }
    if (rows == 0) {
      return false;
    }
    Set<IntVar> positive = new LinkedHashSet<>();
    Set<IntVar> negative = new LinkedHashSet<>();
    for (int i = 0; i < rows; i++) {
      if (columns[i] == NONE_FIXED) {
        // a row of stars matches every assignment
        return true;
      }
      int value = tbl[size * i + columns[i]];
      if (value == 1) {
        positive.add(v[columns[i]]);
      } else if (value == 0) {
        negative.add(v[columns[i]]);
      }
      // another value matches no assignment of a 0/1 variable: the row is dropped
    }
    clause.accept(positive.toArray(new IntVar[0]), negative.toArray(new IntVar[0]));
    return true;
  }

  private static final int NONE_FIXED = -1;
  private static final int MANY_FIXED = -2;

  // the only column of the row starting at from whose entry is not the star, or NONE_FIXED or
  // MANY_FIXED
  private static int fixedColumn(int[] tbl, int from, int size, int star) {
    int column = NONE_FIXED;
    for (int j = 0; j < size; j++) {
      if (tbl[from + j] != star) {
        if (column != NONE_FIXED) {
          return MANY_FIXED;
        }
        column = j;
      }
    }
    return column;
  }

  /**
   * It posts a short table: x is one of the rows of the table, where the value star in a row
   * matches any value. The rows that cannot match the domains are dropped and a variable that
   * occurs twice is kept once, so HybridTable sees distinct variables.
   *
   * @param node the constraint node: x, the rows flattened row by row, and star.
   */
  void gen_jacop_short_table_int(SimpleNode node) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] tbl = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int star = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int size = v.length;
    if (size == 0) {
      if (tbl.length == 0) {
        throw Store.failException;
      }
      return;
    }
    Map<IntVar, Integer> position = new LinkedHashMap<>();
    for (IntVar x : v) {
      position.putIfAbsent(x, position.size());
    }
    IntVar[] nv = position.keySet().toArray(new IntVar[0]);
    // a large table posted on many scopes is filtered and compiled once per pattern of repeated
    // variables and domains (Benzenoide: four million rows on 361 scopes)
    List<Object> scopeKey = null;
    int minRows = tableMddRows();
    if (minRows > 0 && tbl.length / size >= minRows && support.options.proof() == null) {
      scopeKey = new ArrayList<>();
      scopeKey.add(new SameArray(tbl));
      scopeKey.add(star);
      for (IntVar x : v) {
        scopeKey.add(position.get(x));
      }
      for (IntVar x : nv) {
        scopeKey.add(x.dom().toString());
      }
      ShortTableMdd.Diagram known = scopeDiagrams.get(scopeKey);
      if (known != null) {
        support.delayedConstraints.add(
            new ExtensionalSupportMdd(nv, known.level(), known.from(), known.label(), known.to()));
        return;
      }
    }
    IntVar[] scope = nv;
    List<int[]> kept = new ArrayList<>();
    for (int i = 0; i < tbl.length / size; i++) {
      int[] row = new int[nv.length];
      Arrays.fill(row, star);
      boolean possible = true;
      for (int j = 0; j < size && possible; j++) {
        int value = tbl[size * i + j];
        if (value == star) {
          continue;
        }
        int k = position.get(v[j]);
        if (!v[j].domain.contains(value) || row[k] != star && row[k] != value) {
          possible = false;
        }
        row[k] = value;
      }
      if (possible) {
        kept.add(row);
      }
    }
    if (kept.isEmpty()) {
      throw Store.failException;
    }
    for (int[] row : kept) {
      if (Arrays.stream(row).allMatch(value -> value == star)) {
        // a row of stars matches every assignment
        return;
      }
    }
    if (TableReformulation.enabled() && support.options.proof() == null) {
      // a column of stars only is free, a column of one value fixes its variable
      int[] keep = new int[nv.length];
      int k = 0;
      for (int c = 0; c < nv.length; c++) {
        int value = kept.get(0)[c];
        boolean same = true;
        for (int[] row : kept) {
          same &= row[c] == value;
        }
        if (!same) {
          keep[k++] = c;
        } else if (value != star) {
          nv[c].domain.in(store.level, nv[c], value, value);
        }
      }
      if (k < nv.length) {
        IntVar[] rv = new IntVar[k];
        List<int[]> rows = new ArrayList<>(kept.size());
        for (int c = 0; c < k; c++) {
          rv[c] = nv[keep[c]];
        }
        for (int[] row : kept) {
          int[] r = new int[k];
          for (int c = 0; c < k; c++) {
            r[c] = row[keep[c]];
          }
          rows.add(r);
        }
        if (k == 0) {
          return;
        }
        nv = rv;
        kept = rows;
      }
    }
    if (nv.length == 1) {
      IntervalDomain d = new IntervalDomain();
      boolean any = false;
      for (int[] row : kept) {
        if (row[0] == star) {
          any = true;
        } else {
          d.unionAdapt(row[0], row[0]);
        }
      }
      if (!any) {
        nv[0].domain.in(store.level, nv[0], d);
      }
      return;
    }
    ShortTableMdd.Diagram diagram = postAsDiagram(nv, kept, star);
    if (diagram != null) {
      if (scopeKey != null && nv == scope) {
        scopeDiagrams.put(scopeKey, diagram);
      }
      return;
    }
    // short tables with the same rows after the filtering (CrosswordDesign, XCSP 2026, posts each
    // of its dictionary tables of up to 330,000 rows on 24 slots) share the bit-sets of the first
    HybridTable same = shortTables.get(new ShortTableRows(kept, star));
    HybridTable table =
        same == null
            ? new HybridTable(nv, kept.toArray(new int[0][]), star)
            : new HybridTable(nv, same);
    if (same == null) {
      shortTables.put(new ShortTableRows(kept, star), table);
    }
    support.pose(table);
  }

  /**
   * It returns the fewest rows of a (short) table compiled into a diagram, see {@link
   * ShortTableMdd}. Set by {@code org.jacop.fz.tableMdd.rows} (default 100,000; 0 turns the
   * compilation off).
   *
   * @return the fewest rows.
   */
  static int tableMddRows() {
    return Integer.getInteger("org.jacop.fz.tableMdd.rows", 100_000);
  }

  /**
   * The diagram of a table is posted when it has at most rows * arity / TABLE_MDD_RATIO edges. Set
   * by {@code org.jacop.fz.tableMdd.ratio} (default 10).
   */
  static int tableMddRatio() {
    return Integer.getInteger("org.jacop.fz.tableMdd.ratio", 10);
  }

  // diagrams posted for a table array, star, pattern of repeated variables and domains
  private final Map<List<Object>, ShortTableMdd.Diagram> scopeDiagrams = new HashMap<>();

  /** An array compared by identity: MiniZinc and the parser keep one array per table. */
  private record SameArray(int[] array) {
    @Override
    public boolean equals(Object o) {
      return o instanceof SameArray(int[] other) && other == array;
    }

    @Override
    public int hashCode() {
      return System.identityHashCode(array);
    }

    @Override
    public String toString() {
      return "SameArray[" + array.length + "]";
    }
  }

  // diagrams of large tables by rows and column domains, null when the table did not compile
  private final Map<List<Object>, Optional<ShortTableMdd.Diagram>> tableDiagrams = new HashMap<>();

  /**
   * It posts a large table as a multi-valued decision diagram when the diagram is much smaller than
   * the rows (Benzenoide, XCSP 2023: a million rows of arity 8 on 361 scopes, about 11 GB as
   * tables, in a diagram of a few hundred edges). Tables with the same rows on variables with the
   * same domains share one diagram.
   *
   * @param x the variables, all different.
   * @param rows the rows, star matching every value.
   * @param star the star value.
   * @return the diagram posted, or null when the table was not posted.
   */
  ShortTableMdd.Diagram postAsDiagram(IntVar[] x, List<int[]> rows, int star) {
    int minRows = tableMddRows();
    if (minRows <= 0 || rows.size() < minRows || support.options.proof() != null) {
      return null;
    }
    IntDomain[] domains = new IntDomain[x.length];
    List<Object> key = new ArrayList<>();
    key.add(new ShortTableRows(rows, star));
    for (int i = 0; i < x.length; i++) {
      domains[i] = x[i].dom().cloneLight();
      key.add(domains[i].toString());
    }
    long limit = Math.min(Integer.MAX_VALUE, (long) rows.size() * x.length / tableMddRatio());
    if (!tableDiagrams.containsKey(key)) {
      Optional<ShortTableMdd.Diagram> compiled =
          Optional.ofNullable(ShortTableMdd.compile(rows, star, domains, (int) limit));
      tableDiagrams.put(key, compiled);
      if (support.options.debug()) {
        FzConsole.println(
            "% table of "
                + rows.size()
                + " rows as diagram: "
                + compiled.map(d -> d.from().length + " edges").orElse("too large"));
      }
    }
    Optional<ShortTableMdd.Diagram> diagram = tableDiagrams.get(key);
    if (diagram.isEmpty()) {
      return null;
    }
    ShortTableMdd.Diagram mdd = diagram.get();
    support.delayedConstraints.add(
        new ExtensionalSupportMdd(x, mdd.level(), mdd.from(), mdd.label(), mdd.to()));
    return mdd;
  }

  /**
   * It posts a negative table: x is none of the rows of the table. The rows that cannot match the
   * domains are dropped and a variable that occurs twice is kept once.
   *
   * @param node the constraint node: x and the rows flattened row by row.
   */
  void gen_jacop_negative_table_int(SimpleNode node) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] tbl = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int size = v.length;
    if (size == 0) {
      if (tbl.length > 0) {
        throw Store.failException;
      }
      return;
    }
    Map<IntVar, Integer> position = new LinkedHashMap<>();
    for (IntVar x : v) {
      position.putIfAbsent(x, position.size());
    }
    IntVar[] nv = position.keySet().toArray(new IntVar[0]);
    List<int[]> kept = possibleRows(v, tbl, position);
    if (kept.isEmpty()) {
      return;
    }
    if (nv.length == 1) {
      forbidValues(nv[0], kept);
      return;
    }
    if (nv.length == 2
        && BINARY_BIT_TABLE
        && BinaryBitTable.fits(nv[0], nv[1])
        && (long) nv[0].getSize() * nv[1].getSize() <= NEGATIVE_BIT_PAIRS) {
      // the allowed pairs within the domains: no trailed tuple set and no replayed explanations,
      // where NegativeTable (CT-neg) spent most of the time on FRB (XCSP 2024)
      support.pose(new BinaryBitTable(nv[0], nv[1], allowedPairs(nv[0], nv[1], kept)));
      return;
    }
    support.pose(new NegativeTable(nv, deduplicateTableRows(kept.toArray(new int[0][]))));
  }

  // the pairs of values of x and y that are no forbidden row
  private static int[][] allowedPairs(IntVar x, IntVar y, List<int[]> forbiddenRows) {
    Set<Long> forbidden = new HashSet<>();
    for (int[] row : forbiddenRows) {
      forbidden.add(((long) row[0] << 32) ^ (row[1] & 0xffffffffL));
    }
    List<int[]> allowed = new ArrayList<>();
    for (ValueEnumeration a = x.dom().valueEnumeration(); a.hasMoreElements(); ) {
      int va = a.nextElement();
      for (ValueEnumeration b = y.dom().valueEnumeration(); b.hasMoreElements(); ) {
        int vb = b.nextElement();
        if (!forbidden.contains(((long) va << 32) ^ (vb & 0xffffffffL))) {
          allowed.add(new int[] {va, vb});
        }
      }
    }
    return allowed.toArray(new int[0][]);
  }

  // the rows of the table over v that the domains allow, projected onto the distinct variables of v
  // (numbered by position); a row that gives two values to one variable is left out
  private static List<int[]> possibleRows(IntVar[] v, int[] tbl, Map<IntVar, Integer> position) {
    int size = v.length;
    List<int[]> kept = new ArrayList<>();
    for (int i = 0; i < tbl.length / size; i++) {
      int[] row = new int[position.size()];
      boolean[] set = new boolean[position.size()];
      boolean possible = true;
      for (int j = 0; j < size && possible; j++) {
        int value = tbl[size * i + j];
        int k = position.get(v[j]);
        if (!v[j].domain.contains(value) || set[k] && row[k] != value) {
          possible = false;
        }
        row[k] = value;
        set[k] = true;
      }
      if (possible) {
        kept.add(row);
      }
    }
    return kept;
  }

  // x takes none of the values of the rows; when they are all its values, under --proof a posed In
  // fails, which the proof derives, where emptying the domain here left no proof
  private void forbidValues(IntVar x, List<int[]> rows) {
    IntervalDomain d = new IntervalDomain();
    for (int[] row : rows) {
      d.unionAdapt(row[0], row[0]);
    }
    if (support.options.proof() != null) {
      support.narrowOrPoseIn(x, x.domain.subtract(d));
    } else {
      x.domain.in(store.level, x, x.domain.subtract(d));
    }
  }

  /** The most pairs of values of a negative table of two variables posted as a BinaryBitTable. */
  static final long NEGATIVE_BIT_PAIRS =
      Long.getLong("org.jacop.fz.binaryBitTable.negativePairs", 1_000_000L);

  /**
   * It posts a reified (b = 1 if and only if x is a tuple) or half-reified (b = 1 implies that x is
   * a tuple) table constraint.
   *
   * @param node the constraint node.
   * @param implication true for the half-reification.
   */
  void gen_jacop_table_int_reif(SimpleNode node, boolean implication) {
    IntVar[] v = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] tbl = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    if (b.min() == 1) {
      gen_jacop_table_int(node);
      return;
    }
    if (b.max() == 0 && implication) {
      return;
    }

    // Keep the tuples that can match the domains and project them onto the distinct variables
    // that are not fixed; a tuple that gives two values to the same variable cannot match.
    int size = v.length;
    if (size == 0) {
      // no columns: the empty array has no rows, so the table is false
      b.domain.in(store.level, b, 0, 0);
      return;
    }
    Map<IntVar, Integer> position = new LinkedHashMap<>();
    for (IntVar x : v) {
      if (!x.singleton()) {
        position.putIfAbsent(x, position.size());
      }
    }
    IntVar[] nv = position.keySet().toArray(new IntVar[0]);
    List<int[]> kept = new ArrayList<>();
    for (int i = 0; i < tbl.length / size; i++) {
      int[] tuple = new int[nv.length];
      boolean[] set = new boolean[nv.length];
      boolean possible = true;
      for (int j = 0; j < size && possible; j++) {
        int value = tbl[size * i + j];
        if (!v[j].domain.contains(value)) {
          possible = false;
        } else if (!v[j].singleton()) {
          int k = position.get(v[j]);
          if (set[k] && tuple[k] != value) {
            possible = false;
          }
          tuple[k] = value;
          set[k] = true;
        }
      }
      if (possible) {
        kept.add(tuple);
      }
    }
    int[][] t = kept.toArray(new int[0][]);

    if (nv.length == 0 || t.length == 0) {
      // The truth of the table is known: x is a tuple exactly when a tuple is left.
      boolean holds = t.length > 0;
      if (!holds) {
        b.domain.in(store.level, b, 0, 0);
      } else if (!implication) {
        b.domain.in(store.level, b, 1, 1);
      }
      return;
    }
    if (b.max() == 0) {
      support.pose(new NegativeTable(nv, t));
    } else if (position.containsKey(b)) {
      tableReifiedOnControl(nv, t, position.get(b), b, implication);
    } else {
      support.pose(new TableReified(nv, t, b, implication));
    }
  }

  /**
   * Posts b = 1 implies (or if and only if) x is a tuple when b is x[k] (a bool2int alias), which
   * TableReified rejects: b = 1 implies that the other variables are a tuple with 1 at k, and, for
   * the reification, b = 0 implies that they are not a tuple with 0 at k.
   */
  private void tableReifiedOnControl(IntVar[] x, int[][] t, int k, IntVar b, boolean implication) {
    IntVar[] rest = new IntVar[x.length - 1];
    for (int i = 0, n = 0; i < x.length; i++) {
      if (i != k) {
        rest[n++] = x[i];
      }
    }
    List<int[]> one = new ArrayList<>();
    List<int[]> zero = new ArrayList<>();
    for (int[] tuple : t) {
      int[] r = new int[rest.length];
      for (int i = 0, n = 0; i < tuple.length; i++) {
        if (i != k) {
          r[n++] = tuple[i];
        }
      }
      (tuple[k] == 1 ? one : zero).add(r);
    }
    if (one.isEmpty()) {
      b.domain.in(store.level, b, 0, 0);
    } else if (rest.length > 0) {
      support.pose(new TableReified(rest, one.toArray(new int[0][]), b, true));
    }
    if (implication || zero.isEmpty()) {
      return;
    }
    if (rest.length == 0) {
      b.domain.in(store.level, b, 1, 1);
    } else {
      BooleanVar inZero = new BooleanVar(store);
      support.pose(new TableReified(rest, zero.toArray(new int[0][]), inZero, false));
      support.pose(new XlteqY(inZero, b));
    }
  }

  private int[][] filterFeasibleTuples(int[] tbl, IntVar[] v, int size) {
    // only the rows that fit are copied: a table of 26 million rows (Inglenook, XCSP 2026) fits
    // the domains of most of its constraints with a small part of its rows
    int rows = tbl.length / size;
    boolean[] fits = new boolean[rows];
    int k = 0;
    for (int i = 0; i < rows; i++) {
      boolean fit = true;
      for (int j = 0; j < size && fit; j++) {
        fit = v[j].domain.contains(tbl[size * i + j]);
      }
      fits[i] = fit;
      if (fit) {
        k++;
      }
    }
    int[][] newT = new int[k][];
    int m = 0;
    for (int i = 0; i < rows; i++) {
      if (fits[i]) {
        newT[m++] = Arrays.copyOfRange(tbl, size * i, size * i + size);
      }
    }
    return newT;
  }

  private record TableVarsTuples(IntVar[] vars, int[][] tuples) {
    @Override
    public boolean equals(Object o) {
      return o instanceof TableVarsTuples other
          && Arrays.equals(vars, other.vars)
          && Arrays.deepEquals(tuples, other.tuples);
    }

    @Override
    public int hashCode() {
      return 31 * Arrays.hashCode(vars) + Arrays.deepHashCode(tuples);
    }

    @Override
    public String toString() {
      return "TableVarsTuples[vars="
          + Arrays.toString(vars)
          + ", tuples="
          + Arrays.deepToString(tuples)
          + "]";
    }
  }

  private TableVarsTuples removeGroundVariablesFromTable(IntVar[] v, int[][] t, int size) {
    boolean[] toRemove = new boolean[v.length];
    int numberToRemove = 0;
    for (int i = 0; i < v.length; i++) {
      if (v[i].singleton()) {
        toRemove[i] = true;
        numberToRemove++;
      }
    }
    if (numberToRemove == 0) {
      return new TableVarsTuples(v, t);
    }
    int[][] newT = new int[t.length][size - numberToRemove];
    for (int i = 0; i < t.length; i++) {
      int l = 0;
      for (int j = 0; j < size; j++) {
        if (!toRemove[j]) {
          newT[i][l++] = t[i][j];
        } else if (t[i][j] != v[j].value()) {
          throw Store.failException;
        }
      }
    }
    IntVar[] newV = new IntVar[size - numberToRemove];
    int l = 0;
    for (int i = 0; i < v.length; i++) {
      if (!toRemove[i]) {
        newV[l++] = v[i];
      }
    }
    return new TableVarsTuples(newV, newT);
  }

  private int[][] deduplicateTableRows(int[][] t) {
    // stable lexicographic sort of the rows, then drop the repeated ones
    Arrays.sort(t, Arrays::compare);

    int[][] dt = new int[t.length][];
    int[] rc = t[0];
    int kk = 0;
    dt[kk++] = rc;
    for (int i = 1; i < t.length; i++) {
      if (!Arrays.equals(rc, t[i])) {
        dt[kk++] = t[i];
        rc = t[i];
      }
    }
    return Arrays.copyOf(dt, kk);
  }

  private void poseTableWithUniqueVars(IntVar[] v, int[][] t, int[] vu) {
    int[][] nt = removeInfeasibleTuples(t);
    if (nt.length == 0) {
      throw Store.failException;
    }
    IntVar[] nv = new IntVar[vu.length];
    for (int i = 0; i < vu.length; i++) {
      nv[i] = v[vu[i]];
    }
    int[][] tt = new int[nt.length][vu.length];
    for (int i = 0; i < tt.length; i++) {
      for (int j = 0; j < vu.length; j++) {
        tt[i][j] = nt[i][vu[j]];
      }
    }
    if (nv.length == 1) {
      poseTableSingleVar(nv[0], tt);
    } else {
      poseTableBySize(nv, tt);
    }
  }

  private void poseTableSingleVar(IntVar aVar, int[][] tt) {
    IntervalDomain d = new IntervalDomain();
    for (int[] ints : tt) {
      d.addDom(new IntervalDomain(ints[0], ints[0]));
    }
    aVar.domain.in(store.level, aVar, d);
    if (support.options.debug()) {
      FzConsole.println("% " + aVar + " in " + d);
    }
  }

  private void poseTableBySize(IntVar[] v, int[][] t) {
    if (v.length >= 2 && TableReformulation.enabled() && support.options.proof() == null) {
      TableReformulation.Result parts;
      boolean cached = tableByTuples.containsKey(t);
      if (cached) {
        if (!reformulations.containsKey(t)) {
          reformulations.put(t, TableReformulation.reformulate(t));
        }
        parts = reformulations.get(t);
      } else {
        parts = TableReformulation.reformulate(t);
      }
      if (parts != null) {
        poseReformulatedTable(v, parts, cached);
        return;
      }
    }
    poseTableBySizePlain(v, t);
  }

  private static IntervalDomain valuesDomain(int[] values) {
    IntervalDomain d = new IntervalDomain();
    for (int value : values) {
      d.unionAdapt(value, value);
    }
    return d;
  }

  // a binary part of a reformulated table, sharing the index of the part over the same pairs of a
  // cached reformulation
  private HybridTable binaryPart(IntVar[] xy, int[][] pairs, boolean cached) {
    HybridTable same = binaryParts.get(pairs);
    HybridTable table = same == null ? new HybridTable(xy, pairs) : new HybridTable(xy, same);
    if (same == null && cached) {
      binaryParts.put(pairs, table);
    }
    return table;
  }

  // the parts of an exactly reformulated table: unary domains, binary tables, the rest; the parts
  // of a cached reformulation are shared by every table over the same tuples
  private void poseReformulatedTable(IntVar[] v, TableReformulation.Result parts, boolean cached) {
    for (TableReformulation.Unary u : parts.unary()) {
      IntVar x = v[u.column()];
      x.domain.in(store.level, x, valuesDomain(u.values()));
    }
    for (TableReformulation.Binary b : parts.binary()) {
      IntVar x = v[b.from()];
      IntVar y = v[b.to()];
      if (b.identity()) {
        support.pose(new XeqY(x, y));
      } else {
        support.pose(binaryPart(new IntVar[] {x, y}, b.pairs(), cached));
      }
    }
    int[] rest = parts.rest();
    if (rest.length >= 2) {
      IntVar[] rv = new IntVar[rest.length];
      for (int c = 0; c < rest.length; c++) {
        rv[c] = v[rest[c]];
      }
      if (cached) {
        tableByTuples.putIfAbsent(parts.restRows(), null);
      }
      poseTableBySizePlain(rv, parts.restRows());
    }
    if (support.options.debug()) {
      FzConsole.println(
          "% table reformulation: arity "
              + v.length
              + " -> "
              + rest.length
              + ", "
              + parts.unary().size()
              + " unary, "
              + parts.binary().size()
              + " binary");
    }
  }

  /**
   * Whether tables of two variables with small ranges are posted as {@link BinaryBitTable}, {@code
   * org.jacop.fz.binaryBitTable} (default true).
   */
  static final boolean BINARY_BIT_TABLE =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.binaryBitTable", "true"));

  // whether at most one tuple valid in the domains has each value of x[0], or each of x[1]
  private static boolean functionOfOneColumn(IntVar[] x, int[][] t) {
    Set<Integer> first = new HashSet<>();
    Set<Integer> second = new HashSet<>();
    boolean firstUnique = true;
    boolean secondUnique = true;
    for (int[] row : t) {
      if (x[0].domain.contains(row[0]) && x[1].domain.contains(row[1])) {
        firstUnique &= first.add(row[0]);
        secondUnique &= second.add(row[1]);
      }
    }
    return firstUnique || secondUnique;
  }

  private void poseTableBySizePlain(IntVar[] v, int[][] t) {
    // a table of two variables over at most 4096 values each: AC3-bit with residues, about three
    // times as many nodes a second as the compact table on Subisomorphism (XCSP 2024)
    // under LCG a table that becomes clauses of its compressed form stays a HybridTable: the
    // clauses explain themselves, and black-hole searched 2x slower with BinaryBitTable; a
    // function of one column stays a BinaryBitTable (code-generator 1.7x slower as clauses)
    if (v.length == 2
        && BINARY_BIT_TABLE
        && BinaryBitTable.fits(v[0], v[1])
        && !(support.options.lcg()
            && !functionOfOneColumn(v, t)
            && LcgSolver.compressedTableClauses(v, t))) {
      support.pose(new BinaryBitTable(v[0], v[1], t));
      return;
    }
    // Merging the tuples that differ in one column only (-Djacop.table=star into *, or =sets into
    // sets of values) shrinks the tables that MiniZinc expanded from short tables, but it measured
    // slower overall on the FlatZinc benchmarks, so it is off by default.
    String mode = System.getProperty("jacop.table", "plain");
    Restriction[][] compressed =
        "plain".equals(mode) ? null : TableCompressor.compress(v, t, "sets".equals(mode));
    if (compressed != null && compressed.length < t.length) {
      support.pose(new HybridTable(v, compressed));
    } else if (tableByTuples.containsKey(t)) {
      HybridTable same = tableByTuples.get(t);
      HybridTable table = same == null ? new HybridTable(v, t) : new HybridTable(v, same);
      tableByTuples.put(t, table);
      support.pose(table);
    } else {
      support.pose(new HybridTable(v, t));
    }
  }

  /**
   * How inverse(x, x) over n variables is posted, set by the system property {@code
   * org.jacop.fz.symmetricAlldifferent}: {@code matching} (the default) for a {@link
   * SymmetricAlldifferent} that channels x[i] = j with x[j] = i and fails when no perfect matching
   * exists, {@code domain} for the domain consistent one, {@code false} for Assignment, which is
   * also used above 1000 variables. On the MiniZinc Challenge models with inverse(x, x) (p1f,
   * elitserien) the domain consistent one searched the same number of nodes and was a quarter
   * slower.
   *
   * @param n the number of variables
   * @return matching, domain or false
   */
  static String symmetricAlldifferent(int n) {
    return n > 1000
        ? "false"
        : System.getProperty("org.jacop.fz.symmetricAlldifferent", "matching");
  }

  private static boolean sameVariables(IntVar[] a, IntVar[] b) {
    for (int i = 0; i < a.length; i++) {
      if (a[i] != b[i] && !(a[i].singleton() && b[i].singleton() && a[i].value() == b[i].value())) {
        return false;
      }
    }
    return true;
  }

  void gen_jacop_assignment(SimpleNode node) {
    IntVar[] f = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] invf = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int indexF = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int indexInvf = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));

    // inverse functions are bijections, so index sets of different sizes cannot be satisfied
    if (f.length != invf.length) {
      throw Store.failException;
    }
    // and each of f and invf takes distinct values, so a variable repeated in one of them cannot
    // be satisfied (the implied Alldistinct under ::domain rejects such a list)
    checkForDuplicateVariables(f);
    checkForDuplicateVariables(invf);

    // inverse(x, x) is symmetric all different, a perfect matching of the variables
    String symmetric = symmetricAlldifferent(f.length);
    if (indexF == indexInvf && sameVariables(f, invf) && !"false".equals(symmetric)) {
      support.pose(new SymmetricAlldifferent(f, indexF, "domain".equals(symmetric)));
      return;
    }

    // we do not not pose Assignment directly because of possible inconsistency with its
    // initialization; we collect all constraints and pose them at the end when all other
    // constraints are posed

    if (support.domainConsistency
        && !support.options
            .getBoundConsistency()) { // we add additional implied constraint if domain consistency
      // is
      // required
      support.addImpliedAlldistinct(f);
    }

    support.delayedConstraints.add(new Assignment(f, invf, indexF, indexInvf));
  }

  /**
   * Builds a DFA with the given number of states, initial state, and final states.
   *
   * @param stateCount the number of states
   * @param q0 the initial state (1-based)
   * @param finalStates the set of final states (1-based)
   * @return a pair of [Fsm dfa, FsmState[] states]
   */
  private static Object[] buildDfaStructure(int stateCount, int q0, IntDomain finalStates) {
    Fsm dfa = new Fsm();
    FsmState[] s = new FsmState[stateCount];
    for (int i = 0; i < s.length; i++) {
      s[i] = new FsmState();
      dfa.allStates.add(s[i]);
    }
    dfa.initState = s[q0 - 1];
    ValueEnumeration finalStateEnum = finalStates.valueEnumeration();
    while (finalStateEnum.hasMoreElements()) {
      dfa.finalStates.add(s[finalStateEnum.nextElement() - 1]);
    }
    return new Object[] {dfa, s};
  }

  /**
   * Adds transitions from a condition map to a state.
   *
   * @param state the source state
   * @param condition the map of next-state index to transition domain
   * @param states the array of all states
   */
  private static void addTransitionsFromCondition(
      FsmState state, Map<Integer, IntDomain> condition, FsmState[] states) {
    for (Map.Entry<Integer, IntDomain> e : condition.entrySet()) {
      state.transitions.add(new FsmTransition(e.getValue(), states[e.getKey()]));
    }
  }

  /**
   * Adds a transition value to the condition map, merging into existing domains.
   *
   * @param condition the condition map
   * @param nextState the next state index
   * @param transitionValue the transition value
   */
  private static void addTransitionValue(
      Map<Integer, IntDomain> condition, int nextState, int transitionValue) {
    if (condition.containsKey(nextState)) {
      IntervalDomain c = (IntervalDomain) condition.get(nextState);
      c.addLastElement(transitionValue);
      condition.put(nextState, c);
    } else {
      condition.put(nextState, new IntervalDomain(transitionValue, transitionValue));
    }
  }

  // the automata of the regular constraints by their description, so that the regular constraints
  // over one automaton share it and its layered graph (200 regulars over a 500-state automaton
  // built 200 automata and graphs, 1.5 GB)
  private final Map<List<Object>, Fsm> automata = new HashMap<>();

  private Fsm automaton(List<Object> description, java.util.function.Supplier<Fsm> build) {
    return automata.computeIfAbsent(description, k -> build.get());
  }

  // an array of ints compared by its contents
  private record IntArrayKey(int[] values) {
    @Override
    public boolean equals(Object o) {
      return o instanceof IntArrayKey(int[] other) && Arrays.equals(values, other);
    }

    @Override
    public int hashCode() {
      return Arrays.hashCode(values);
    }

    @Override
    public String toString() {
      return Arrays.toString(values);
    }
  }

  // an automaton over no variable accepts the empty word only: it holds when the start state is
  // final and fails otherwise; true when the sequence is empty, so nothing is left to post
  private static boolean emptyWord(IntVar[] x, int q0, IntDomain finalStates) {
    if (x.length > 0) {
      return false;
    }
    if (!finalStates.contains(q0)) {
      throw Store.failException;
    }
    return true;
  }

  void gen_jacop_regular(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int numStates = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int alphabetSize = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int[] d = support.getIntArray((SimpleNode) node.jjtGetChild(3));
    int q0 = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(4));
    IntDomain F = support.getSetLiteral(node, 5);
    int minIndex = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(6));

    if (emptyWord(x, q0, F)) {
      return;
    }

    // ---- KK, 2018-07-27
    // regular must not have duplicated variables; we create all
    // different variables and equality constraints here
    IntVar[] xx = removeDuplicates(x);

    Fsm dfa =
        automaton(
            List.of("dfa", numStates, alphabetSize, new IntArrayKey(d), q0, F.toString(), minIndex),
            () -> {
              Object[] dfaParts = buildDfaStructure(numStates, q0, F);
              Fsm built = (Fsm) dfaParts[0];
              FsmState[] s = (FsmState[]) dfaParts[1];

              for (int i = 0; i < numStates; i++) {
                // mapping current -> next & transition condition
                Map<Integer, IntDomain> condition = new HashMap<>();
                for (int j = 0; j < alphabetSize; j++) {
                  if (d[i * alphabetSize + j] != 0) {
                    addTransitionValue(condition, d[i * alphabetSize + j] - 1, j + minIndex);
                  }
                }
                addTransitionsFromCondition(s[i], condition, s);
              }

              return built;
            });

    support.delayedConstraints.add(new Regular(dfa, xx).shareGraph());
  }

  void gen_jacop_cost_regular(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int numStates = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int alphabetSize = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int[] d = support.getIntArray((SimpleNode) node.jjtGetChild(3));
    int q0 = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(4));
    IntDomain finalSet = support.getSetLiteral(node, 5);
    int[] c = support.getIntArray((SimpleNode) node.jjtGetChild(6));
    IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(7));

    // the constraint must not have duplicated variables, nor the cost among them
    IntVar[] xx = removeDuplicates(x);
    for (int i = 0; i < xx.length; i++) {
      if (xx[i] == cost && !cost.singleton()) {
        IntVar tmp = new IntVar(store, cost.min(), cost.max());
        support.pose(new XeqY(cost, tmp));
        xx[i] = tmp;
      }
    }

    // MiniZinc numbers states from 1 and values from 1; state 0 is the failing state
    int[][] transition = new int[numStates][alphabetSize];
    int[][] costs = new int[numStates][alphabetSize];
    for (int q = 0; q < numStates; q++) {
      for (int j = 0; j < alphabetSize; j++) {
        transition[q][j] = d[q * alphabetSize + j] - 1;
        costs[q][j] = c[q * alphabetSize + j];
      }
    }
    int[] finalStates = new int[finalSet.getSize()];
    int k = 0;
    for (ValueEnumeration e = finalSet.valueEnumeration(); e.hasMoreElements(); ) {
      finalStates[k++] = e.nextElement() - 1;
    }

    support.delayedConstraints.add(
        new CostRegular(xx, transition, 1, q0 - 1, finalStates, costs, cost));
  }

  /**
   * Posts regular_nfa: d is the flattened array of the sets of next states, with rows indexed by
   * states from minState and columns by symbols from minSymbol; only the symbols in S are allowed.
   * Regular accepts several transitions from a state with the same symbol.
   */
  void gen_jacop_regular_nfa(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int numStates = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntDomain symbols = support.getSetLiteral(node, 2);
    IntDomain[] d = support.getSetArray((SimpleNode) node.jjtGetChild(3));
    int q0 = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(4));
    IntDomain finalStates = support.getSetLiteral(node, 5);
    int minState = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(6));
    int minSymbol = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(7));
    int columns = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(8));

    if (emptyWord(x, q0, finalStates)) {
      return;
    }

    IntVar[] xx = removeDuplicates(x);

    Fsm nfa =
        automaton(
            List.of(
                "nfa",
                numStates,
                symbols.toString(),
                Arrays.toString(d),
                q0,
                finalStates.toString(),
                minState,
                minSymbol,
                columns),
            () -> {
              Object[] dfaParts =
                  buildDfaStructure(numStates, q0, finalStates.intersect(1, numStates));
              Fsm built = (Fsm) dfaParts[0];
              FsmState[] s = (FsmState[]) dfaParts[1];

              for (int q = 1; q <= numStates; q++) {
                int row = q - minState;
                if (row < 0 || (row + 1) * columns > d.length) {
                  continue;
                }
                Map<Integer, IntDomain> condition = new HashMap<>();
                for (int j = 0; j < columns; j++) {
                  int symbol = minSymbol + j;
                  if (!symbols.contains(symbol)) {
                    continue;
                  }
                  ValueEnumeration next = d[row * columns + j].valueEnumeration();
                  while (next.hasMoreElements()) {
                    int nextState = next.nextElement();
                    if (nextState >= 1 && nextState <= numStates) {
                      addTransitionValue(condition, nextState - 1, symbol);
                    }
                  }
                }
                addTransitionsFromCondition(s[q - 1], condition, s);
              }

              return built;
            });

    support.delayedConstraints.add(new Regular(nfa, xx).shareGraph());
  }

  void gen_jacop_cost_mdd(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] level = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] from = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    IntDomain[] label = support.getSetArray((SimpleNode) node.jjtGetChild(3));
    int[] edgeCost = support.getIntArray((SimpleNode) node.jjtGetChild(4));
    int[] to = support.getIntArray((SimpleNode) node.jjtGetChild(5));
    IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(6));

    failOnEmptyWord(x);
    // the layered graph must not have duplicated variables, nor the cost among them
    IntVar[] xx = removeDuplicates(x);
    for (int i = 0; i < xx.length; i++) {
      if (xx[i] == cost && !cost.singleton()) {
        IntVar tmp = new IntVar(store, cost.min(), cost.max());
        support.pose(new XeqY(cost, tmp));
        xx[i] = tmp;
      }
    }

    support.delayedConstraints.add(new CostMdd(xx, level, from, label, edgeCost, to, cost));
  }

  void gen_jacop_scenario_chance(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] a = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] b = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int[] prob = support.getIntArray((SimpleNode) node.jjtGetChild(3));
    int den = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(4));
    int alpha = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(5));
    IntVar[] ok = support.getVarArray((SimpleNode) node.jjtGetChild(6));

    if (b.length != prob.length
        || ok.length != b.length && ok.length != 0
        || a.length != (long) b.length * x.length) {
      throw new IllegalArgumentException(
          "jacop_scenario_chance needs "
              + b.length
              + " scenarios of "
              + x.length
              + " coefficients, got "
              + a.length);
    }
    long[] weights = new long[prob.length];
    for (int s = 0; s < prob.length; s++) {
      weights[s] = prob[s];
    }
    ProbArith.checkProbabilities(weights, den, false);
    int[][] rows = new int[b.length][];
    for (int s = 0; s < b.length; s++) {
      rows[s] = Arrays.copyOfRange(a, s * x.length, (s + 1) * x.length);
    }
    List<IntVar> xs = Arrays.asList(x);
    for (int s = 0; s < ok.length; s++) {
      if (xs.contains(ok[s]) || Arrays.asList(ok).subList(0, s).contains(ok[s])) {
        // ScenarioChance needs its indicators apart from x and from each other
        IntVar copy = new IntVar(store, ok[s].dom().cloneLight());
        support.pose(new XeqY(ok[s], copy));
        ok[s] = copy;
      }
    }
    support.delayedConstraints.add(
        new ScenarioChance(x, rows, b, weights, alpha, ok.length == 0 ? null : ok));
  }

  void gen_jacop_chance_sum(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] value = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] prob = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int k = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    int den = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(4));
    IntVar c = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(5));
    int alpha = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(6));

    if (k <= 0 || value.length != prob.length || value.length != (long) k * x.length) {
      throw new IllegalArgumentException(
          "jacop_chance_sum needs " + x.length + " rows of " + k + " values, got " + value.length);
    }
    Dist[] w = new Dist[x.length];
    for (int i = 0; i < x.length; i++) {
      long[] p = new long[k];
      for (int j = 0; j < k; j++) {
        p[j] = prob[i * k + j];
      }
      w[i] = new Dist(Arrays.copyOfRange(value, i * k, (i + 1) * k), p, den);
    }
    if (Arrays.asList(x).contains(c)) {
      // ChanceSum needs a capacity apart from the loads
      IntVar copy = new IntVar(store, c.dom().cloneLight());
      support.pose(new XeqY(c, copy));
      c = copy;
    }
    support.delayedConstraints.add(new ChanceSum(x, w, c, alpha, den));
  }

  void gen_jacop_chance_table(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] scopeLen = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] scopeFlat = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int[] rows = support.getIntArray((SimpleNode) node.jjtGetChild(3));
    int[] tupleFlat = support.getIntArray((SimpleNode) node.jjtGetChild(4));
    int[] scenLen = support.getIntArray((SimpleNode) node.jjtGetChild(5));
    int[] scenFlat = support.getIntArray((SimpleNode) node.jjtGetChild(6));
    int[] prob = support.getIntArray((SimpleNode) node.jjtGetChild(7));
    IntVar p = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(8));

    if (scopeLen.length != rows.length || scenLen.length != prob.length) {
      throw new IllegalArgumentException("jacop_chance_table: arrays of different lengths");
    }
    checkChanceTable(x.length, scopeLen, scopeFlat, rows, tupleFlat, scenLen, scenFlat, prob);
    int[][] scopes = new int[rows.length][];
    int[][][] tuples = new int[rows.length][][];
    int at = 0;
    int tupleAt = 0;
    for (int t = 0; t < rows.length; t++) {
      scopes[t] = new int[scopeLen[t]];
      for (int k = 0; k < scopeLen[t]; k++) {
        scopes[t][k] = scopeFlat[at++] - 1;
      }
      tuples[t] = new int[rows[t]][];
      for (int r = 0; r < rows[t]; r++) {
        tuples[t][r] = Arrays.copyOfRange(tupleFlat, tupleAt, tupleAt + scopeLen[t]);
        tupleAt += scopeLen[t];
      }
    }
    int[][] scenarios = new int[scenLen.length][];
    long[] weights = new long[prob.length];
    at = 0;
    for (int s = 0; s < scenLen.length; s++) {
      scenarios[s] = new int[scenLen[s]];
      for (int k = 0; k < scenLen[s]; k++) {
        scenarios[s][k] = scenFlat[at++] - 1;
      }
      weights[s] = prob[s];
    }
    if (at != scenFlat.length || tupleAt != tupleFlat.length) {
      throw new IllegalArgumentException("jacop_chance_table: arrays of the wrong length");
    }
    IntVar[] narrow = clampedToTuples(x, scopes, tuples);
    support.delayedConstraints.add(
        new ChanceTable(narrow, scopes, tuples, scenarios, weights, apartFrom(x, p)));
  }

  // ChanceTable keeps its variables as value flags and takes none of more than 2^20 values; such a
  // variable (an unbounded var int) is replaced by max(lo - 1, min(x, hi + 1)) over the range
  // lo..hi
  // of its tuple values, which keeps every value of a tuple and sends all others to lo - 1 or hi +
  // 1
  private IntVar[] clampedToTuples(IntVar[] x, int[][] scopes, int[][][] tuples) {
    IntVar[] result = x.clone();
    Map<IntVar, IntVar> clamped = new IdentityHashMap<>();
    for (int i = 0; i < x.length; i++) {
      IntVar v = x[i];
      if ((long) v.max() - v.min() < 1 << 20) {
        continue;
      }
      IntVar c = clamped.get(v);
      if (c == null) {
        long lo = 0;
        long hi = 0;
        boolean any = false;
        for (int f = 0; f < scopes.length; f++) {
          for (int k = 0; k < scopes[f].length; k++) {
            if (x[scopes[f][k]] == v) {
              for (int[] t : tuples[f]) {
                lo = any ? Math.min(lo, t[k]) : t[k];
                hi = any ? Math.max(hi, t[k]) : t[k];
                any = true;
              }
            }
          }
        }
        lo = Math.max(lo - 1, v.min());
        hi = Math.min(hi + 1, v.max());
        IntVar low = new IntVar(store, (int) Math.min(v.min(), hi), (int) hi);
        support.pose(new Min(new IntVar[] {v, support.dictionary.getConstant((int) hi)}, low));
        c = new IntVar(store, (int) lo, (int) Math.max(lo, hi));
        support.pose(new Max(new IntVar[] {low, support.dictionary.getConstant((int) lo)}, c));
        clamped.put(v, c);
      }
      result[i] = c;
    }
    return result;
  }

  // the lengths and indices that chance_table asserts, checked before the arrays are cut by them
  private static void checkChanceTable(
      int n,
      int[] scopeLen,
      int[] scopeFlat,
      int[] rows,
      int[] tupleFlat,
      int[] scenLen,
      int[] scenFlat,
      int[] prob) {
    long scopes = 0;
    long tuples = 0;
    for (int t = 0; t < rows.length; t++) {
      if (scopeLen[t] < 0 || rows[t] < 0) {
        throw new IllegalArgumentException("jacop_chance_table: arrays of the wrong length");
      }
      scopes += scopeLen[t];
      tuples += (long) scopeLen[t] * rows[t];
    }
    long scenarios = 0;
    for (int s : scenLen) {
      if (s < 0) {
        throw new IllegalArgumentException("jacop_chance_table: arrays of the wrong length");
      }
      scenarios += s;
    }
    if (scopes != scopeFlat.length || tuples != tupleFlat.length || scenarios != scenFlat.length) {
      throw new IllegalArgumentException("jacop_chance_table: arrays of the wrong length");
    }
    boolean inRange =
        Arrays.stream(scopeFlat).allMatch(i -> i >= 1 && i <= n)
            && Arrays.stream(scenFlat).allMatch(t -> t >= 1 && t <= rows.length)
            && Arrays.stream(prob).allMatch(p -> p >= 0);
    if (!inRange) {
      throw new IllegalArgumentException(
          "jacop_chance_table: a position, a table index or a weight is out of range");
    }
  }

  void gen_jacop_prob_mdd(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] levelVar = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] levelDen = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int[] levelSize = support.getIntArray((SimpleNode) node.jjtGetChild(3));
    int[] nodeEdges = support.getIntArray((SimpleNode) node.jjtGetChild(4));
    int[] edgeLabel = support.getIntArray((SimpleNode) node.jjtGetChild(5));
    int[] edgeTo = support.getIntArray((SimpleNode) node.jjtGetChild(6));
    int scale = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(7));
    IntVar p = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(8));

    int[] var = new int[levelVar.length];
    for (int l = 0; l < var.length; l++) {
      var[l] = levelVar[l] - 1;
    }
    int[] target = new int[edgeTo.length];
    for (int e = 0; e < target.length; e++) {
      target[e] = edgeTo[e] - 1;
    }
    support.delayedConstraints.add(
        new ProbMdd(
            x, var, levelDen, levelSize, nodeEdges, edgeLabel, target, scale, apartFrom(x, p)));
  }

  // p itself when it is not in x, else a copy of it: ChanceTable and ProbMdd need p apart from
  // their decisions, and an equal constant of x and p is one variable of the dictionary
  private IntVar apartFrom(IntVar[] x, IntVar p) {
    if (!Arrays.asList(x).contains(p)) {
      return p;
    }
    IntVar copy = new IntVar(store, p.dom().cloneLight());
    support.pose(new XeqY(p, copy));
    return copy;
  }

  // the root (node 1) of a diagram is not its terminal (node 0), so no diagram accepts the empty
  // word, as the MiniZinc standard library reads mdd, mdd_nondet and cost_mdd on an empty x
  private static void failOnEmptyWord(IntVar[] x) {
    if (x.length == 0) {
      throw Store.failException;
    }
  }

  void gen_jacop_mdd(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] level = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] from = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    IntDomain[] label = support.getSetArray((SimpleNode) node.jjtGetChild(3));
    int[] to = support.getIntArray((SimpleNode) node.jjtGetChild(4));

    failOnEmptyWord(x);
    // a diagram that is exactly a sum of its variables equal to a constant is posted as that sum
    // (XCSP MagicSquare-mdd); --proof keeps the diagram
    if (MddLinearSum.enabled() && support.options.proof() == null) {
      Long s = MddLinearSum.sum(x, level, from, label, to);
      if (s != null && s >= IntDomain.MIN_INT && s <= IntDomain.MAX_INT) {
        support.pose(new SumInt(x, "==", support.dictionary.getConstant(s.intValue())));
        return;
      }
    }

    ExtensionalSupportMdd.checkDiagram(x.length, level, from, label, to);
    if (wideMddLabels(label)) {
      mddByEdges(x, level, from, label, to);
      return;
    }
    // the layered graph must not have duplicated variables
    support.delayedConstraints.add(
        new ExtensionalSupportMdd(removeDuplicates(x), level, from, label, to));
  }

  // true when the labels hold more than org.jacop.fz.mddWideLabels values (default 2^20, read for
  // each model) beyond one per edge: the layered graph has an edge for each value of a label, also
  // outside the domain of its variable, so a label 0..10^8 ran out of memory and a label of a few
  // million values overflowed the edge counts of its nodes
  private static boolean wideMddLabels(IntDomain[] label) {
    long values = 0;
    for (IntDomain l : label) {
      values += l.getSize();
    }
    return values - label.length > Long.getLong("org.jacop.fz.mddWideLabels", 1L << 20);
  }

  // a taken node has one of the given edges taken: node <= sum of edges
  private void nodeSupport(BooleanVar node, List<IntVar> edges) {
    if (edges.isEmpty()) {
      node.domain.in(store.level, node, 0, 0);
      return;
    }
    IntVar[] vars = edges.toArray(new IntVar[edges.size() + 1]);
    vars[edges.size()] = node;
    int[] weights = new int[vars.length];
    Arrays.fill(weights, 1);
    weights[edges.size()] = -1;
    support.pose(new LinearInt(vars, weights, ">=", 0));
  }

  /**
   * It posts a jacop_mdd as a path of one node per level from the root (node 1) to the terminal
   * (node 0) along one edge per level, as the MiniZinc standard library decomposes mdd: an edge is
   * taken only from and to taken nodes and with the value of its level's variable in its label, and
   * a taken node has a taken edge in and out. Once the variables are fixed, a fixpoint leaves a
   * node open only with open edges in and out, so a path from the root exists and the edge and node
   * variables need no search. Its size does not depend on the number of values of the labels.
   */
  private void mddByEdges(IntVar[] x, int[] level, int[] from, IntDomain[] label, int[] to) {
    int levels = x.length;
    int nodes = level.length;
    if (levels == 0) {
      // the empty word is accepted when the root is the terminal
      return;
    }
    BooleanVar[] node = new BooleanVar[nodes + 1];
    List<List<IntVar>> nodesOfLevel = new ArrayList<>();
    List<List<IntVar>> edgesOfLevel = new ArrayList<>();
    List<List<IntDomain>> labelsOfLevel = new ArrayList<>();
    IntDomain[] valuesOfLevel = new IntDomain[levels];
    List<List<IntVar>> in = new ArrayList<>();
    List<List<IntVar>> out = new ArrayList<>();
    for (int n = 0; n <= nodes; n++) {
      in.add(new ArrayList<>());
      out.add(new ArrayList<>());
    }
    for (int i = 0; i < levels; i++) {
      nodesOfLevel.add(new ArrayList<>());
      edgesOfLevel.add(new ArrayList<>());
      labelsOfLevel.add(new ArrayList<>());
      valuesOfLevel[i] = new IntervalDomain();
    }
    for (int n = 1; n <= nodes; n++) {
      if (level[n - 1] >= 1 && level[n - 1] <= levels) {
        node[n] = new BooleanVar(store);
        nodesOfLevel.get(level[n - 1] - 1).add(node[n]);
      }
    }
    node[1].domain.in(store.level, node[1], 1, 1);
    for (int e = 0; e < from.length; e++) {
      int i = level[from[e] - 1] - 1;
      IntDomain values = label[e].intersect(x[i].domain);
      if (values.isEmpty() || (i == 0 && from[e] != 1)) {
        // no value of the variable, or an edge from a second root, which the layered graph skips
        continue;
      }
      BooleanVar edge = new BooleanVar(store);
      edgesOfLevel.get(i).add(edge);
      labelsOfLevel.get(i).add(values);
      valuesOfLevel[i].unionAdapt(values);
      support.pose(new XlteqY(edge, node[from[e]]));
      out.get(from[e]).add(edge);
      if (to[e] != 0) {
        support.pose(new XlteqY(edge, node[to[e]]));
        in.get(to[e]).add(edge);
      }
      support.pose(new Implies(edge, new In(x[i], values)));
    }
    for (int n = 1; n <= nodes; n++) {
      if (node[n] != null) {
        nodeSupport(node[n], out.get(n));
        if (n != 1) {
          nodeSupport(node[n], in.get(n));
        }
      }
    }
    IntVar one = support.dictionary.getConstant(1);
    for (int i = 0; i < levels; i++) {
      if (edgesOfLevel.get(i).isEmpty()) {
        // no edge leaves this level
        throw Store.failException;
      }
      x[i].domain.in(store.level, x[i], valuesOfLevel[i]);
      support.pose(new SumBool(nodesOfLevel.get(i), "==", one));
      support.pose(new SumBool(edgesOfLevel.get(i), "==", one));
      valueSupport(x[i], edgesOfLevel.get(i), labelsOfLevel.get(i));
    }
  }

  /**
   * The variable of a level takes a value only in the label of an open edge of its level. The
   * values of the labels are cut into pieces covered by the same edges, and a piece is removed once
   * the edges that cover it are closed: without it a value lost its support only when the search
   * tried it, and two open edges with interleaved labels made the search walk every value between
   * them. The pieces are as many as the ends of the intervals of the labels.
   */
  private void valueSupport(IntVar x, List<IntVar> edges, List<IntDomain> labels) {
    if (edges.size() < 2) {
      // the one edge is taken and its implication prunes x
      return;
    }
    TreeSet<Long> ends = new TreeSet<>();
    for (IntDomain label : labels) {
      IntervalEnumeration intervals = label.intervalEnumeration();
      while (intervals.hasMoreElements()) {
        Interval interval = intervals.nextElement();
        ends.add((long) interval.min());
        ends.add((long) interval.max() + 1);
      }
    }
    Map<BitSet, IntervalDomain> pieces = new LinkedHashMap<>();
    Long start = null;
    for (Long end : ends) {
      if (start != null) {
        BitSet cover = new BitSet();
        for (int e = 0; e < labels.size(); e++) {
          if (labels.get(e).contains(start.intValue())) {
            cover.set(e);
          }
        }
        if (!cover.isEmpty() && cover.cardinality() < edges.size()) {
          pieces
              .computeIfAbsent(cover, k -> new IntervalDomain())
              .unionAdapt(start.intValue(), (int) (end - 1));
        }
      }
      start = end;
    }
    for (Map.Entry<BitSet, IntervalDomain> piece : pieces.entrySet()) {
      BooleanVar in = new BooleanVar(store);
      support.pose(new Reified(new In(x, piece.getValue()), in));
      List<IntVar> cover = new ArrayList<>();
      piece.getKey().stream().forEach(e -> cover.add(edges.get(e)));
      nodeSupport(in, cover);
    }
  }

  void gen_jacop_regular_set(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int numStates = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntDomain S = support.getSetLiteral(node, 2);
    int[] d = support.getIntArray((SimpleNode) node.jjtGetChild(3));
    int q0 = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(4));
    IntDomain F = support.getSetLiteral(node, 5);
    support.getInt((ASTScalarFlatExpr) node.jjtGetChild(6)); // the minimum index, unused

    if (emptyWord(x, q0, F)) {
      return;
    }

    // ---- KK, 2018-07-27
    // regular must not have duplicated variables; we create all
    // different variables and equality constraints here
    IntVar[] xx = removeDuplicates(x);

    Fsm dfa =
        automaton(
            List.of("set", numStates, S.toString(), new IntArrayKey(d), q0, F.toString()),
            () -> {
              Object[] dfaParts = buildDfaStructure(numStates, q0, F);
              Fsm built = (Fsm) dfaParts[0];
              FsmState[] s = (FsmState[]) dfaParts[1];

              for (int i = 0; i < numStates; i++) {
                // mapping current -> next & transition condition
                ValueEnumeration valueTransition = S.valueEnumeration();
                Map<Integer, IntDomain> condition = new HashMap<>();
                for (int j = 0; j < S.getSize(); j++) {
                  int valTran = valueTransition.nextElement();
                  // d holds 1-based next states (0 is the failure state); min_index is the smallest
                  // symbol of the alphabet, not of the states
                  if (d[i * S.getSize() + j] != 0) {
                    addTransitionValue(condition, d[i * S.getSize() + j] - 1, valTran);
                  }
                }
                addTransitionsFromCondition(s[i], condition, s);
              }

              return built;
            });

    support.delayedConstraints.add(new Regular(dfa, xx).shareGraph());
  }

  void gen_jacop_knapsack(SimpleNode node) {
    int[] weights = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    int[] profits = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    IntVar W = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    IntVar P = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(4));

    // Knapsack rejects a quantity that is also the capacity or the profit, and it merges the
    // items of one variable into an item with an int weight and profit; it needs an item and
    // weights and profits times quantities whose sums fit a long
    boolean rows =
        x.length == 0
            || Arrays.stream(x).anyMatch(v -> !v.singleton() && (v == W || v == P))
            || mergedBeyondInt(x, weights)
            || mergedBeyondInt(x, profits)
            || Knapsack.magnitude(weights, profits, x) > Knapsack.MAGNITUDE_LIMIT;
    if (support.knapsackRows != null) {
      // every knapsack is counted, so that the rows are released after the last one; the bounds
      // go before the knapsack, which would otherwise narrow the bounds with each row in turns
      support.knapsackRows.post(weights, profits, x, W, P, !rows && !support.underControl());
    }
    if (rows) {
      support.pose(new LinearInt(x, weights, "==", W));
      support.pose(new LinearInt(x, profits, "==", P));
      return;
    }
    support.pose(
        Knapsack.builder()
            .profits(profits)
            .weights(weights)
            .quantity(x)
            .knapsackCapacity(W)
            .knapsackProfit(P)
            .build()
            // a proof derives the rows of the relaxation, not the prunings of the dynamic program
            .dynamicProgramming(support.options.proof() == null));
  }

  // true when the coefficients of one variable listed several times add up beyond an int
  private static boolean mergedBeyondInt(IntVar[] x, int[] coefficients) {
    Map<IntVar, Long> merged = new IdentityHashMap<>();
    for (int i = 0; i < x.length; i++) {
      long sum = merged.merge(x[i], (long) coefficients[i], Long::sum);
      if (sum != (int) sum) {
        return true;
      }
    }
    return false;
  }

  void gen_jacop_sequence(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntDomain u = support.getSetLiteral(node, 1);
    int q = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int min = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    int max = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(4));

    IntervalDomain setImpl = new IntervalDomain();
    setImpl.addDom(u);

    // Sequence accepts repeated variables and constants (that share one variable)
    DecomposedConstraint<Constraint> c =
        Sequence.builder().list(x).set(setImpl).q(q).min(min).max(max).build();
    support.poseDc(c);
  }

  void gen_jacop_balance(SimpleNode node, boolean squares) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int a = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int b = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));
    int s = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));
    IntVar d = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(4));

    if (x.length == 0) {
      // the sum of no terms is 0 and so is their cost
      if (s != 0) {
        throw Store.failException;
      }
      support.pose(new XeqC(d, 0));
      return;
    }
    if (a == 0) {
      // every term costs g(-b): the sum of x is s and d is n * g(b)
      long term = squares ? (long) b * b : Math.abs((long) b);
      long cost = x.length * term;
      if (term > Long.MAX_VALUE / x.length || cost > IntDomain.MAX_INT) {
        throw Store.failException;
      }
      int[] ones = new int[x.length];
      Arrays.fill(ones, 1);
      support.pose(new LinearInt(x, ones, "==", s));
      support.pose(new XeqC(d, (int) cost));
      return;
    }
    if (a == Integer.MIN_VALUE) {
      balanceOfMultiplierMinValue(x, b, s, d, squares);
      return;
    }
    if (a < 0 && b == Integer.MIN_VALUE) {
      // g(a * v - b) = g(-a * v - 2^31) is above MAX_INT for v <= 0; with y = x - 1 >= 0 it is
      // g(-a * y - (2^31 + a)), whose constant fits an int
      long sum = (long) s - x.length;
      if (sum < 0) {
        throw Store.failException;
      }
      IntVar[] y = new IntVar[x.length];
      for (int i = 0; i < x.length; i++) {
        if (x[i].max() < 1) {
          throw Store.failException;
        }
        y[i] = new IntVar(store, Math.max(0, x[i].min() - 1), x[i].max() - 1);
        support.pose(new XplusCeqZ(y[i], 1, x[i]));
      }
      int shifted = (int) (-(long) Integer.MIN_VALUE + a);
      support.pose(
          squares
              ? new Spread(y, -a, shifted, (int) sum, d)
              : new Deviation(y, -a, shifted, (int) sum, d));
      return;
    }
    if (a < 0) {
      // g(a * v - b) = g(-a * v + b), since g is |.| or the square
      a = -a;
      b = -b;
    }
    // repeated variables and constants are treated as independent, which stays correct
    support.pose(squares ? new Spread(x, a, b, s, d) : new Deviation(x, a, b, s, d));
  }

  // a = -2^31: g(a * v - b) stays within MAX_INT for at most one value v, which every x takes
  private void balanceOfMultiplierMinValue(IntVar[] x, int b, int s, IntVar d, boolean squares) {
    long multiplier = -(long) Integer.MIN_VALUE;
    long target = -(long) b;
    long n = x.length;
    for (long v = Math.floorDiv(target, multiplier);
        v <= Math.floorDiv(target, multiplier) + 1;
        v++) {
      long diff = Math.abs(multiplier * v - target);
      if (diff > IntDomain.MAX_INT || n * v != s) {
        continue;
      }
      long cost = n * (squares ? diff * diff : diff);
      if (cost > IntDomain.MAX_INT) {
        break;
      }
      for (IntVar xi : x) {
        support.pose(new XeqC(xi, (int) v));
      }
      support.pose(new XeqC(d, (int) cost));
      return;
    }
    throw Store.failException;
  }

  void gen_jacop_stretch(SimpleNode node) {
    int[] values = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    int[] min = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] max = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(3));

    // Stretch replaces repeated variables and constants (that share one variable) by copies
    DecomposedConstraint<Constraint> c = new Stretch(values, min, max, x);
    support.poseDc(c);
  }

  void gen_jacop_disjoint(SimpleNode node) {
    SetVar v1 = support.getSetVariable(node, 0);
    SetVar v2 = support.getSetVariable(node, 1);

    support.pose(new AdisjointB(v1, v2));
  }

  void gen_jacop_networkflow(SimpleNode node) {
    int[] arc = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] flow = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] weight = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    int[] balance = support.getIntArray((SimpleNode) node.jjtGetChild(3));
    IntVar cost = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(4));

    // JaCoP's library numbers the nodes from 1, as the positions in the balance array. FlatZinc
    // files compiled with older versions of the library number them from the lowest node in arc.
    if (flow.length == 0) {
      // no arcs: no node sends or receives a flow, and the cost is 0
      if (Arrays.stream(balance).anyMatch(b -> b != 0)) {
        throw Store.failException;
      }
      support.pose(new XeqC(cost, 0));
      return;
    }
    int minNode = Math.min(1, Arrays.stream(arc).min().getAsInt());

    String mode = networkFlowMode();
    boolean fixedWeights = Arrays.stream(weight).allMatch(IntVar::singleton);
    if (fixedWeights && !"global".equals(mode)) {
      networkFlowRows(arc, minNode, flow, weight, balance, cost);
      if ("rows".equals(mode)) {
        return;
      }
    }

    NetworkBuilder net = new NetworkBuilder();

    Node[] netNode = new Node[balance.length];
    for (int i = 0; i < balance.length; i++) {
      netNode[i] = net.addNode("n_" + i, balance[i]);
    }

    for (int i = 0; i < flow.length; i++) {
      net.addArc(
          netNode[arc[2 * i] - minNode], netNode[arc[2 * i + 1] - minNode], weight[i], flow[i]);
    }

    net.setCostVariable(cost);

    if (fixedWeights && !NetworkFlow.balancesFitInt(net.nodeList, net.arcList)) {
      // flows whose sum at a node leaves int overflow the network simplex: the rows alone
      if ("global".equals(mode)) {
        networkFlowRows(arc, minNode, flow, weight, balance, cost);
      }
      return;
    }

    support.pose(new NetworkFlow(net));
  }

  /**
   * How a network flow with fixed weights is posted, by the system property {@code
   * org.jacop.fz.networkFlow}: {@code global} (only {@link NetworkFlow}), {@code rows} (only the
   * flow conservation rows and the cost row, as MiniZinc's standard decomposition), {@code both},
   * or {@code auto} (the default: rows under free search, both otherwise). Under --proof the rows
   * alone. The arc analysis of NetworkFlow (reduced-cost pruning with a shortest path per arc)
   * costs more than it prunes on the small networks of the MiniZinc Challenge mapping problem
   * (sixteen networks of 11 nodes and 36 arcs, about 80 % of the time), and the rows explain better
   * under lazy clause generation. Mapping and nfc 2015-2022, 30 instances at 120 s, two seeds: free
   * search 841 s with the global, 712 s with both, 598 s with the rows (2018 ring_mp3 28-111 s to 7
   * s); default search 945 s, 793 s with the rows, 687 s with both (2016 mesh3x3_mp3 proved in
   * 12-18 s instead of not in 120 s; the rows alone lose 2021 mesh4x4_2, 6-9 s to 51-53 s).
   *
   * @return global, rows or both
   */
  private String networkFlowMode() {
    if (support.options.proof() != null) {
      return "rows";
    }
    String mode = System.getProperty("org.jacop.fz.networkFlow", "auto");
    if ("auto".equals(mode)) {
      return support.options.freeSearch() ? "rows" : "both";
    }
    return mode;
  }

  // --proof: the network flow as its rows, which the OPB model states and a proof derives from:
  // at each node the flow out less the flow in is the balance, and the cost is the weighted sum of
  // the flows. NetworkFlow's reduced-cost pruning has no proof, so the OPB model left it out and
  // the proof stopped (nfc, mapping); the rows prune less but keep the proof.
  private void networkFlowRows(
      int[] arc, int minNode, IntVar[] flow, IntVar[] weight, int[] balance, IntVar cost) {
    List<List<IntVar>> vars = new ArrayList<>();
    List<List<Integer>> coefficients = new ArrayList<>();
    for (int i = 0; i < balance.length; i++) {
      vars.add(new ArrayList<>());
      coefficients.add(new ArrayList<>());
    }
    for (int i = 0; i < flow.length; i++) {
      int from = arc[2 * i] - minNode;
      int to = arc[2 * i + 1] - minNode;
      vars.get(from).add(flow[i]);
      coefficients.get(from).add(1);
      vars.get(to).add(flow[i]);
      coefficients.get(to).add(-1);
    }
    for (int i = 0; i < balance.length; i++) {
      // a node with no arc has no row; its balance must be 0
      if (vars.get(i).isEmpty()) {
        if (balance[i] != 0) {
          throw Store.failException;
        }
        continue;
      }
      support.pose(
          new LinearInt(
              vars.get(i).toArray(new IntVar[0]),
              coefficients.get(i).stream().mapToInt(Integer::intValue).toArray(),
              "==",
              balance[i]));
    }
    IntVar[] terms = Arrays.copyOf(flow, flow.length + 1);
    terms[flow.length] = cost;
    int[] w = new int[flow.length + 1];
    for (int i = 0; i < flow.length; i++) {
      w[i] = weight[i].value();
    }
    w[flow.length] = -1;
    support.pose(new LinearInt(terms, w, "==", 0));
  }

  void gen_jacop_lex_less_int(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    support.pose(new LexOrder(x, y, true));
  }

  void gen_jacop_lex_lesseq_int(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    support.pose(new LexOrder(x, y, false));
  }

  void gen_jacop_all_different_lists(SimpleNode node) {
    IntVar[] a = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int rows = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int n = rows == 0 ? 0 : a.length / rows;

    // row i of the matrix is a[i * n .. i * n + n - 1]
    IntVar[][] x = new IntVar[rows][n];
    for (int i = 0; i < rows; i++) {
      System.arraycopy(a, i * n, x[i], 0, n);
    }
    int[][] except = new int[0][];
    if (node.jjtGetNumChildren() > 2) {
      int[] e = support.getIntArray((SimpleNode) node.jjtGetChild(2));
      except = new int[n == 0 ? 0 : e.length / n][];
      for (int t = 0; t < except.length; t++) {
        except[t] = Arrays.copyOfRange(e, t * n, t * n + n);
      }
    }
    support.pose(new AllDifferentLists(x, except));
  }

  void gen_jacop_lex_chain(SimpleNode node, boolean strict) {
    IntVar[] a = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int vectors = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    if (a.length == 0) {
      // no vectors, or vectors of length 0: all equal, so a strict chain has at most one
      if (strict && vectors > 1) {
        throw Store.failException;
      }
      return;
    }
    int n = a.length / vectors;

    // vector j is column j of the matrix that a lists row by row
    IntVar[][] x = new IntVar[vectors][n];
    for (int i = 0; i < n; i++) {
      for (int j = 0; j < vectors; j++) {
        x[j][i] = a[i * vectors + j];
      }
    }

    support.pose(new LexChain(x, strict));
  }

  void gen_jacop_increasing(SimpleNode node, boolean strict) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));

    // a repeated variable goes to Increasing/Decreasing, which handle it (XltY rejects it)
    if (x.length == 2 && x[0] != x[1]) {
      if (strict) {
        support.pose(new XltY(x[0], x[1]));
      } else {
        support.pose(new XlteqY(x[0], x[1]));
      }
    } else {
      support.pose(new Increasing(x, strict));
    }
    // decompoistion possible
  }

  void gen_jacop_decreasing(SimpleNode node, boolean strict) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));

    // a repeated variable goes to Increasing/Decreasing, which handle it (XltY rejects it)
    if (x.length == 2 && x[0] != x[1]) {
      if (strict) {
        support.pose(new XltY(x[1], x[0]));
      } else {
        support.pose(new XlteqY(x[1], x[0]));
      }
    } else {
      support.pose(new Decreasing(x, strict));
    }
    // decompoistion possible
  }

  void gen_jacop_value_precede_int(SimpleNode node) {
    int s = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(0));
    int t = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(2));

    // no duplicated variables allowed in ValuePrecede and
    // we create a new vector with different variables
    IntVar[] xs = removeDuplicates(x);

    support.pose(new ValuePrecede(s, t, xs));
  }

  void gen_jacop_value_precede_chain_int(SimpleNode node) {
    int[] c = support.getIntArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    if (c.length > 1) {
      // a later occurrence of a variable equals its first one and adds nothing to the
      // precedences, so only first occurrences are kept
      IntVar[] xs = Arrays.stream(x).distinct().toArray(IntVar[]::new);

      if (Arrays.stream(c).distinct().count() < c.length) {
        // MiniZinc's decomposition is value_precede(c[i - 1], c[i], x) for each i, whatever the
        // values: with a repeated value the chain is that conjunction (c[i - 1] = c[i] keeps the
        // value out of x)
        for (int i = 1; i < c.length; i++) {
          support.pose(new ValuePrecede(c[i - 1], c[i], xs));
        }
        return;
      }

      // c[i] takes the role of i and other values the role of 0 (Gange and Stuckey): one domain
      // consistent propagator for the whole chain instead of pairwise ValuePrecede
      support.pose(new SeqPrecedeChain(xs, c));
    }
  }

  void gen_jacop_seq_precede_chain_int(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));

    // keep only **unique** variables in the original order
    ArrayList<IntVar> xx = new ArrayList<>();
    HashSet<IntVar> varSet = new HashSet<>();
    for (IntVar intVar : x) {
      if (!varSet.contains(intVar)) {
        xx.add(intVar);
        varSet.add(intVar);
      }
    }
    IntVar[] xs = xx.toArray(new IntVar[0]);

    support.pose(new SeqPrecedeChain(xs));
  }

  void gen_jacop_inter_distance(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int p = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));

    if (p > 0 && x.length > 1) {
      support.pose(new InterDistance(x, p));
    }
  }

  void gen_jacop_multi_inter_distance(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int m = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(1));
    int p = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(2));

    if (m < 0) {
      // no window, not even an empty one, holds fewer than 0 starts
      throw Store.failException;
    }
    if (p <= 0 || x.length <= m) {
      return;
    }
    if (m < 1) {
      // every start is in its own window
      throw Store.failException;
    }
    support.pose(m == 1 ? new InterDistance(x, p) : new MultiInterDistance(x, m, p));
  }

  void gen_jacop_sort(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));

    if (x.length != y.length) {
      throw Store.failException;
    }
    support.pose(new Sort(x, y));
  }

  void gen_jacop_sort_permutation(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] y = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] z = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    int offset = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));

    if (x.length != y.length || x.length != z.length) {
      throw Store.failException;
    }
    support.pose(new Sort(x, y, z, offset));
  }

  void gen_jacop_bin_packing(SimpleNode node) {
    IntVar[] bin = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] capacity = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int[] w = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int minBin = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));

    // ---- KK, 2023-06-21
    // binpacking must not have duplicated variables there
    // could be constants that have the same value and
    // are duplicated.
    IntVar[] cc = removeDuplicates(capacity);

    support.delayedConstraints.add(support.binPackingCardinality.binPacking(bin, cc, w, minBin));
    support.binPackingCliques.add(bin, cc, w, minBin);
    support.binPackingPermutations.add(bin, cc, w, minBin);
    if (binPackingSums()) {
      support.addLoadSums(bin, cc, w, minBin);
    }
    if (BIN_LOADS_DEFINED && !support.dictionary.isSearchAnnotated()) {
      markLoadsDefined(bin, cc);
    }
  }

  /**
   * Whether the loads of a bin packing are also posted as sums of the items in each bin, from the
   * system property {@code org.jacop.fz.binPackingSums}: {@code lcg} (the default) under lazy
   * clause generation, {@code true} always, {@code false} never. Binpacking explains a load bound
   * or a removed bin by the bins of many items at once (97 atoms per reason on MZNC 2017
   * steelmillslab bench_19_5); the sum of a bin, over a 0/1 variable per item that says the item is
   * in it, gives the learnt clauses those 0/1 variables and lifted linear reasons. With the sums
   * beside Binpacking, bench_19_5 under a fixed search reaches its optimum 0 in 103 s, where
   * Binpacking alone stays at 28 and the decomposition alone at 13 after 120 s. The sums are the
   * load decomposition that P. Shaw, "A constraint for bin packing", CP 2004, strengthens.
   */
  private boolean binPackingSums() {
    String mode = System.getProperty("org.jacop.fz.binPackingSums", "lcg").toLowerCase();
    return "true".equals(mode) || "lcg".equals(mode) && support.options.lcg();
  }

  // the loads of a bin packing follow from the bins of its items: free search branches on them
  // last, and LNS relaxes the bins only. The balanced academic curriculum of XCSP 2026 (BACPj,
  // 500 courses in 100 periods of at least 2 courses) translated without defines_var annotations
  // branched on the credit loads, the variables of its sum-of-squares objective, and found no
  // solution in 240 s; on the bins the first solution comes in a second. Only in a model without
  // a search annotation: the MiniZinc Challenge models carry one, and on gbac at 600 s with -f
  // the loads defined made 6 of 19 objectives worse and 1 better
  static final boolean BIN_LOADS_DEFINED =
      !FALSE.equals(System.getProperty("org.jacop.fz.binPackingLoadsDefined"));

  private void markLoadsDefined(IntVar[] bin, IntVar[] load) {
    Set<IntVar> bins = Collections.newSetFromMap(new IdentityHashMap<>());
    bins.addAll(Arrays.asList(bin));
    for (IntVar l : load) {
      if (!l.singleton() && !bins.contains(l)) {
        support.dictionary.addDefinedVar(l);
      }
    }
  }

  void gen_jacop_bin_packing_capacity(SimpleNode node) {
    IntVar[] bin = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    int[] capacity = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] w = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int minBin = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(3));

    IntVar[] load = new IntVar[capacity.length];
    for (int i = 0; i < load.length; i++) {
      if (capacity[i] < 0) {
        // even an empty bin exceeds a negative capacity
        throw Store.failException;
      }
      // a capacity beyond JaCoP's range binds only when the items that may go into the bin can
      // weigh more: up to their weight it is no constraint, and above the range it is noted
      long reachable = 0;
      for (int k = 0; k < bin.length; k++) {
        long b = (long) minBin + i;
        if (w[k] > 0 && b <= Integer.MAX_VALUE && bin[k].domain.contains((int) b)) {
          reachable += w[k];
        }
      }
      int cap = capacity[i];
      if (cap > IntDomain.MAX_INT) {
        if (reachable <= IntDomain.MAX_INT) {
          cap = (int) reachable;
        } else {
          support.dictionary.getModelConstant(cap);
          cap = IntDomain.MAX_INT;
        }
      }
      load[i] = new IntVar(store, 0, cap);
    }

    support.delayedConstraints.add(support.binPackingCardinality.binPacking(bin, load, w, minBin));
    support.binPackingCliques.add(bin, load, w, minBin);
    support.binPackingPermutations.add(bin, load, w, minBin);
  }

  void gen_jacop_float_maximum(SimpleNode node) {
    FloatVar p2 = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    FloatVar[] p1 = support.getFloatVarArray((SimpleNode) node.jjtGetChild(0));

    support.pose(new org.jacop.floats.constraints.Max(support.decimalConstants(p1), p2));
  }

  void gen_jacop_float_minimum(SimpleNode node) {
    FloatVar p2 = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(1));
    FloatVar[] p1 = support.getFloatVarArray((SimpleNode) node.jjtGetChild(0));

    support.pose(new org.jacop.floats.constraints.Min(support.decimalConstants(p1), p2));
  }

  void gen_jacop_geost(SimpleNode node) {
    restrictKindsToShapes(node);
    buildGeost(node, false);
  }

  void gen_jacop_geost_bb(SimpleNode node) {
    restrictKindsToShapes(node);
    buildGeost(node, true);
  }

  private void buildGeost(SimpleNode node, boolean withBoundingBox) {
    int dim = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(0));
    int[] rectSize = support.getIntArray((SimpleNode) node.jjtGetChild(1));
    int[] rectOffset = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    IntDomain[] shape = support.getSetArray((SimpleNode) node.jjtGetChild(3));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(4));
    IntVar[] kind = support.getVarArray((SimpleNode) node.jjtGetChild(5));
    if (kind.length == 0) {
      // no objects: nothing overlaps or leaves the box
      return;
    }

    // ---- KK, 2023-06-29
    // geost must not have duplicated variables, neither within nor across x and kind
    IntVar[] all = new IntVar[x.length + kind.length];
    System.arraycopy(x, 0, all, 0, x.length);
    System.arraycopy(kind, 0, all, x.length, kind.length);
    all = removeDuplicates(all);
    IntVar[] xx = Arrays.copyOfRange(all, 0, x.length);
    IntVar[] kk = Arrays.copyOfRange(all, x.length, all.length);
    checkGeostExtents(
        withBoundingBox ? "jacop_geost_bb" : "jacop_geost",
        dim,
        rectSize,
        rectOffset,
        shape,
        xx,
        kk,
        withBoundingBox ? support.getIntArray((SimpleNode) node.jjtGetChild(6)) : null,
        withBoundingBox ? support.getIntArray((SimpleNode) node.jjtGetChild(7)) : null);
    if (dim > 0) {
      sameOriginObjects(dim, x, kk, shape, rectSize, rectOffset);
    }

    ArrayList<Shape> shapes = new ArrayList<>();

    // dummy shape to have right indexes for kind (starting from 1)
    ArrayList<Dbox> dummy = new ArrayList<>();
    int[] offsetDummy = new int[dim];
    int[] sizeDummy = new int[dim];
    for (int k = 0; k < dim; k++) {
      offsetDummy[k] = 0;
      sizeDummy[k] = 1;
    }
    dummy.add(new Dbox(offsetDummy, sizeDummy));
    shapes.add(new Shape(0, dummy));

    // create all shapes (starting with id=1)
    for (int i = 0; i < shape.length; i++) {
      ArrayList<Dbox> shapeI = new ArrayList<>();

      for (ValueEnumeration e = shape[i].valueEnumeration(); e.hasMoreElements(); ) {
        int j = e.nextElement();

        int[] offset = new int[dim];
        int[] size = new int[dim];

        for (int k = 0; k < dim; k++) {
          offset[k] = rectOffset[(j - 1) * dim + k];
          size[k] = rectSize[(j - 1) * dim + k];
        }
        shapeI.add(new Dbox(offset, size));
      }
      shapes.add(new Shape(i + 1, shapeI));
    }

    ArrayList<GeostObject> objects = new ArrayList<>();

    for (int i = 0; i < kind.length; i++) {

      IntVar[] coords = new IntVar[dim];

      System.arraycopy(xx, i * dim, coords, 0, dim);

      IntVar start = new IntVar(store, store.freshVariableId("start[" + i + "]"), 0, 0);
      IntVar duration = new IntVar(store, store.freshVariableId("duration[" + i + "]"), 1, 1);
      IntVar end = new IntVar(store, store.freshVariableId("end[" + i + "]"), 1, 1);
      GeostObject obj = new GeostObject(i, coords, kk[i], start, duration, end);
      objects.add(obj);
    }

    ArrayList<ExternalConstraint> constraints = new ArrayList<>();
    int[] dimensions = new int[dim + 1];
    for (int i = 0; i < dim + 1; i++) {
      dimensions[i] = i;
    }

    NonOverlapping constraint1 = new NonOverlapping(objects, dimensions);
    constraints.add(constraint1);

    if (withBoundingBox) {
      int[] lb = support.getIntArray((SimpleNode) node.jjtGetChild(6));
      int[] ub = support.getIntArray((SimpleNode) node.jjtGetChild(7));

      // geost_bb gives the box as bounds l..u, while Dbox takes an origin and a length; u - l of
      // bounds far apart overflowed (l = -2^31 made the box empty and the model fail). Every box
      // lies within the integers (checkGeostExtents), so the bounds of the box are clamped to the
      // extent of the boxes
      int[] origin = new int[dim];
      int[] length = new int[dim];
      for (int j = 0; j < dim; j++) {
        long low = Long.MAX_VALUE;
        long high = Long.MIN_VALUE;
        for (int i = 0; i < kk.length; i++) {
          low = Math.min(low, (long) xx[i * dim + j].min() + minOffset(rectOffset, dim, j));
          high =
              Math.max(high, (long) xx[i * dim + j].max() + maxEnd(rectOffset, rectSize, dim, j));
        }
        long l = Math.max(lb[j], low);
        long u = Math.min(ub[j], high);
        if (ub[j] < lb[j] || u < l) {
          throw Store.failException;
        }
        origin[j] = (int) l;
        length[j] = (int) (u - l);
      }

      // rucop_geost_bb_holes gives holes in the area: the origin and the lengths of each
      ArrayList<Dbox> holes = new ArrayList<>();
      if (node.jjtGetNumChildren() > 8) {
        int[] h = support.getIntArray((SimpleNode) node.jjtGetChild(8));
        for (int j = 0; j < h.length; j += 2 * dim) {
          holes.add(
              new Dbox(
                  Arrays.copyOfRange(h, j, j + dim), Arrays.copyOfRange(h, j + dim, j + 2 * dim)));
        }
      }
      InArea constraint2 = new InArea(new Dbox(origin, length), holes);
      constraints.add(constraint2);
    }

    support.pose(new Geost(objects, constraints, shapes));
  }

  /**
   * Restricts every kind of geost to the shapes 1..n, as fzn_geost does (kind[o] in
   * index_set(shape)). Geost keeps a unit box at the origin as shape 0 so that the shapes are
   * indexed from 1: a kind 0 placed its object as that box, while a kind above the shapes was an
   * error of the model.
   */
  private void restrictKindsToShapes(SimpleNode node) {
    IntVar[] kind = support.getVarArray((SimpleNode) node.jjtGetChild(5));
    if (kind.length == 0) {
      return;
    }
    int shapes = support.getSetArray((SimpleNode) node.jjtGetChild(3)).length;
    if (shapes < 1) {
      throw Store.failException;
    }
    for (IntVar k : kind) {
      k.domain.in(store.level, k, 1, shapes);
    }
  }

  /**
   * Fails when two objects of geost have the same coordinate variables and overlap whatever their
   * kinds: for every pair of kinds of their domains some box of one shape meets some box of the
   * other at the same origin. Geost gets copies of a repeated variable tied by equalities
   * (removeDuplicates), and its sweep read their bounds only, so the search walked the domains of
   * the coordinates. Shapes with different offsets, empty shapes and boxes of size 0 at the border
   * of another box do not overlap, so the rule leaves those to Geost.
   */
  private static void sameOriginObjects(
      int dim, IntVar[] x, IntVar[] kind, IntDomain[] shape, int[] rectSize, int[] rectOffset) {
    for (int i = 0; i < kind.length; i++) {
      for (int j = i + 1; j < kind.length; j++) {
        if (Arrays.equals(
                x, i * dim, i * dim + dim, x, j * dim, j * dim + dim, (a, b) -> a == b ? 0 : 1)
            && alwaysOverlap(dim, kind[i], kind[j], shape, rectSize, rectOffset)) {
          throw Store.failException;
        }
      }
    }
  }

  // whether every kind s of ki and t of kj has a box of shape s that meets a box of shape t when
  // both shapes are placed at one origin (as the MiniZinc decomposition reads non-overlap)
  private static boolean alwaysOverlap(
      int dim, IntVar ki, IntVar kj, IntDomain[] shape, int[] rectSize, int[] rectOffset) {
    if (ki.min() < 1 || ki.max() > shape.length || kj.min() < 1 || kj.max() > shape.length) {
      return false;
    }
    for (ValueEnumeration es = ki.dom().valueEnumeration(); es.hasMoreElements(); ) {
      IntDomain s = shape[es.nextElement() - 1];
      for (ValueEnumeration et = kj.dom().valueEnumeration(); et.hasMoreElements(); ) {
        if (!shapesMeet(dim, s, shape[et.nextElement() - 1], rectSize, rectOffset)) {
          return false;
        }
      }
    }
    return true;
  }

  private static boolean shapesMeet(
      int dim, IntDomain s, IntDomain t, int[] rectSize, int[] rectOffset) {
    for (ValueEnumeration ep = s.valueEnumeration(); ep.hasMoreElements(); ) {
      int p = ep.nextElement() - 1;
      for (ValueEnumeration eq = t.valueEnumeration(); eq.hasMoreElements(); ) {
        int q = eq.nextElement() - 1;
        boolean meet = true;
        for (int k = 0; k < dim && meet; k++) {
          long op = rectOffset[p * dim + k];
          long oq = rectOffset[q * dim + k];
          meet = op < oq + rectSize[q * dim + k] && oq < op + rectSize[p * dim + k];
        }
        if (meet) {
          return true;
        }
      }
    }
    return false;
  }

  /**
   * Checks that the boxes of geost have sizes of at least 0, as Dbox requires (the MiniZinc library
   * sends other sizes to its decomposition), and that no box of an object reaches beyond the
   * integers at a position of its domain: Geost computes in int, and a box of size or offset near
   * 2^31 - 1 made its sweep loop for ever or overlap other boxes. With a bounding box l..u the
   * kinds whose boxes cannot lie in it are removed first, and the coordinates are narrowed to the
   * positions where the boxes of some kind lie in it.
   *
   * @param lb the lower bounds of the bounding box, or null for none
   * @param ub its upper bounds
   */
  // the least offset of the boxes in dimension j
  private static long minOffset(int[] rectOffset, int dim, int j) {
    long m = Long.MAX_VALUE;
    for (int r = j; r < rectOffset.length; r += dim) {
      m = Math.min(m, rectOffset[r]);
    }
    return m;
  }

  // the largest offset plus size of the boxes in dimension j
  private static long maxEnd(int[] rectOffset, int[] rectSize, int dim, int j) {
    long m = Long.MIN_VALUE;
    for (int r = j; r < rectOffset.length; r += dim) {
      m = Math.max(m, (long) rectOffset[r] + rectSize[r]);
    }
    return m;
  }

  private void checkGeostExtents(
      String name,
      int dim,
      int[] rectSize,
      int[] rectOffset,
      IntDomain[] shape,
      IntVar[] x,
      IntVar[] kind,
      int[] lb,
      int[] ub) {
    for (int r = 0; r < rectSize.length; r++) {
      if (rectSize[r] < 0) {
        throw new IllegalArgumentException(
            name + ": box " + (r / dim + 1) + " has the negative size " + rectSize[r]);
      }
    }
    for (int i = 0; i < kind.length; i++) {
      if (lb != null) {
        long[] lo = new long[dim];
        long[] hi = new long[dim];
        Arrays.fill(lo, Long.MAX_VALUE);
        Arrays.fill(hi, Long.MIN_VALUE);
        for (int s = 1; s <= shape.length; s++) {
          if (!kind[i].domain.contains(s)) {
            continue;
          }
          long[] from = new long[dim];
          long[] to = new long[dim];
          boolean fits = true;
          for (int k = 0; k < dim; k++) {
            from[k] = x[i * dim + k].min();
            to[k] = x[i * dim + k].max();
            for (ValueEnumeration e = shape[s - 1].valueEnumeration(); e.hasMoreElements(); ) {
              int j = e.nextElement() - 1;
              long offset = rectOffset[j * dim + k];
              from[k] = Math.max(from[k], lb[k] - offset);
              to[k] = Math.min(to[k], ub[k] - offset - rectSize[j * dim + k]);
            }
            fits &= from[k] <= to[k];
          }
          if (!fits) {
            kind[i].domain.inComplement(store.level, kind[i], s);
            continue;
          }
          for (int k = 0; k < dim; k++) {
            lo[k] = Math.min(lo[k], from[k]);
            hi[k] = Math.max(hi[k], to[k]);
          }
        }
        for (int k = 0; k < dim && lo[k] <= hi[k]; k++) {
          IntVar c = x[i * dim + k];
          c.domain.in(store.level, c, (int) lo[k], (int) hi[k]);
        }
      }
      for (int s = 1; s <= shape.length; s++) {
        if (!kind[i].domain.contains(s)) {
          continue;
        }
        for (ValueEnumeration e = shape[s - 1].valueEnumeration(); e.hasMoreElements(); ) {
          int j = e.nextElement() - 1;
          for (int k = 0; k < dim; k++) {
            IntVar c = x[i * dim + k];
            long offset = rectOffset[j * dim + k];
            if (c.min() + offset < Integer.MIN_VALUE
                || c.max() + offset + rectSize[j * dim + k] > Integer.MAX_VALUE) {
              throw new IllegalArgumentException(
                  name
                      + ": box "
                      + (j + 1)
                      + " of object "
                      + (i + 1)
                      + " reaches beyond the integers");
            }
          }
        }
      }
    }
  }

  void gen_jacop_if_then_else_bool(SimpleNode node) {
    IntVar[] b = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    IntVar[][] filtered = filterFalseEntries(b, x);
    b = filtered[0];
    x = filtered[1];
    if (!hasElseBranch(b)) {
      b = withBranch(b, support.dictionary.getConstantBoolean(1));
      x = withBranch(x, y);
    }

    if (x.length == 2 && tryPoseIfThenElseBoolTwoBranches(b, x, y)) {
      return;
    }
    gen_jacop_if_then_else_int(node);
  }

  /**
   * Tries to pose the if_then_else for two boolean branches. Returns true if handled, false if
   * caller should fall back to gen_jacop_if_then_else_int.
   */
  private boolean tryPoseIfThenElseBoolTwoBranches(IntVar[] b, IntVar[] x, IntVar y) {
    if (support.options.useSat()
        && x[0].min() >= 0
        && x[0].max() <= 1
        && x[1].min() >= 0
        && x[1].max() <= 1
        && y.singleton(1)) {
      support.sat.generateIfThenElseBool(b[0], x[0], x[1]);
      return true;
    }
    if (b[0].singleton(1)) {
      support.pose(new XeqY(x[0], y));
      return true;
    }
    if (b[0].singleton(0) && b[1].singleton(1)) {
      support.pose(new XeqY(x[1], y));
      return true;
    }
    if (y.min() == 1) {
      if (x[1].min() == 1) {
        support.pose(support.fzIfThenBool(b[0], x[0]));
        return true;
      }
      // the constants of a par array of branches are 0/1 IntVars, not BooleanVars
      if (b[0] instanceof BooleanVar c
          && x[0] instanceof BooleanVar thenBranch
          && x[1] instanceof BooleanVar elseBranch) {
        support.pose(new IfThenElseBool(c, thenBranch, elseBranch));
        return true;
      }
    }
    return false;
  }

  void gen_jacop_if_then_else_int(SimpleNode node) {
    IntVar[] b = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar y = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(2));

    IntVar[][] filtered = filterFalseEntries(b, x);
    b = filtered[0];
    x = filtered[1];
    if (!hasElseBranch(b)) {
      b = withBranch(b, support.dictionary.getConstantBoolean(1));
      x = withBranch(x, y);
    }

    int n = x.length;
    if (n == 2 && tryEarlyReturnForIfThenElseIntTwoBranches(b, x, y)) {
      return;
    }

    if (CONDITIONAL_SELECT) {
      support.pose(new ConditionalSelect(b, x, y));
      return;
    }
    PrimitiveConstraint[] cs = createIntEqualityConstraintsForConditional(x, y);
    poseIntConditionalConstraint(b, cs, n);
  }

  /**
   * Whether if_then_else on integers is posed as {@link ConditionalSelect}, which bounds the result
   * by the branches still possible ({@code -Dorg.jacop.fz.conditionalSelect}, true by default),
   * instead of IfThenElse/Conditional over equalities, which wait until the selected branch is
   * known.
   */
  static final boolean CONDITIONAL_SELECT =
      Boolean.parseBoolean(System.getProperty("org.jacop.fz.conditionalSelect", "true"));

  private boolean tryEarlyReturnForIfThenElseIntTwoBranches(IntVar[] b, IntVar[] x, IntVar y) {
    if (support.options.useSat()
        && x[0].min() >= 0
        && x[0].max() <= 1
        && x[1].min() >= 0
        && x[1].max() <= 1
        && y.singleton(1)) {
      support.sat.generateIfThenElseBool(b[0], x[0], x[1]);
      return true;
    }
    if (b[0].singleton(1)) {
      support.pose(new XeqY(x[0], y));
      return true;
    }
    if (b[0].singleton(0) && b[1].singleton(1)) {
      support.pose(new XeqY(x[1], y));
      return true;
    }
    return false;
  }

  private PrimitiveConstraint[] createIntEqualityConstraintsForConditional(IntVar[] x, IntVar y) {
    PrimitiveConstraint[] cs = new PrimitiveConstraint[x.length];
    for (int i = 0; i < x.length; i++) {
      if (y.singleton()) {
        cs[i] = new XeqC(x[i], y.value());
      } else if (x[i].singleton()) {
        cs[i] = new XeqC(y, x[i].value());
      } else {
        cs[i] = new XeqY(y, x[i]);
      }
    }
    return cs;
  }

  private void poseIntConditionalConstraint(IntVar[] b, PrimitiveConstraint[] cs, int n) {
    if (n == 2) {
      if (cs[1].satisfied()) {
        if (!cs[0].satisfied()) {
          support.pose(new IfThen(new XeqC(b[0], 1), cs[0]));
        }
      } else {
        support.pose(new IfThenElse(new XeqC(b[0], 1), cs[0], cs[1]));
      }
    } else {
      support.pose(new Conditional(b, cs));
    }
  }

  void gen_jacop_if_then_else_float(SimpleNode node) {
    IntVar[] b = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    FloatVar[] x =
        support.decimalConstants(support.getFloatVarArray((SimpleNode) node.jjtGetChild(1)));
    FloatVar y = support.getFloatVariable((ASTScalarFlatExpr) node.jjtGetChild(2));
    if (!hasElseBranch(b)) {
      b = withBranch(b, support.dictionary.getConstantBoolean(1));
      x = withBranch(x, y);
    }

    PrimitiveConstraint[] cs = createFloatEqualityConstraints(x, y);
    poseConditionalConstraints(b, cs);
  }

  void gen_jacop_if_then_else_set(SimpleNode node) {
    IntVar[] b = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    SetVar[] x = support.getSetVarArray((SimpleNode) node.jjtGetChild(1));
    SetVar y = support.getSetVariable(node, 2);
    if (!hasElseBranch(b)) {
      b = withBranch(b, support.dictionary.getConstantBoolean(1));
      x = withBranch(x, y);
    }

    PrimitiveConstraint[] cs = createSetEqualityConstraints(x, y);
    poseConditionalConstraints(b, cs);
  }

  /**
   * Whether the last condition of an if_then_else is the constant true, its else branch, as
   * MiniZinc writes it. Without it no branch is selected when every condition is false, and y is
   * then free, as in MiniZinc's decomposition (each condition that holds with none before it gives
   * y its branch): a last branch with the condition true and the value y itself says so.
   */
  private static boolean hasElseBranch(IntVar[] b) {
    return b.length > 0 && b[b.length - 1].singleton(1);
  }

  private static <T> T[] withBranch(T[] a, T last) {
    T[] r = Arrays.copyOf(a, a.length + 1);
    r[a.length] = last;
    return r;
  }

  private PrimitiveConstraint[] createFloatEqualityConstraints(FloatVar[] x, FloatVar y) {
    PrimitiveConstraint[] cs = new PrimitiveConstraint[x.length];
    for (int i = 0; i < x.length; i++) {
      // a point only: a widened constant is a singleton within the precision but holds its decimal
      if (y.min() == y.max()) {
        cs[i] = new PeqC(x[i], y.min());
      } else if (x[i].min() == x[i].max()) {
        cs[i] = new PeqC(y, x[i].min());
      } else {
        cs[i] = new PeqQ(y, x[i]);
      }
    }
    return cs;
  }

  private PrimitiveConstraint[] createSetEqualityConstraints(SetVar[] x, SetVar y) {
    PrimitiveConstraint[] cs = new PrimitiveConstraint[x.length];
    for (int i = 0; i < x.length; i++) {
      if (y.singleton()) {
        cs[i] = new AeqS(x[i], y.domain.glb());
      } else if (x[i].singleton()) {
        cs[i] = new AeqS(y, x[i].domain.glb());
      } else {
        cs[i] = new AeqB(y, x[i]);
      }
    }
    return cs;
  }

  private void poseConditionalConstraints(IntVar[] b, PrimitiveConstraint[] cs) {
    if (cs.length == 2) {
      support.pose(new IfThenElse(new XeqC(b[0], 1), cs[0], cs[1]));
    } else {
      support.pose(new Conditional(b, cs));
    }
  }

  void gen_jacop_channel(SimpleNode node) {
    IntVar x = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(0));
    IntVar[] bs = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntDomain vs = support.getSetLiteral(node, 2);

    support.pose(new ChannelReif(x, bs, vs));

    // Decomposition

  }

  void gen_jacop_all_equal_int_reif(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(1));

    if (x.length == 2) {
      support.pose(new Reified(new XeqY(x[0], x[1]), b));
    } else {
      support.pose(new Reified(new AllEqual(x), b));
    }
  }

  // optional global constraints

  void gen_jacop_all_equal_int(SimpleNode node) {
    IntVar[] x = support.getVarArray((SimpleNode) node.jjtGetChild(0));

    if (x.length == 2) {
      support.pose(new XeqY(x[0], x[1]));
    } else {
      support.pose(new AllEqual(x));
    }
  }

  void gen_jacop_cumulative_optional(SimpleNode node) {
    IntVar[] str = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] dur = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] res = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    IntVar b = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(3));
    IntVar[] opt = support.getVarArray((SimpleNode) node.jjtGetChild(4));

    nonNegativeLimitOfTasks(str, b);
    nonNegative(dur);
    nonNegative(res);
    if (optionalAsUse()) {
      // a task uses its resource when present: the cumulative over these uses explains its
      // pruning under lazy clause generation
      IntVar[] use = new IntVar[res.length];
      for (int i = 0; i < res.length; i++) {
        use[i] = presentUse(res[i], opt[i]);
      }
      cumulativeTasks.add(taskKey(str, dur, use));
      poseCumulative(str, dur, use, b);
      return;
    }
    CumulativeOptional c =
        configureCumulative(new CumulativeOptional(str, dur, res, nonNegativeLimit(b), opt));
    String p = System.getProperty("fz_cumulative_optional_overload");
    if (p != null) {
      c.doOptionalOverload(Boolean.parseBoolean(p));
    }
    support.pose(c);
  }

  void gen_jacop_cumulatives(SimpleNode node) {
    IntVar[] str = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] dur = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] res = support.getVarArray((SimpleNode) node.jjtGetChild(2));
    IntVar[] machine = support.getVarArray((SimpleNode) node.jjtGetChild(3));
    IntVar[] bound = support.getVarArray((SimpleNode) node.jjtGetChild(4));
    boolean upper = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(5)) != 0;
    int first = support.getInt((ASTScalarFlatExpr) node.jjtGetChild(6));
    IntVar[] opt =
        node.jjtGetNumChildren() > 7 ? support.getVarArray((SimpleNode) node.jjtGetChild(7)) : null;

    // MiniZinc's cumulatives asserts d >= 0, so only hand-written FlatZinc or a direct call of
    // fzn_cumulatives brings a duration that may be negative here; it is pruned to d >= 0, as
    // jacop_cumulative prunes its durations, since Cumulatives rejects a negative one
    nonNegative(dur);
    support.pose(new Cumulatives(str, dur, res, machine, bound, upper, first, opt));
  }

  void gen_jacop_disjunctive_optional(SimpleNode node) {
    IntVar[] str = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] dur = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] opt = support.getVarArray((SimpleNode) node.jjtGetChild(2));

    nonNegative(dur);
    IntVar one = support.dictionary.getConstant(1);
    if (optionalAsUse()) {
      // a task's presence is its use of the unary resource: CumulativeUnary explains its pruning
      // under lazy clause generation and makes absent the tasks that fit nowhere
      poseCumulative(str, dur, opt, one);
      return;
    }
    IntVar[] ones = createFilledArray(one, str.length);

    CumulativeUnaryOptional c = new CumulativeUnaryOptional(str, dur, ones, one, opt, true, true);
    // off by default: on the flexible job shop benchmarks it cost time without removing nodes
    c.doOptionalOverload(
        Boolean.parseBoolean(System.getProperty("fz_cumulative_optional_overload", FALSE)));
    support.pose(c);
  }

  /**
   * Prunes every duration or resource use of a cumulative or disjunctive to v &ge; 0, also of a
   * task that is absent or uses no resource, as JaCoP's fzn_disjunctive_opt and the disjunctive of
   * the MiniZinc standard library over optional tasks do, and as the limit of a cumulative is
   * pruned (the standard library asserts it for cumulative). Under lazy clause generation an absent
   * task, or a task of use 0, with a negative duration was dropped and its solutions printed, while
   * the propagators without learning rejected the negative value and aborted.
   */
  private void nonNegative(IntVar[] vs) {
    for (IntVar v : vs) {
      if (v.min() < 0) {
        v.domain.inMin(store.level, v, 0);
      }
    }
  }

  // the use of a task with resource r and presence o: r when present, 0 otherwise
  private IntVar presentUse(IntVar r, IntVar o) {
    if (o.min() == 1 || r.singleton(0)) {
      return r;
    }
    if (o.max() == 0) {
      return support.dictionary.getConstant(0);
    }
    if (r.singleton()) {
      int c = r.value();
      IntVar use = new IntVar(support.store, 0, 0);
      use.addDom(c, c);
      support.pose(new XmulCeqZ(o, c, use));
      return use;
    }
    IntVar use = new IntVar(support.store, Math.min(0, r.min()), Math.max(0, r.max()));
    support.pose(new XmulYeqZ(r, o, use));
    return use;
  }

  /**
   * Whether optional tasks on a unary resource are posted with their presences as resource uses,
   * from the system property {@code org.jacop.fz.optionalAsUse}: {@code lcg} (the default) under
   * lazy clause generation only, {@code true} always, {@code false} never
   * (CumulativeUnaryOptional).
   */
  private boolean optionalAsUse() {
    String mode = System.getProperty("org.jacop.fz.optionalAsUse", "lcg").toLowerCase();
    return "true".equals(mode) || ("lcg".equals(mode) && support.options.lcg());
  }

  void gen_jacop_disjunctive_setup(SimpleNode node) {
    IntVar[] str = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] dur = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    int[] family = support.getIntArray((SimpleNode) node.jjtGetChild(2));
    int[] flat = support.getIntArray((SimpleNode) node.jjtGetChild(3));

    int f = (int) Math.round(Math.sqrt(flat.length));
    if (f * f != flat.length) {
      throw new IllegalArgumentException(
          "jacop_disjunctive_setup: the transition matrix has " + flat.length + " entries");
    }
    int[][] transitions = new int[f][f];
    for (int a = 0; a < f; a++) {
      System.arraycopy(flat, a * f, transitions[a], 0, f);
    }
    IntVar[] opt =
        node.jjtGetNumChildren() > 4 ? support.getVarArray((SimpleNode) node.jjtGetChild(4)) : null;
    // disjunctive_setup.mzn posts d >= 0 next to both forms, so only hand-written FlatZinc brings a
    // duration that may be negative here; it is pruned to d >= 0, as for the cumulatives, since
    // UnaryTransition rejects a negative one
    nonNegative(dur);
    support.pose(new UnaryTransition(str, dur, family, transitions, opt));
  }

  void gen_jacop_disjunctive_strict_optional(SimpleNode node) {
    IntVar[] str = support.getVarArray((SimpleNode) node.jjtGetChild(0));
    IntVar[] dur = support.getVarArray((SimpleNode) node.jjtGetChild(1));
    IntVar[] opt = support.getVarArray((SimpleNode) node.jjtGetChild(2));

    IntVar one = support.dictionary.getConstant(1);
    IntVar[] ones = createFilledArray(one, str.length);

    support.pose(
        Diffn.builder().origin1(str).origin2(ones).length1(dur).length2(opt).strict(true).build());
  }

  void gen_jacop_alternative(SimpleNode node) {
    IntVar[][] a = intervalArgs(node);
    support.pose(new Alternative(a[0][0], a[0][1], a[0][2], a[1], a[2], a[3]));
  }

  void gen_jacop_span(SimpleNode node) {
    IntVar[][] a = intervalArgs(node);
    support.pose(new Span(a[0][0], a[0][1], a[0][2], a[1], a[2], a[3]));
  }

  // {p0, s0, d0}, p, s and d of jacop_alternative and jacop_span
  private IntVar[][] intervalArgs(SimpleNode node) {
    IntVar[] master = new IntVar[3];
    for (int i = 0; i < 3; i++) {
      master[i] = support.getVariable((ASTScalarFlatExpr) node.jjtGetChild(i));
    }
    return new IntVar[][] {
      master,
      support.getVarArray((SimpleNode) node.jjtGetChild(3)),
      support.getVarArray((SimpleNode) node.jjtGetChild(4)),
      support.getVarArray((SimpleNode) node.jjtGetChild(5))
    };
  }

  private static IntVar[] createFilledArray(IntVar value, int length) {
    IntVar[] array = new IntVar[length];
    Arrays.fill(array, value);
    return array;
  }

  /**
   * Returns the variables with every variable already in seen (or repeated in x) replaced by a copy
   * constrained to be equal to it, and adds the returned variables to seen.
   */
  private IntVar[] distinctCopies(IntVar[] x, Set<IntVar> seen) {
    IntVar[] xs = new IntVar[x.length];
    for (int i = 0; i < x.length; i++) {
      if (seen.contains(x[i])) {
        xs[i] = new IntVar(store, x[i].min(), x[i].max());
        if (!x[i].singleton()) {
          support.pose(new XeqY(x[i], xs[i]));
        }
      } else {
        xs[i] = x[i];
      }
      seen.add(xs[i]);
    }
    return xs;
  }

  IntVar[] removeDuplicates(IntVar[] x) {

    // no duplicated variables allowed in a constraint and
    // we create a new vector with all different variables
    IntVar[] xs = new IntVar[x.length];
    HashSet<IntVar> varSet = new HashSet<>();
    for (int i = 0; i < x.length; i++) {
      if (varSet.contains(x[i])) {
        if (x[i].singleton()) {
          xs[i] = new IntVar(store, x[i].min(), x[i].max());
        } else {
          IntVar tmp = new IntVar(store, x[i].min(), x[i].max());
          support.pose(new XeqY(x[i], tmp));
          xs[i] = tmp;
        }
      } else {
        xs[i] = x[i];
        varSet.add(x[i]);
      }
    }
    return xs;
  }

  boolean allVarOne(IntVar[] w) {
    for (IntVar intVar : w) {
      if (!intVar.singleton(1)) {
        return false;
      }
    }
    return true;
  }

  boolean allVarGround(IntVar[] w) {
    for (IntVar intVar : w) {
      if (!intVar.singleton()) {
        return false;
      }
    }
    return true;
  }

  int[] uniqueIndex(IntVar[] vs) {

    Map<IntVar, Integer> map = new LinkedHashMap<>();
    duplicates = new ArrayList<>();
    for (int i = 0; i < vs.length; i++) {
      if (map.get(vs[i]) == null) {
        map.put(vs[i], i);
      } else {
        duplicates.add(new Pair(map.get(vs[i]), i));
      }
    }

    int[] x = new int[map.size()];
    Set<Map.Entry<IntVar, Integer>> entries = map.entrySet();
    int i = 0;
    for (Map.Entry<IntVar, Integer> e : entries) {
      int v = e.getValue();
      x[i++] = v;
    }
    return x;
  }

  int[][] removeInfeasibleTuples(int[][] t) {
    int n = t.length;
    int[][] nt = new int[n][t[0].length];

    int k = 0;
    for (int[] ints : t) {
      int correct = 0;
      for (Pair d : duplicates) {
        if (ints[d.first()] == ints[d.second()]) {
          correct++;
        }
      }
      if (correct == duplicates.size()) {
        System.arraycopy(ints, 0, nt[k], 0, ints.length);
        k++;
      }
    }

    int[][] tt = new int[k][t[0].length];
    for (int i = 0; i < k; i++) {
      System.arraycopy(nt[i], 0, tt[i], 0, nt[i].length);
    }
    return tt;
  }

  private record Pair(int a, int b) {

    int first() {
      return a;
    }

    int second() {
      return b;
    }

    @Override
    public String toString() {
      return "(" + a + ", " + b + ")";
    }
  }
}
