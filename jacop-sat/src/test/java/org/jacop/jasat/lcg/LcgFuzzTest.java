/*
 * LcgFuzzTest.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2008 Krzysztof Kuchcinski and Radoslaw Szymanek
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
 * preservation of specified reasonable legal notices and author attributions
 * in accordance with Section 7 of the License.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see <http://www.gnu.org/licenses/>.
 */

package org.jacop.jasat.lcg;

import static org.assertj.core.api.Assertions.assertThat;
import static org.assertj.core.api.Assertions.fail;

import java.io.ByteArrayOutputStream;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.TreeMap;
import org.jacop.constraints.AbsXeqY;
import org.jacop.constraints.AllDifferentLists;
import org.jacop.constraints.AllEqual;
import org.jacop.constraints.Alldiff;
import org.jacop.constraints.AlldiffSum;
import org.jacop.constraints.Alldifferent;
import org.jacop.constraints.AlldifferentExcept;
import org.jacop.constraints.AlldifferentExceptZero;
import org.jacop.constraints.Alldistinct;
import org.jacop.constraints.Alternative;
import org.jacop.constraints.Among;
import org.jacop.constraints.AmongSeq;
import org.jacop.constraints.AmongVar;
import org.jacop.constraints.And;
import org.jacop.constraints.AndBool;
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
import org.jacop.constraints.ChannelOrder;
import org.jacop.constraints.ChannelReif;
import org.jacop.constraints.Circuit;
import org.jacop.constraints.CircuitCost;
import org.jacop.constraints.Conditional;
import org.jacop.constraints.ConditionalSelect;
import org.jacop.constraints.ConjunctionSum;
import org.jacop.constraints.Constraint;
import org.jacop.constraints.ConvexAllocation;
import org.jacop.constraints.ConvexCost;
import org.jacop.constraints.CostAlldifferent;
import org.jacop.constraints.CostGCC;
import org.jacop.constraints.Count;
import org.jacop.constraints.CountBounds;
import org.jacop.constraints.CountValues;
import org.jacop.constraints.CountValuesBounds;
import org.jacop.constraints.CountVar;
import org.jacop.constraints.DecomposedConstraint;
import org.jacop.constraints.Decreasing;
import org.jacop.constraints.Deviation;
import org.jacop.constraints.DifferenceCycles;
import org.jacop.constraints.Distance;
import org.jacop.constraints.ElementBool;
import org.jacop.constraints.ElementInteger;
import org.jacop.constraints.ElementIntegerFast;
import org.jacop.constraints.ElementVariable;
import org.jacop.constraints.ElementVariableFast;
import org.jacop.constraints.Eq;
import org.jacop.constraints.EqBool;
import org.jacop.constraints.ExactCover;
import org.jacop.constraints.ExtensionalSupportMdd;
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
import org.jacop.constraints.OrBool;
import org.jacop.constraints.OrBoolSimple;
import org.jacop.constraints.OrBoolVector;
import org.jacop.constraints.OrBoolWatched;
import org.jacop.constraints.OverlappingAlldiff;
import org.jacop.constraints.PrecedenceCost;
import org.jacop.constraints.PrimitiveConstraint;
import org.jacop.constraints.Reified;
import org.jacop.constraints.Routes;
import org.jacop.constraints.Same;
import org.jacop.constraints.SeqPrecedeChain;
import org.jacop.constraints.Sequence;
import org.jacop.constraints.SequenceMdd;
import org.jacop.constraints.SoftAlldifferent;
import org.jacop.constraints.SoftGCC;
import org.jacop.constraints.Sort;
import org.jacop.constraints.Span;
import org.jacop.constraints.Spread;
import org.jacop.constraints.StockingCost;
import org.jacop.constraints.Stretch;
import org.jacop.constraints.Subcircuit;
import org.jacop.constraints.SubcircuitCost;
import org.jacop.constraints.Sum;
import org.jacop.constraints.SumBool;
import org.jacop.constraints.SumInt;
import org.jacop.constraints.SumWeight;
import org.jacop.constraints.SymmetricAlldifferent;
import org.jacop.constraints.SymmetricGCC;
import org.jacop.constraints.TableCover;
import org.jacop.constraints.TspKOpt;
import org.jacop.constraints.UnaryEarlinessTardiness;
import org.jacop.constraints.UsedBy;
import org.jacop.constraints.ValuePrecede;
import org.jacop.constraints.Values;
import org.jacop.constraints.ViolationMeasure;
import org.jacop.constraints.WeightedCompletion;
import org.jacop.constraints.WeightedSubcircuits;
import org.jacop.constraints.XdivYeqZ;
import org.jacop.constraints.XeqC;
import org.jacop.constraints.XeqY;
import org.jacop.constraints.XexpYeqZ;
import org.jacop.constraints.XgtC;
import org.jacop.constraints.XgtY;
import org.jacop.constraints.XgteqC;
import org.jacop.constraints.XgteqY;
import org.jacop.constraints.XltC;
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
import org.jacop.constraints.XorBool;
import org.jacop.constraints.XorSystem;
import org.jacop.constraints.XplusCeqZ;
import org.jacop.constraints.XplusClteqZ;
import org.jacop.constraints.XplusClteqZImplied;
import org.jacop.constraints.XplusClteqZImpliedNot;
import org.jacop.constraints.XplusCneqZ;
import org.jacop.constraints.XplusYeqC;
import org.jacop.constraints.XplusYeqZ;
import org.jacop.constraints.XplusYgtC;
import org.jacop.constraints.XplusYlteqZ;
import org.jacop.constraints.binpacking.Binpacking;
import org.jacop.constraints.cfn.CostNetwork;
import org.jacop.constraints.cfn.CostNetworkBound;
import org.jacop.constraints.cumulative.Cumulative;
import org.jacop.constraints.cumulative.CumulativeBasic;
import org.jacop.constraints.cumulative.CumulativeOptional;
import org.jacop.constraints.cumulative.CumulativeUnary;
import org.jacop.constraints.cumulative.CumulativeUnaryOptional;
import org.jacop.constraints.cumulative.Cumulatives;
import org.jacop.constraints.cumulative.EnergyPrecedence;
import org.jacop.constraints.cumulative.HornFlow;
import org.jacop.constraints.cumulative.Reservoir;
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
import org.jacop.constraints.graph.BoundedPath;
import org.jacop.constraints.graph.ColouredSpanningTreeBound;
import org.jacop.constraints.graph.Dag;
import org.jacop.constraints.graph.Forest;
import org.jacop.constraints.graph.Path;
import org.jacop.constraints.graph.Reachable;
import org.jacop.constraints.graph.SpanningTreeBound;
import org.jacop.constraints.graph.Steiner;
import org.jacop.constraints.graph.Tree;
import org.jacop.constraints.graph.WeightedSpanningTree;
import org.jacop.constraints.knapsack.Knapsack;
import org.jacop.constraints.knapsack.KnapsackDP;
import org.jacop.constraints.lp.TimeIndexedBound;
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
import org.jacop.core.BooleanVar;
import org.jacop.core.FailException;
import org.jacop.core.IntDomain;
import org.jacop.core.IntVar;
import org.jacop.core.IntervalDomain;
import org.jacop.core.Store;
import org.jacop.core.ValueEnumeration;
import org.jacop.jasat.cdcl.CdclSolver;
import org.jacop.lcg.LinearForm;
import org.jacop.search.DepthFirstSearch;
import org.jacop.search.IndomainMax;
import org.jacop.search.IndomainMiddle;
import org.jacop.search.IndomainMin;
import org.jacop.search.SelectChoicePoint;
import org.jacop.search.SimpleSelect;
import org.jacop.search.SmallestDomain;
import org.jacop.search.SplitSelect;
import org.jacop.util.fsm.Fsm;
import org.jacop.util.fsm.FsmState;
import org.jacop.util.fsm.FsmTransition;
import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

/**
 * Differential fuzzing of lazy clause generation: random small models over a broad pool of
 * constraints are solved by {@link LcgSolver} with the explanation checker on and by JaCoP's
 * depth-first search, and the two must agree on satisfiability and on the optimum of a random
 * objective. The solution LCG reports must also extend to a solution of a fresh copy of the model.
 *
 * <p>The number of models is set by {@code lcg.fuzz.runs} (default 2000, 300 in the {@code min}
 * profile) and the first seed by {@code lcg.fuzz.seed} (default 1). A failure names the seed, which
 * rebuilds the same model. With {@code lcg.fuzz.holes=true} every variable, auxiliary ones too,
 * gets up to two holes inside its domain, for the reasons of bounds that skip holes; a model that
 * fails while its constraints are imposed is skipped. With {@code lcg.fuzz.recent} set to a
 * comma-separated list of the cases of the globals added in 5.0, half of the constraints are drawn
 * from those cases, to test their explanations at volume. With {@code lcg.fuzz.focus} set to a
 * comma-separated list of the cases of {@code randomConstraint}, three constraints in four are
 * drawn from those cases (the constraint audit checks one constraint's explanations this way). With
 * {@code lcg.fuzz.ground=true} about a quarter of the variables are ground before the constraints
 * on them are imposed and another quarter after they are imposed, before the first consistency, for
 * constraints imposed with ground variables.
 */
class LcgFuzzTest {

  private static final int RUNS = Integer.getInteger("lcg.fuzz.runs", 2000);

  private static final int SEED = Integer.getInteger("lcg.fuzz.seed", 1);

  private static final boolean HOLES = Boolean.getBoolean("lcg.fuzz.holes");

  // with lcg.fuzz.repeated=true, about a third of the positions of a picked list repeat a variable
  // already in that list, so constraints see one variable at several positions of their scope
  private static final boolean REPEATED = Boolean.getBoolean("lcg.fuzz.repeated");

  // with lcg.fuzz.ground=true one variable in eight is ground before the constraints on it are
  // imposed, and another one in eight after they are imposed, before the first consistency
  private static final boolean GROUND = Boolean.getBoolean("lcg.fuzz.ground");

  // with lcg.fuzz.recent=3,4 (cases of recentGlobal), half of the constraints are those globals
  private static final int[] RECENT = recentCases(System.getProperty("lcg.fuzz.recent"));

  // with lcg.fuzz.focus=64,65 (cases of randomConstraint), three constraints in four are drawn
  // from those cases, to check the explanations of one constraint at volume
  private static final int[] FOCUS = recentCases(System.getProperty("lcg.fuzz.focus"));

  // the explanations that are off by default are checked too
  @BeforeAll
  static void explainAll() {
    CircuitCost.setAssignmentReasons(true);
    InterDistance.setExplanations(true);
  }

  @AfterAll
  static void explainDefaults() {
    CircuitCost.setAssignmentReasons(false);
    InterDistance.setExplanations(false);
  }

  private static int[] recentCases(String cases) {
    if (cases == null || cases.isBlank()) {
      return null;
    }
    return Arrays.stream(cases.split(",")).mapToInt(c -> Integer.parseInt(c.trim())).toArray();
  }

  // seconds for the reference search of one model; a model it cannot solve in time is skipped
  private static final int REFERENCE_SECONDS = Integer.getInteger("lcg.fuzz.referenceSeconds", 60);

  /** The reference search ran out of time; the model is skipped. */
  private static final class ReferenceTimeout extends RuntimeException {
    private static final long serialVersionUID = 1L;

    ReferenceTimeout() {
      super(null, null, false, false);
    }
  }

  /** A random model; built twice from the same seed, once for each solver. */
  private static final class Model {
    final Store store = new Store();
    final Random rnd;
    final List<IntVar> vars = new ArrayList<>();
    final List<String> posted = new ArrayList<>();
    IntVar[] x;
    IntVar[] b;
    IntVar objective;

    // the objective a bound constraint is posted on, which the model then minimizes
    IntVar boundObjective;

    // whether a model already has a global of many auxiliary variables (a bound on an objective,
    // a timed circuit): with two, the reference search often runs out of time
    boolean heavy;

    private void heavy() {
      if (heavy) {
        throw new IllegalArgumentException("one heavy global per model");
      }
      heavy = true;
    }

    final Random holes;

    final Random repeats;

    // grounds variables, from its own generator so the model is otherwise the same
    final Random ground;
    final List<IntVar> groundLater = new ArrayList<>();

    Model(long seed) {
      rnd = new Random(seed);
      holes = HOLES ? new Random(seed * 31 + 7) : null;
      repeats = REPEATED ? new Random(seed * 41 + 13) : null;
      ground = GROUND ? new Random(seed * 37 + 11) : null;
      int n = 4 + rnd.nextInt(4);
      x = new IntVar[n];
      for (int i = 0; i < n; i++) {
        x[i] = intVar("x" + i, rnd.nextInt(3) - 1, 2 + rnd.nextInt(3));
        if (rnd.nextInt(3) == 0 && x[i].max() - x[i].min() >= 2) {
          x[i].domain.subtractAdapt(x[i].min() + 1 + rnd.nextInt(x[i].max() - x[i].min() - 1));
          x[i].refreshBounds();
        }
      }
      b = new IntVar[3 + rnd.nextInt(2)];
      for (int i = 0; i < b.length; i++) {
        if (rnd.nextBoolean()) {
          b[i] = new BooleanVar(store, "b" + i);
          vars.add(b[i]);
          if (ground != null) {
            ground(b[i]);
          }
        } else {
          b[i] = intVar("b" + i, 0, 1);
        }
      }
      int m = 2 + rnd.nextInt(6);
      for (int i = 0; i < m; i++) {
        try {
          post(randomConstraint());
        } catch (IllegalArgumentException _) {
          // arguments the constraint rejects, such as a variable repeated; draw another one
          i--;
        }
      }
      if (rnd.nextBoolean()) {
        objective = rnd.nextBoolean() ? x[rnd.nextInt(n)] : sumObjective();
      }
      if (boundObjective != null) {
        objective = boundObjective;
      }
      for (IntVar v : groundLater) {
        int value = valueOf(v);
        v.domain.in(store.level, v, value, value);
      }
    }

    // one variable in eight ground now, one in eight once the constraints are imposed (more leaves
    // most models unsatisfiable, with few explanations to check)
    private void ground(IntVar v) {
      int choice = ground.nextInt(8);
      if (choice == 0) {
        int value = valueOf(v);
        v.domain.in(store.level, v, value, value);
      } else if (choice == 1) {
        groundLater.add(v);
      }
    }

    private int valueOf(IntVar v) {
      int[] values = new int[v.domain.getSize()];
      int k = 0;
      for (ValueEnumeration e = v.domain.valueEnumeration(); e.hasMoreElements(); ) {
        values[k++] = e.nextElement();
      }
      return values[ground.nextInt(k)];
    }

    private IntVar intVar(String name, int min, int max) {
      IntVar v = new IntVar(store, name + "_" + vars.size(), min, max); // names may repeat
      if (holes != null) {
        punch(v);
      }
      if (ground != null) {
        ground(v);
      }
      vars.add(v);
      return v;
    }

    // holes inside the domain, drawn from their own generator so the model is otherwise the same
    private void punch(IntVar v) {
      for (int k = holes.nextInt(3); k > 0 && v.max() - v.min() >= 2; k--) {
        int h = v.min() + 1 + holes.nextInt(v.max() - v.min() - 1);
        if (v.domain.contains(h) && v.domain.getSize() > 2) {
          v.domain.subtractAdapt(h);
          v.refreshBounds();
        }
      }
    }

    private IntVar sumObjective() {
      IntVar[] list = pick(x, 3);
      int[] w = {1 + rnd.nextInt(3), -1 - rnd.nextInt(2), 1};
      IntVar sum = intVar("obj", -30, 30);
      store.impose(
          new LinearInt(
              new IntVar[] {list[0], list[1], list[2], sum},
              new int[] {w[0], w[1], w[2], -1},
              "==",
              0));
      posted.add(
          "obj = "
              + w[0]
              + "*"
              + list[0].id()
              + " + "
              + w[1]
              + "*"
              + list[1].id()
              + " + "
              + list[2].id());
      return sum;
    }

    private void post(Object c) {
      posted.add(c.toString());
      if (c instanceof Constraint constraint) {
        store.impose(constraint);
      } else {
        @SuppressWarnings("unchecked")
        DecomposedConstraint<Constraint> d = (DecomposedConstraint<Constraint>) c;
        store.imposeDecomposition(d);
      }
    }

    private IntVar[] pick(IntVar[] from, int k) {
      List<IntVar> pool = new ArrayList<>(List.of(from));
      IntVar[] result = new IntVar[Math.min(k, pool.size())];
      for (int i = 0; i < result.length; i++) {
        result[i] =
            repeats != null && i > 0 && repeats.nextInt(3) == 0
                ? result[repeats.nextInt(i)]
                : pool.remove(rnd.nextInt(pool.size()));
      }
      return result;
    }

    private IntVar one() {
      return x[rnd.nextInt(x.length)];
    }

    private IntVar bool() {
      return b[rnd.nextInt(b.length)];
    }

    private int value() {
      return rnd.nextInt(5) - 1;
    }

    /** An automaton of three states over values -1 to 3 on 3 or 4 of the variables. */
    private Regular regular() {
      FsmState[] state = {new FsmState(), new FsmState(), new FsmState()};
      Fsm fsm = new Fsm();
      fsm.initState = state[0];
      for (FsmState s : state) {
        fsm.allStates.add(s);
        for (int t = 1 + rnd.nextInt(2); t > 0; t--) {
          int v = rnd.nextInt(5) - 1;
          fsm.finalStates.add(state[rnd.nextInt(3)]);
          s.addTransition(
              new FsmTransition(new IntervalDomain(v, v + rnd.nextInt(2)), state[rnd.nextInt(3)]));
        }
      }
      return new Regular(fsm, pick(x, 3 + rnd.nextInt(2)));
    }

    /** A unary resource with transition times between 1 to 3 families on 3 to 5 tasks. */
    private UnaryTransition unaryTransition() {
      int k = 3 + rnd.nextInt(3);
      IntVar[] own = pick(x, 3);
      IntVar[] s = new IntVar[k];
      for (int i = 0; i < k; i++) {
        s[i] = i < own.length ? own[i] : intVar("u" + i, -1, 6);
      }
      // durations as constants or variables, possibly zero
      IntVar[] d = rnd.nextBoolean() ? constants(k, 0, 2) : chain("d", k, 0, 2);
      int f = 1 + rnd.nextInt(3);
      int[] family = new int[k];
      for (int i = 0; i < k; i++) {
        family[i] = rnd.nextInt(f);
      }
      int[][] t = new int[f][f];
      for (int[] row : t) {
        for (int g = 0; g < f; g++) {
          row[g] = rnd.nextInt(3);
        }
      }
      IntVar[] o = rnd.nextInt(3) == 0 ? chain("o", k, 0, 1) : null;
      return new UnaryTransition(s, d, family, t, o);
    }

    /** A table of 3 to 6 random tuples on 3 of the variables, as a decision diagram. */
    private ExtensionalSupportMdd mdd() {
      int[][] tuples = new int[3 + rnd.nextInt(4)][3];
      for (int[] t : tuples) {
        for (int k = 0; k < t.length; k++) {
          t[k] = rnd.nextInt(5) - 1;
        }
      }
      return new ExtensionalSupportMdd(pick(x, 3), tuples);
    }

    /**
     * A cost MDD on 3 of the variables with a fourth as its cost: up to two nodes per level, edges
     * with random values and costs, possibly non-deterministic.
     */
    private CostMdd costMdd() {
      IntVar[] v = pick(x, 4);
      int[] level = {1, 2, 2, 3, 3};
      List<int[]> edges = new ArrayList<>();
      int[][] next = {{2, 3}, {4, 5}, {4, 5}, {0}, {0}};
      for (int node = 1; node <= level.length; node++) {
        for (int k = 1 + rnd.nextInt(3); k > 0; k--) {
          int[] targets = next[node - 1];
          edges.add(
              new int[] {node, value(), targets[rnd.nextInt(targets.length)], rnd.nextInt(4)});
        }
      }
      int[] from = edges.stream().mapToInt(e -> e[0]).toArray();
      IntDomain[] label =
          edges.stream()
              .map(e -> new IntervalDomain(e[1], e[1] + rnd.nextInt(2)))
              .toArray(IntDomain[]::new);
      int[] to = edges.stream().mapToInt(e -> e[2]).toArray();
      int[] cost = edges.stream().mapToInt(e -> e[3] - 1).toArray();
      return new CostMdd(Arrays.copyOf(v, 3), level, from, label, cost, to, v[3]);
    }

    /**
     * A cost regular constraint (one resource) or a multi-cost regular one (two) over 3 variables:
     * an automaton of three states over values -1 to 3, with random costs from -1 to 2.
     */
    private Constraint costRegular(int resources) {
      IntVar[] v = pick(x, 3);
      int[][] transition = new int[3][5];
      int[][][] costs = new int[resources][3][5];
      for (int q = 0; q < 3; q++) {
        for (int j = 0; j < 5; j++) {
          transition[q][j] = rnd.nextInt(4) - 1;
          for (int r = 0; r < resources; r++) {
            costs[r][q][j] = rnd.nextInt(4) - 1;
          }
        }
      }
      int[] finals = rnd.nextBoolean() ? new int[] {0, 1, 2} : new int[] {rnd.nextInt(3)};
      IntVar[] cost = new IntVar[resources];
      for (int r = 0; r < resources; r++) {
        cost[r] = rnd.nextBoolean() ? one() : intVar("rc", rnd.nextInt(3) - 2, 2 + rnd.nextInt(3));
      }
      return resources == 1
          ? new CostRegular(v, transition, -1, 0, finals, costs[0], cost[0])
          : new MultiCostRegular(v, transition, -1, 0, finals, costs, cost);
    }

    /** A binary table of random pairs kept domain consistent with bit-sets. */
    private BinaryBitTable binaryBitTable() {
      IntVar[] v = pick(x, 2);
      int[][] tuples = new int[2 + rnd.nextInt(8)][];
      for (int t = 0; t < tuples.length; t++) {
        tuples[t] = new int[] {value(), value()};
      }
      return new BinaryBitTable(v[0], v[1], tuples);
    }

    /** A hybrid table of 2 or 3 columns with random unary restrictions and, rarely, binary ones. */
    private HybridTable hybridTable() {
      IntVar[] v = pick(x, 2 + rnd.nextInt(2));
      Restriction[][] tuples = new Restriction[2 + rnd.nextInt(6)][v.length];
      for (Restriction[] tuple : tuples) {
        for (int i = 0; i < v.length; i++) {
          tuple[i] =
              switch (rnd.nextInt(10)) {
                case 0 -> Restriction.any();
                case 1 -> Restriction.ne(value());
                case 2 -> Restriction.le(value());
                case 3 -> Restriction.ge(value());
                case 4 -> Restriction.in(value(), value(), value());
                case 5 -> Restriction.notIn(value(), value());
                case 6 ->
                    Restriction.column(
                        Restriction.Relation.LE, (i + 1) % v.length, rnd.nextInt(3) - 1);
                default -> Restriction.eq(value());
              };
        }
      }
      return new HybridTable(v, tuples, rnd.nextBoolean());
    }

    // the globals added in 5.0, most with no explanation of their own (explained by replay)
    // arg_max over random nondecreasing tables (ties, offsets, identity positions) of q
    private Constraint argMaxMonotone(IntVar[] q) {
      int n = q.length;
      int[][] f = new int[n][];
      int[] first = new int[n];
      for (int k = 0; k < n; k++) {
        if (rnd.nextInt(4) == 0) {
          continue;
        }
        first[k] = q[k].min() + rnd.nextInt(2) - 1;
        f[k] = new int[2 + rnd.nextInt(q[k].max() - q[k].min() + 2)];
        int v = rnd.nextInt(5) - 2;
        for (int i = 0; i < f[k].length; i++) {
          v += rnd.nextInt(3);
          f[k][i] = v;
        }
      }
      return new ArgMaxMonotone(q, f, first, intVar("i", 0, n + 1), -1);
    }

    private Object recentGlobal() {
      IntVar[] p = pick(x, 3);
      int which = RECENT != null ? RECENT[rnd.nextInt(RECENT.length)] : rnd.nextInt(64);
      return switch (which) {
        case 0 -> new IncreasingNValue(p, intVar("nv", 1, 3));
        case 1 -> new IncreasingSum(p, intVar("is", -2, 8), rnd.nextBoolean());
        case 2 -> new LexChain(new IntVar[][] {pick(x, 2), pick(x, 2)}, rnd.nextBoolean());
        case 3 -> new InterDistance(p, 1 + rnd.nextInt(2));
        case 4 -> new MultiInterDistance(p, 2, 2);
        case 5 ->
            new StockingCost(
                chain("st", 3, 0, 4),
                new int[] {rnd.nextInt(5), rnd.nextInt(5), rnd.nextInt(5)},
                intVar("sc", 0, 8),
                1 + rnd.nextInt(2));
        case 6 -> new Spread(p, rnd.nextInt(6), intVar("sp", 0, 20));
        case 7 -> new Deviation(p, rnd.nextInt(6), intVar("dv", 0, 12));
        case 8 -> {
          // the cost globals check the structure only when ground: posted beside it, as documented
          IntVar[] sn = chain("sn", 4, 1, 4);
          post(new Subcircuit(sn));
          yield new SubcircuitCost(sn, costs(4), intVar("sk", 0, 20));
        }
        case 9 -> {
          IntVar[] cn = chain("cn", 4, 1, 4);
          post(new Circuit(cn));
          yield new CircuitCost(cn, costs(4), intVar("ck", 0, 20));
        }
        case 10 ->
            new Alternative(
                bool(), one(), intVar("ad", 0, 2), pick(b, 2), pick(x, 2), chain("ai", 2, 0, 2));
        case 11 ->
            new Span(
                bool(), one(), intVar("pd", 0, 4), pick(b, 2), pick(x, 2), chain("pi", 2, 0, 2));
        case 12 ->
            new Reservoir(
                p, new int[] {rnd.nextInt(5) - 2, rnd.nextInt(5) - 2, rnd.nextInt(5) - 2}, 0, 2);
        case 13 ->
            new WeightedCompletion(
                p,
                new int[] {1 + rnd.nextInt(2), 1 + rnd.nextInt(2), 1 + rnd.nextInt(2)},
                new int[] {1 + rnd.nextInt(3), 1 + rnd.nextInt(3), 1 + rnd.nextInt(3)},
                intVar("wc", 0, 30));
        case 14 ->
            new KnapsackDP(
                new int[] {3, 2, 4},
                new int[] {2, 2, 3},
                chain("dq", 3, 0, 2),
                intVar("dc", 0, 2 + rnd.nextInt(5)),
                intVar("dp", rnd.nextInt(5), 12));
        case 15 -> new LexOrder(pick(x, 3), pick(x, 3), rnd.nextBoolean());
        case 16 -> network();
        case 17 -> geost();
        case 18 -> {
          IntVar[] c = pick(b, 2 + rnd.nextInt(2));
          IntVar[] v = pick(x, c.length);
          yield new ConditionalSelect(
              Arrays.copyOf(c, v.length), v, rnd.nextBoolean() ? one() : p[0]);
        }
        case 19 ->
            new Cumulatives(
                p,
                chain("cd", 3, 0, 2),
                pick(x, 3),
                pick(x, 3),
                new IntVar[] {one(), intVar("cb", -1, 2)},
                rnd.nextBoolean(),
                1,
                rnd.nextBoolean() ? null : pick(b, 3));
        case 20 -> routes();
        case 21 ->
            new CumulativeOptional(
                p, constants(3, 1, 3), constants(3, 1, 2), constant(2), pick(b, 3));
        case 22 ->
            new CumulativeUnaryOptional(
                p, constants(3, 1, 3), constants(3, 1, 1), constant(1), pick(b, 3));
        case 23 -> {
          // optional tasks as uses 0..1 of a unary resource, with the rules over optional tasks
          CumulativeUnary unary =
              new CumulativeUnary(p, constants(3, 1, 3), pick(b, 3), constant(1), true, true);
          unary.setOptionalRules(rnd.nextBoolean());
          yield unary;
        }
        case 24 ->
            new Reservoir(
                p,
                new int[] {rnd.nextInt(5) - 2, rnd.nextInt(5) - 2, rnd.nextInt(5) - 2},
                rnd.nextInt(2),
                0,
                2,
                new IntVar[] {p[0]},
                new IntVar[] {p[1 + rnd.nextInt(2)]},
                new int[] {rnd.nextInt(3) - 1});
        case 25 -> precedenceCost();
        case 26 ->
            new WeightedCompletion(
                p,
                new int[] {1 + rnd.nextInt(2), 1 + rnd.nextInt(2), rnd.nextInt(3)},
                new int[] {1 + rnd.nextInt(2), rnd.nextInt(3), 1 + rnd.nextInt(2)},
                new int[] {1 + rnd.nextInt(3), 1 + rnd.nextInt(3), rnd.nextInt(3)},
                2,
                intVar("wp", 0, 30));
        case 27 ->
            new LateCount(
                p,
                new int[] {1 + rnd.nextInt(2), rnd.nextInt(3), 1 + rnd.nextInt(2)},
                new int[] {rnd.nextInt(5), rnd.nextInt(5), rnd.nextInt(5)},
                intVar("lc", 0, 1 + rnd.nextInt(2)));
        case 28 -> convexAllocation(p);
        case 29 -> {
          // the preemptive flow check alone, unit or larger uses, with or without compulsory parts
          int k = 3 + rnd.nextInt(2);
          HornFlow flow =
              new HornFlow(
                  pick(x, k),
                  constants(k, 1, 3),
                  rnd.nextBoolean() ? constants(k, 1, 1) : chain("hr", k, 1, 2),
                  rnd.nextBoolean() ? constant(1 + rnd.nextInt(2)) : intVar("hc", 1, 3));
          flow.useCompulsoryParts(rnd.nextBoolean());
          yield flow;
        }
        case 30 -> valuesWithDifferences();
        case 31 -> unaryEarlinessTardiness(p);
        case 32 -> colouredTree();
        case 33 -> spanningTree();
        case 34 ->
            new LateCount(
                p,
                new int[] {1 + rnd.nextInt(2), rnd.nextInt(3), 1 + rnd.nextInt(2)},
                new int[] {rnd.nextInt(5), rnd.nextInt(5), rnd.nextInt(5)},
                new int[] {rnd.nextInt(4), 1 + rnd.nextInt(3), rnd.nextInt(4)},
                intVar("wl", 0, 2 + rnd.nextInt(4)));
        case 36 -> symmetricGcc();
        case 37 -> cardinalityMatrix();
        case 38 -> new Same(pick(x, 3), pick(x, 3));
        case 39 -> new UsedBy(pick(x, 3), pick(x, 2));
        case 40 ->
            new AllDifferentLists(
                new IntVar[][] {pick(x, 2), pick(x, 2), pick(x, 2)},
                rnd.nextBoolean() ? new int[0][] : new int[][] {{rnd.nextInt(3), rnd.nextInt(3)}});
        case 41 -> {
          IntVar[] ca = chain("ca", 3, 1, 4);
          post(new Alldifferent(ca));
          int[][] c = costs(4);
          yield new CostAlldifferent(ca, new int[][] {c[0], c[1], c[2]}, intVar("cc", 0, 15));
        }
        case 42 ->
            new MinOfSums(
                pick(x, 2),
                new IntVar[] {intVar("my", -1, 3), rnd.nextBoolean() ? null : intVar("mz", 0, 2)},
                intVar("mm", -2, 7));
        case 43 -> arcTimes();
        case 44 -> graph();
        case 45 -> xorSystem();
        case 46 -> exactCover();
        case 47 -> new Decreasing(pick(x, 2 + rnd.nextInt(2)), rnd.nextBoolean());
        case 48 -> conjunctionSum();
        case 49 -> maxCliqueBound();
        case 50 -> costNetworkBound();
        case 51 -> timeIndexedBound();
        case 52 -> tspKOpt();
        case 53 -> sequenceMdd();
        case 54 -> tableCover();
        case 55 -> mulSaturated();
        case 56 -> costGcc();
        case 57 -> weightedSubcircuits();
        case 58 ->
            new SoftAlldifferent(
                pick(x, 2 + rnd.nextInt(3)),
                intVar("sa", 0, 2 + rnd.nextInt(5)),
                rnd.nextBoolean()
                    ? ViolationMeasure.DECOMPOSITION_BASED
                    : ViolationMeasure.VARIABLE_BASED);
        case 59 -> softGcc();
        case 60 -> stretch();
        case 61, 62, 63 -> weightedGraph(which - 61);
        default -> new OverlappingAlldiff(pick(x, 3), pick(x, 3));
      };
    }

    // a global cardinality of 2 or 3 variables over 2 or 3 values with an assignment cost
    private CostGCC costGcc() {
      int m = 2 + rnd.nextInt(2);
      int offset = rnd.nextInt(2);
      IntVar[] v = pick(x, 2 + rnd.nextInt(2));
      int[][] c = new int[v.length][m];
      for (int[] row : c) {
        for (int j = 0; j < m; j++) {
          row[j] = rnd.nextInt(4);
        }
      }
      IntVar[] counters = new IntVar[m];
      for (int j = 0; j < m; j++) {
        counters[j] = rnd.nextInt(3) == 0 ? one() : intVar("gk", 0, v.length);
      }
      return new CostGCC(v, c, counters, intVar("gc", 0, 3 * v.length), offset);
    }

    // successors of 3 or 4 nodes from 1 split into 2 tours, with a cost per tour and in all
    private WeightedSubcircuits weightedSubcircuits() {
      int n = 3 + rnd.nextInt(2);
      IntVar[] succ = chain("ws", n, 1, n);
      IntVar[] tour = new IntVar[n];
      for (int i = 0; i < n; i++) {
        tour[i] = intVar("wt", 0, 2);
      }
      IntVar[] tourCost = {intVar("wa", 0, 4 * n), intVar("wb", 0, 4 * n)};
      return new WeightedSubcircuits(succ, tour, costs(n), tourCost, intVar("wk", 0, 5 * n));
    }

    // the four forms of a soft global cardinality over 2 to 4 variables and 2 values
    private SoftGCC softGcc() {
      IntVar[] v = pick(x, 2 + rnd.nextInt(3));
      int[] values = {value(), value() + 3};
      int k = values.length;
      IntVar cost = intVar("sg", 0, 2 + rnd.nextInt(6));
      ViolationMeasure measure =
          rnd.nextBoolean() ? ViolationMeasure.VALUE_BASED : ViolationMeasure.VARIABLE_BASED;
      int[] lower = new int[k];
      int[] upper = new int[k];
      for (int j = 0; j < k; j++) {
        lower[j] = rnd.nextInt(2);
        upper[j] = lower[j] + rnd.nextInt(3);
      }
      return switch (rnd.nextInt(3)) {
        case 0 -> new SoftGCC(v, chain("sh", k, 0, v.length), values, lower, upper, cost, measure);
        case 1 -> new SoftGCC(v, lower, upper, values, chain("ss", k, 0, v.length), cost, measure);
        default ->
            new SoftGCC(
                v, chain("sh", k, 0, v.length), values, chain("ss", k, 0, v.length), cost, measure);
      };
    }

    // stretches of the values 0 to 2 over 3 to 5 variables
    private Stretch stretch() {
      int k = 2 + rnd.nextInt(2);
      int[] values = new int[k];
      int[] min = new int[k];
      int[] max = new int[k];
      for (int i = 0; i < k; i++) {
        values[i] = i;
        min[i] = 1 + rnd.nextInt(2);
        max[i] = min[i] + rnd.nextInt(3);
      }
      return new Stretch(values, min, max, pick(x, 3 + rnd.nextInt(3)));
    }

    // a Steiner tree, a spanning tree or a bounded path of 3 or 4 nodes with edge weights 0 to 3
    private Object weightedGraph(int kind) {
      int n = 3 + rnd.nextInt(2);
      int m = n - 1 + rnd.nextInt(3);
      int[] from = new int[m];
      int[] to = new int[m];
      int[] w = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = rnd.nextInt(n);
        to[e] = (from[e] + 1 + rnd.nextInt(n - 1)) % n;
        w[e] = rnd.nextInt(4);
      }
      IntVar[] es = bools("we", m);
      boolean directed = rnd.nextBoolean();
      IntVar cost = intVar("wg", 0, 3 * m);
      IntVar root = intVar("wr", 0, n - 1);
      return switch (kind) {
        case 0 -> new Steiner(from, to, w, root, chain("wn", n, 0, 1), es, cost, 0, directed);
        case 1 -> new WeightedSpanningTree(n, from, to, w, root, es, cost, 0, directed);
        default ->
            new BoundedPath(
                from,
                to,
                w,
                root,
                intVar("wz", 0, n - 1),
                chain("wn", n, 0, 1),
                es,
                cost,
                0,
                directed);
      };
    }

    // a 0/1 variable of the model or a new one, for the graphs and covers of the globals below
    private IntVar[] bools(String name, int k) {
      IntVar[] y = new IntVar[k];
      for (int i = 0; i < k; i++) {
        y[i] = rnd.nextInt(4) == 0 ? bool() : intVar(name + i, 0, 1);
      }
      return y;
    }

    // a dag, forest, reachability, tree or path of 3 to 5 nodes over node and edge Booleans, as
    // the front end posts the graph built-ins
    private Object graph() {
      int n = 3 + rnd.nextInt(3);
      int m = n - 1 + rnd.nextInt(4);
      int[] from = new int[m];
      int[] to = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = rnd.nextInt(n);
        to[e] = rnd.nextInt(10) == 0 ? from[e] : (from[e] + 1 + rnd.nextInt(n - 1)) % n;
      }
      IntVar[] ns = chain("gn", n, 0, 1);
      IntVar[] es = bools("ge", m);
      boolean directed = rnd.nextBoolean();
      if (rnd.nextBoolean()) {
        // enough edges that the graph property decides the model
        post(new SumBool(es, ">=", constant(1 + rnd.nextInt(m))));
      }
      return switch (rnd.nextInt(5)) {
        case 0 -> new Dag(from, to, ns, es);
        case 1 -> new Forest(ns, es, from, to);
        case 2 -> new Reachable(from, to, intVar("gr", 0, n - 1), ns, es, directed);
        case 3 -> new Tree(from, to, intVar("gt", 0, n - 1), ns, es, directed);
        default ->
            new Path(from, to, intVar("gs", 0, n - 1), intVar("ge", 0, n - 1), ns, es, directed);
      };
    }

    // one to three parity rows over the Booleans and new 0/1 variables (XorSystemDetector)
    private XorSystem xorSystem() {
      IntVar[] pool = Arrays.copyOf(b, b.length + 2);
      pool[b.length] = intVar("xs", 0, 1);
      pool[b.length + 1] = intVar("xs", 0, 1);
      int rows = 1 + rnd.nextInt(3);
      IntVar[][] r = new IntVar[rows][];
      int[] parity = new int[rows];
      for (int i = 0; i < rows; i++) {
        r[i] = pick(pool, 1 + rnd.nextInt(4));
        parity[i] = rnd.nextInt(2);
      }
      return new XorSystem(r, parity);
    }

    // options covering 2 to 4 elements exactly once, alone or beside the rows of the cover
    // (ExactCoverDetector keeps the rows)
    private ExactCover exactCover() {
      int n = 2 + rnd.nextInt(3);
      int k = 2 + rnd.nextInt(5);
      int[][] sets = new int[k][];
      for (int o = 0; o < k; o++) {
        sets[o] = rnd.ints(0, n).distinct().limit(1 + rnd.nextInt(n)).sorted().toArray();
      }
      IntVar[] options = bools("eo", k);
      ExactCover cover = new ExactCover(options, sets, n);
      if (rnd.nextBoolean()) {
        for (int e = 0; e < n; e++) {
          List<IntVar> row = new ArrayList<>();
          for (int o = 0; o < k; o++) {
            if (Arrays.binarySearch(sets[o], e) >= 0) {
              row.add(options[o]);
            }
          }
          int[] w = new int[row.size()];
          Arrays.fill(w, 1);
          post(new LinearInt(row.toArray(IntVar[]::new), w, "==", 1));
        }
      }
      return cover;
    }

    // a minimized weighted sum of indicators of conjunctions of value literals, posted with its
    // definition and the bound on it (ConjunctionSumDetector)
    private ConjunctionSum conjunctionSum() {
      heavy();
      int terms = 2 + rnd.nextInt(4);
      IntVar[][] termVars = new IntVar[terms][];
      int[][] termValues = new int[terms][];
      boolean[][] termEq = new boolean[terms][];
      int[] weights = new int[terms];
      IntVar[] indicators = new IntVar[terms + 1];
      int[] w = new int[terms + 1];
      for (int t = 0; t < terms; t++) {
        termVars[t] = pick(x, 1 + rnd.nextInt(2));
        termValues[t] = new int[termVars[t].length];
        termEq[t] = new boolean[termVars[t].length];
        PrimitiveConstraint conjunction = null;
        for (int l = 0; l < termVars[t].length; l++) {
          termValues[t][l] = value() + 1;
          termEq[t][l] = rnd.nextInt(3) > 0;
          PrimitiveConstraint literal =
              termEq[t][l]
                  ? new XeqC(termVars[t][l], termValues[t][l])
                  : new XneqC(termVars[t][l], termValues[t][l]);
          conjunction = conjunction == null ? literal : new And(conjunction, literal);
        }
        weights[t] = 1 + rnd.nextInt(3);
        indicators[t] = intVar("ci", 0, 1);
        w[t] = weights[t];
        post(new Reified(conjunction, indicators[t]));
      }
      IntVar sum = intVar("cs", 0, 12);
      indicators[terms] = sum;
      w[terms] = -1;
      ConjunctionSum bound = new ConjunctionSum(termVars, termValues, termEq, weights, sum);
      post(new LinearInt(indicators, w, "==", 0));
      boundObjective = sum;
      return bound;
    }

    // a maximized sum of 0/1 variables in conflict, as minus a minimized one, with the conflicts
    // and the sum posted (MaxCliqueDetector)
    private MaxCliqueBound maxCliqueBound() {
      heavy();
      int n = 3 + rnd.nextInt(4);
      IntVar[] v = bools("mc", n);
      int[][] conflicts = new int[n][];
      for (int i = 0; i < n; i++) {
        List<Integer> js = new ArrayList<>();
        for (int j = i + 1; j < n; j++) {
          if (rnd.nextBoolean()) {
            js.add(j);
          }
        }
        conflicts[i] = js.stream().mapToInt(Integer::intValue).toArray();
      }
      IntVar sum = intVar("ms", 0, n);
      MaxCliqueBound bound = new MaxCliqueBound(v, conflicts, sum);
      for (int i = 0; i < n; i++) {
        for (int j : conflicts[i]) {
          post(
              rnd.nextBoolean()
                  ? new BoolClause(new IntVar[0], new IntVar[] {v[i], v[j]})
                  : new LinearInt(new IntVar[] {v[i], v[j]}, new int[] {1, 1}, "<=", 1));
        }
      }
      IntVar[] terms = Arrays.copyOf(v, n + 1);
      terms[n] = sum;
      int[] w = new int[n + 1];
      Arrays.fill(w, 1);
      w[n] = -1;
      post(new LinearInt(terms, w, "==", 0));
      IntVar minus = intVar("mo", -n, 0);
      post(new XplusYeqC(sum, minus, 0));
      boundObjective = minus;
      return bound;
    }

    // a cost function network over 2 to 4 variables of the model: unary and binary costs as
    // tables onto cost variables, hard costs left out of the tables, their sum minimized
    // (CostNetworkDetector)
    private CostNetworkBound costNetworkBound() {
      heavy();
      IntVar[] v = pick(x, 2 + rnd.nextInt(3));
      int n = v.length;
      int[][] values = new int[n][];
      for (int i = 0; i < n; i++) {
        values[i] = new int[v[i].getSize()];
        int k = 0;
        for (ValueEnumeration e = v[i].dom().valueEnumeration(); e.hasMoreElements(); ) {
          values[i][k++] = e.nextElement();
        }
      }
      long hard = CostNetwork.HARD;
      int constant = rnd.nextInt(3);
      CostNetwork network = new CostNetwork(values);
      network.addConstant(constant);
      List<IntVar> costs = new ArrayList<>();
      List<Constraint> tables = new ArrayList<>();
      for (int i = 0; i < n; i++) {
        List<int[]> tuples = new ArrayList<>();
        for (int a = 0; a < values[i].length; a++) {
          long c = rnd.nextInt(12) == 0 ? hard : rnd.nextInt(4);
          network.addUnary(i, a, c);
          if (c != hard) {
            tuples.add(new int[] {values[i][a], (int) c});
          }
        }
        IntVar u = intVar("cu", 0, 3);
        costs.add(u);
        tables.add(new Table(new IntVar[] {v[i], u}, tuples.toArray(int[][]::new)));
        for (int j = i + 1; j < n; j++) {
          if (rnd.nextInt(3) == 0) {
            continue;
          }
          long[] f = new long[values[i].length * values[j].length];
          List<int[]> pairs = new ArrayList<>();
          for (int k = 0; k < f.length; k++) {
            f[k] = rnd.nextInt(10) == 0 ? hard : rnd.nextInt(4);
            if (f[k] != hard) {
              pairs.add(
                  new int[] {
                    values[i][k / values[j].length], values[j][k % values[j].length], (int) f[k]
                  });
            }
          }
          network.addBinary(i, j, f);
          IntVar c = intVar("cb", 0, 3);
          costs.add(c);
          tables.add(new Table(new IntVar[] {v[i], v[j], c}, pairs.toArray(int[][]::new)));
        }
      }
      IntVar z = intVar("cz", 0, 40);
      CostNetworkBound bound = new CostNetworkBound(z, false, v, network);
      tables.forEach(this::post);
      costs.add(z);
      int[] w = new int[costs.size()];
      Arrays.fill(w, 1);
      w[w.length - 1] = -1;
      post(new LinearInt(costs.toArray(IntVar[]::new), w, "==", -constant));
      boundObjective = z;
      return bound;
    }

    // two or three tasks on a cumulative resource before a minimized makespan, with the
    // time-indexed bound over the rows of the precedences (Solve with org.jacop.lp.timeIndexed)
    private Constraint timeIndexedBound() {
      heavy();
      int n = 3 + rnd.nextInt(2);
      int horizon = 7;
      int cap = 1 + rnd.nextInt(3);
      IntVar c = intVar("tm", 1, horizon);
      IntVar[] s = new IntVar[n];
      IntVar[] dv = new IntVar[n];
      IntVar[] uv = new IntVar[n];
      List<LinearForm> rows = new ArrayList<>();
      for (int j = 0; j < n; j++) {
        int dur = 1 + rnd.nextInt(3);
        s[j] = intVar("ts", 0, horizon - dur);
        dv[j] = constant(dur);
        uv[j] = constant(1 + rnd.nextInt(cap));
        rows.add(new LinearForm(new IntVar[] {s[j], c}, new long[] {1, -1}, -dur, LinearForm.LE));
        post(new XplusClteqZ(s[j], dur, c));
      }
      post(new Cumulative(s, dv, uv, constant(cap)));
      boundObjective = c;
      TimeIndexedBound bound = TimeIndexedBound.of(store, c, false, rows);
      return bound != null ? bound : new XlteqC(c, horizon);
    }

    // a symmetric travelling salesman tour of 4 or 5 nodes, its minimized length posted with
    // elements, and the k-opt dominance (GiantTourDetector with org.jacop.fz.tspKOpt)
    private TspKOpt tspKOpt() {
      heavy();
      int n = 4 + rnd.nextInt(2);
      long[][] d = new long[n][n];
      for (int v = 0; v < n; v++) {
        d[v][v] = 100;
        for (int w = v + 1; w < n; w++) {
          d[v][w] = 1 + rnd.nextInt(9);
          d[w][v] = d[v][w];
        }
      }
      IntVar[] succ = chain("tk", n, 0, n - 1);
      // a successor ground after the imposition would constrain the tour (lcg.fuzz.ground)
      groundLater.removeAll(Arrays.asList(succ));
      // an arc a hole removes is missing both ways, longer than any tour, as GiantTourDetector
      // makes it: the rule holds only when nothing but the lengths constrains the tour
      for (int v = 0; v < n; v++) {
        for (int w = 0; w < n; w++) {
          if (!succ[v].domain.contains(w)) {
            d[v][w] = 100;
            d[w][v] = 100;
          }
        }
      }
      post(new Circuit(succ, 0));
      IntVar[] arcs = new IntVar[n + 1];
      int[] w = new int[n + 1];
      for (int v = 0; v < n; v++) {
        // without holes: a length the tour cannot take would constrain it
        arcs[v] = new IntVar(store, "tl" + vars.size(), 1, 100);
        vars.add(arcs[v]);
        w[v] = 1;
        post(
            new ElementInteger(
                succ[v], Arrays.stream(d[v]).mapToInt(l -> (int) l).toArray(), arcs[v], -1));
      }
      IntVar length = new IntVar(store, "tt" + vars.size(), 0, 9 * n);
      vars.add(length);
      arcs[n] = length;
      w[n] = -1;
      post(new LinearInt(arcs, w, "==", 0));
      boundObjective = length;
      return rnd.nextBoolean() ? new TspKOpt(succ, 0, d) : new TspKOpt(succ, 0, d, length);
    }

    // a circuit of 3 or 4 nodes from the depot with arrival and departure times, the times posted
    // as conditional precedences, and the diagram over them (SequenceMddDetector)
    private SequenceMdd sequenceMdd() {
      heavy();
      int n = 3 + rnd.nextInt(2);
      boolean pred = rnd.nextBoolean();
      IntVar[] arcs = chain("sa", n, 0, n - 1);
      IntVar[] in = chain("si", n, 0, 5);
      IntVar[] out = chain("so", n, 0, 5);
      int none = SequenceMdd.NONE;
      int[][] travel = new int[n][n];
      for (int[] row : travel) {
        for (int j = 0; j < n; j++) {
          row[j] = rnd.nextInt(5) == 0 ? none : rnd.nextInt(3);
        }
      }
      int[] delta = new int[n];
      for (int j = 0; j < n; j++) {
        delta[j] = rnd.nextInt(5) == 0 ? none : rnd.nextInt(2);
      }
      SequenceMdd mdd =
          new SequenceMdd(arcs, pred, 0, in, out, travel, delta, 0, 1 + rnd.nextInt(3));
      post(new Circuit(arcs, 0));
      for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
          if (i != j && travel[i][j] != none) {
            post(
                new IfThen(
                    pred ? new XeqC(arcs[j], i) : new XeqC(arcs[i], j),
                    new XplusClteqZ(out[i], travel[i][j], in[j])));
          }
        }
      }
      for (int j = 1; j < n; j++) {
        if (delta[j] != none) {
          post(new XplusClteqZ(in[j], delta[j], out[j]));
        }
      }
      return mdd;
    }

    // groups of variables, all different, each in a table, and the cover of their values; exact
    // when the variables take every value (TableCoverDetector)
    private TableCover tableCover() {
      int groups = 2 + rnd.nextInt(2);
      int[] size = new int[groups];
      int total = 0;
      for (int i = 0; i < groups; i++) {
        size[i] = 1 + rnd.nextInt(2);
        total += size[i];
      }
      boolean exact = rnd.nextBoolean();
      int values = exact ? total : total + 1 + rnd.nextInt(2);
      IntVar[][] g = new IntVar[groups][];
      int[][][] tuples = new int[groups][][];
      List<IntVar> all = new ArrayList<>();
      for (int i = 0; i < groups; i++) {
        g[i] = chain("tc", size[i], 0, values - 1);
        all.addAll(List.of(g[i]));
        tuples[i] = new int[1 + rnd.nextInt(5)][size[i]];
        for (int[] tuple : tuples[i]) {
          for (int l = 0; l < size[i]; l++) {
            tuple[l] = rnd.nextInt(values);
          }
        }
      }
      TableCover cover = new TableCover(g, tuples, exact);
      post(new Alldifferent(all.toArray(IntVar[]::new)));
      for (int i = 0; i < groups; i++) {
        post(new Table(g[i], tuples[i]));
      }
      return cover;
    }

    // a product that saturates at the ends of the integer range, small or near the ends
    private XmulYeqZSaturated mulSaturated() {
      if (rnd.nextBoolean()) {
        return new XmulYeqZSaturated(one(), one(), rnd.nextBoolean() ? one() : intVar("mz", -6, 9));
      }
      boolean negative = rnd.nextBoolean();
      int base = (IntDomain.MAX_INT - 6) / 3 + rnd.nextInt(3);
      IntVar f = negative ? intVar("mf", -5, -2) : intVar("mf", 2, 5);
      IntVar g = intVar("mg", base, base + 3);
      IntVar z =
          negative
              ? intVar("mp", IntDomain.MIN_INT, IntDomain.MIN_INT + 12)
              : intVar("mp", IntDomain.MAX_INT - 12, IntDomain.MAX_INT);
      return new XmulYeqZSaturated(f, g, z);
    }

    // the implications with a negated control the front end posts for an eliminated control
    // (Support.negateControl), alone or nested
    private PrimitiveConstraint negatedImplication() {
      IntVar[] p = pick(x, 2);
      PrimitiveConstraint c =
          rnd.nextBoolean()
              ? new ImpliesNot(bool(), primitive(1))
              : new XplusClteqZImpliedNot(bool(), p[0], value(), p[1]);
      return switch (rnd.nextInt(4)) {
        case 0 -> new Not(c);
        case 1 -> new Reified(c, bool());
        default -> c;
      };
    }

    // a BooleanVar of the model or a new one
    private BooleanVar booleanVar() {
      IntVar v = bool();
      if (v instanceof BooleanVar bv) {
        return bv;
      }
      BooleanVar fresh = new BooleanVar(store, "bv" + vars.size());
      vars.add(fresh);
      return fresh;
    }

    // the Boolean and small table constraints the front end posts for the Boolean built-ins
    private Constraint booleanVector() {
      IntVar[] p = pick(x, 2);
      return switch (rnd.nextInt(10)) {
        case 0 -> new BoolClause(pick(b, rnd.nextInt(3)), pick(b, 1 + rnd.nextInt(2)));
        case 1 -> new AndBoolVector(pick(b, 2 + rnd.nextInt(2)), bool());
        case 2 -> new OrBoolVector(pick(b, 2 + rnd.nextInt(2)), bool());
        case 3 -> new EqBool(pick(b, 2 + rnd.nextInt(2)), bool());
        case 4 -> new IfThenBool(bool(), bool(), bool());
        case 5 -> new IfThenElseBool(booleanVar(), booleanVar(), booleanVar());
        case 6 -> new XmulYeqC(p[0], p[1], value() * 2);
        case 7 -> new OrBoolWatched(pick(b, 2 + rnd.nextInt(2)), bool(), rnd.nextBoolean());
        case 8 ->
            new ElementBool(
                one(),
                new int[] {rnd.nextInt(2), rnd.nextInt(2), rnd.nextInt(2), 1, 0},
                bool(),
                -2);
        default -> {
          int[][] tuples = {{value(), value()}, {value(), value()}, {value(), value()}};
          yield rnd.nextBoolean()
              ? new NegativeTable(p, tuples)
              : new TableReified(p, tuples, bool(), rnd.nextBoolean());
        }
      };
    }

    // arc-time precedences of 3 or 4 nodes over successors and times among the variables
    private ArcTimes arcTimes() {
      int n = 3 + rnd.nextInt(2);
      IntVar[] succ = chain("as", n, 0, n - 1);
      IntVar[] times = pick(x, n);
      long[][] lag = new long[n][];
      for (int v = 0; v < n; v++) {
        if (rnd.nextInt(4) > 0) {
          lag[v] = new long[n];
          for (int w = 0; w < n; w++) {
            lag[v][w] = rnd.nextInt(4) == 0 ? ArcTimes.NO_LAG : rnd.nextInt(4) - 1;
          }
        }
      }
      return new ArcTimes(succ, 0, times, lag);
    }

    // a 2 x 2 or 2 x 3 matrix of the 0/1 variables and the variables, with counted rows and columns
    private SymmetricGCC symmetricGcc() {
      int m = 2 + rnd.nextInt(2);
      IntVar[] both = new IntVar[b.length + x.length];
      System.arraycopy(b, 0, both, 0, b.length);
      System.arraycopy(x, 0, both, b.length, x.length);
      IntVar[] cells = pick(both, 2 * m);
      IntVar[][] matrix = {Arrays.copyOf(cells, m), Arrays.copyOfRange(cells, m, 2 * m)};
      IntVar[] rows = {count(m), count(m)};
      IntVar[] cols = new IntVar[m];
      for (int c = 0; c < m; c++) {
        cols[c] = count(2);
      }
      return new SymmetricGCC(matrix, rows, cols);
    }

    // a count from 0 to at most max, or one of the variables
    private IntVar count(int max) {
      return rnd.nextInt(3) == 0 ? one() : intVar("sc", rnd.nextInt(2), 1 + rnd.nextInt(max));
    }

    // a 2 x 2 matrix of the variables with the counts of one or two values in its rows and columns
    private CardinalityMatrix cardinalityMatrix() {
      IntVar[] cells = pick(x, 4);
      IntVar[][] matrix = {{cells[0], cells[1]}, {cells[2], cells[3]}};
      int[] values = rnd.nextBoolean() ? new int[] {1} : new int[] {0, 2};
      IntVar[][] rows = new IntVar[2][values.length];
      IntVar[][] cols = new IntVar[2][values.length];
      for (int i = 0; i < 2; i++) {
        for (int k = 0; k < values.length; k++) {
          rows[i][k] = count(2);
          cols[i][k] = count(2);
        }
      }
      return new CardinalityMatrix(matrix, values, rows, cols);
    }

    // Values over 4 or 5 variables, some pairs of which other constraints force to differ, so that
    // Values reads a difference graph and its clique at the root
    private Values valuesWithDifferences() {
      IntVar[] v = pick(x, 4 + rnd.nextInt(2));
      int pairs = 2 + rnd.nextInt(4);
      for (int k = 0; k < pairs; k++) {
        IntVar[] e = pick(v, 2);
        if (rnd.nextBoolean()) {
          post(new XneqY(e[0], e[1]));
        } else {
          IntVar t = intVar("vd", 1, 1 + rnd.nextInt(3));
          post(rnd.nextBoolean() ? new Distance(e[0], e[1], t) : new XplusYeqZ(e[1], t, e[0]));
        }
      }
      return new Values(v, intVar("nv", 1, 2 + rnd.nextInt(4)));
    }

    // sum of p = total and cost >= sum of random convex costs (absolute values, squares, squared
    // dead zones, affine functions), sometimes with the reduced-cost bounds only
    private ConvexAllocation convexAllocation(IntVar[] p) {
      ConvexCost[] f = new ConvexCost[p.length];
      for (int i = 0; i < p.length; i++) {
        long w = 1 + rnd.nextInt(2);
        long c = rnd.nextInt(5) - 1;
        f[i] =
            switch (rnd.nextInt(4)) {
              case 0 -> ConvexCost.abs(w, 1, -c);
              case 1 -> ConvexCost.square(w, 1, -c);
              case 2 -> ConvexCost.squaredMax(w, new long[] {1, -1}, new long[] {-c, c - 1});
              default -> ConvexCost.linear(rnd.nextInt(5) - 2, 0).plus(ConvexCost.abs(w, 1, -c));
            };
      }
      IntVar total = rnd.nextBoolean() ? intVar("at", 0, 6) : one();
      ConvexAllocation a = new ConvexAllocation(p, f, total, intVar("ac", 0, 6 + rnd.nextInt(20)));
      a.lagrangianOnly(rnd.nextInt(3) == 0);
      return a;
    }

    // three tasks of lengths 1 or 2 on one machine (or two on one and one alone), earliness and
    // tardiness at most a cost variable
    private UnaryEarlinessTardiness unaryEarlinessTardiness(IntVar[] p) {
      int[] d = {1 + rnd.nextInt(2), 1 + rnd.nextInt(2), 1 + rnd.nextInt(2)};
      boolean split = rnd.nextBoolean();
      int[][] machines = split ? new int[][] {{0, 1}} : new int[][] {{0, 1, 2}};
      int[] owner = {0, 0, split ? -1 : 0};
      int[][] terms = new int[p.length][];
      for (int i = 0; i < p.length; i++) {
        terms[i] = new int[] {i, rnd.nextInt(5), rnd.nextInt(3), rnd.nextInt(3)};
      }
      return new UnaryEarlinessTardiness(p, d, machines, owner, terms, intVar("uet", 0, 12));
    }

    // a spanning tree of 3 nodes over the Booleans b as edges, with colour limits and a cost
    private ColouredSpanningTreeBound colouredTree() {
      int m = b.length;
      int[] from = new int[m];
      int[] to = new int[m];
      int[] w = new int[m];
      int[] colours = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = rnd.nextInt(3);
        to[e] = rnd.nextInt(3);
        w[e] = rnd.nextInt(4);
        colours[e] = rnd.nextInt(3) - 1;
      }
      int[] caps = {rnd.nextInt(2), 1 + rnd.nextInt(1)};
      return new ColouredSpanningTreeBound(
          3, from, to, w, colours, caps, b, rnd.nextBoolean() ? one() : intVar("ct", 0, 8), 0);
    }

    // the minimum spanning tree bound of 3 nodes over the Booleans b as edges
    private SpanningTreeBound spanningTree() {
      int m = b.length;
      int[] from = new int[m];
      int[] to = new int[m];
      int[] w = new int[m];
      for (int e = 0; e < m; e++) {
        from[e] = rnd.nextInt(3);
        to[e] = rnd.nextInt(3);
        w[e] = rnd.nextInt(4);
      }
      return new SpanningTreeBound(3, from, to, w, b, intVar("st", 0, 6), 0);
    }

    // three starts under precedences with lags, earliness and tardiness at most a cost variable
    private PrecedenceCost precedenceCost() {
      IntVar[] p = pick(x, 3);
      List<int[]> prec = new ArrayList<>();
      for (int j = 1; j < p.length; j++) {
        for (int i = 0; i < j; i++) {
          if (rnd.nextBoolean()) {
            prec.add(new int[] {i, j, rnd.nextInt(3) - 1});
          }
        }
      }
      int[][] terms = new int[p.length][];
      for (int i = 0; i < p.length; i++) {
        terms[i] = new int[] {i, rnd.nextInt(5), rnd.nextInt(3), rnd.nextInt(3)};
      }
      return new PrecedenceCost(p, prec.toArray(new int[0][]), terms, intVar("pc", 0, 12));
    }

    // routes from depot 0 over two or three other nodes, two arcs on the shared Booleans (few
    // fresh literals, so the reference search stays small)
    private Routes routes() {
      int n = 3 + rnd.nextInt(2);
      List<int[]> arcs = new ArrayList<>();
      for (int t = 0; t < n; t++) {
        for (int h = 0; h < n; h++) {
          if (t != h ? rnd.nextInt(3) != 0 : t != 0 && rnd.nextInt(4) == 0) {
            arcs.add(new int[] {t, h});
          }
        }
      }
      int[] tails = new int[arcs.size()];
      int[] heads = new int[arcs.size()];
      IntVar[] literals = new IntVar[arcs.size()];
      IntVar[] shared = pick(b, 2);
      for (int k = 0; k < tails.length; k++) {
        tails[k] = arcs.get(k)[0];
        heads[k] = arcs.get(k)[1];
        literals[k] = k < shared.length ? shared[k] : intVar("ra", 0, 1);
      }
      if (rnd.nextBoolean()) {
        return new Routes(tails, heads, literals);
      }
      int[] demands = new int[n];
      for (int v = 1; v < n; v++) {
        demands[v] = rnd.nextInt(4);
      }
      return new Routes(tails, heads, literals, demands, 2 + rnd.nextInt(5));
    }

    // a flow of 0 to 2 units from node 0 to node 3 over five arcs, some on the variables
    private NetworkFlow network() {
      NetworkBuilder net = new NetworkBuilder();
      int supply = rnd.nextInt(3);
      Node[] node = {
        net.addNode("s", supply),
        net.addNode("a", 0),
        net.addNode("b", 0),
        net.addNode("t", -supply)
      };
      int[][] arcs = {{0, 1}, {0, 2}, {1, 3}, {2, 3}, {1, 2}};
      IntVar[] flow = pick(x, arcs.length);
      for (int k = 0; k < arcs.length; k++) {
        int weight = rnd.nextInt(4);
        if (rnd.nextInt(4) == 0 || k >= flow.length) {
          net.addArc(node[arcs[k][0]], node[arcs[k][1]], weight, 0, 1 + rnd.nextInt(2));
        } else {
          net.addArc(node[arcs[k][0]], node[arcs[k][1]], weight, flow[k]);
        }
      }
      net.setCostVariable(intVar("nf", 0, 4 + rnd.nextInt(10)));
      return new NetworkFlow(net);
    }

    // three objects in the plane, each a unit square or an L of three cells, the first at x
    private Geost geost() {
      List<Shape> shapes =
          List.of(
              new Shape(0, new int[] {0, 0}, new int[] {1, 1}),
              new Shape(
                  1,
                  List.of(
                      new Dbox(new int[] {0, 0}, new int[] {2, 1}),
                      new Dbox(new int[] {0, 1}, new int[] {1, 1}))));
      IntVar[] gx = chain("gx", 3, 0, 2);
      gx[0] = x[rnd.nextInt(x.length)];
      IntVar[] gy = chain("gy", 3, 0, 1 + rnd.nextInt(2));
      IntVar[] kind = chain("gk", 3, 0, 1);
      List<GeostObject> objects = new ArrayList<>();
      for (int i = 0; i < 3; i++) {
        objects.add(
            new GeostObject(
                i,
                new IntVar[] {gx[i], gy[i]},
                kind[i],
                new IntVar(store, 0, 0),
                new IntVar(store, 1, 1),
                new IntVar(store, 1, 1)));
      }
      return new Geost(objects, List.of(new NonOverlapping(objects, new int[] {0, 1, 2})), shapes);
    }

    private int[][] costs(int n) {
      int[][] c = new int[n][n];
      for (int[] row : c) {
        for (int j = 0; j < n; j++) {
          row[j] = rnd.nextInt(6);
        }
      }
      return c;
    }

    private IntVar[] chain(String name, int k, int min, int max) {
      IntVar[] y = new IntVar[k];
      for (int i = 0; i < k; i++) {
        y[i] = intVar(name + i, min, max);
      }
      return y;
    }

    PrimitiveConstraint primitive(int depth) {
      IntVar[] p = pick(x, 3);
      int c = value();
      return switch (rnd.nextInt(depth > 0 ? 18 : 14)) {
        case 0 -> new XeqY(p[0], p[1]);
        case 1 -> new XneqY(p[0], p[1]);
        case 2 -> new XltY(p[0], p[1]);
        case 3 -> new XlteqY(p[0], p[1]);
        case 4 -> new XeqC(p[0], c);
        case 5 -> new XneqC(p[0], c);
        case 6 -> new XlteqC(p[0], c);
        case 7 -> new XgtC(p[0], c);
        case 8 -> new XplusCeqZ(p[0], c, p[1]);
        case 9 -> new XplusYlteqZ(p[0], p[1], p[2]);
        case 10 ->
            new LinearInt(
                p, new int[] {1 + rnd.nextInt(2), -1, 2}, rnd.nextBoolean() ? "<=" : "!=", c + 2);
        case 11 -> new XplusYeqC(p[0], p[1], c + 2);
        case 12 -> new Member(pick(x, 3), p[0]);
        case 13 ->
            switch (rnd.nextInt(5)) {
              case 0 -> new XeqC(bool(), rnd.nextInt(2));
              case 1 -> new CountVar(pick(x, 3), p[0], p[1]);
              case 2 -> new AndBoolSimple(bool(), bool(), bool());
              // Count under Not and Reified, whose negation prunes the list
              case 3 -> new Count(pick(x, 3), p[0], c);
              default -> new OrBoolSimple(bool(), bool(), bool());
            };
        case 14 -> new Not(primitive(depth - 1));
        case 15 -> new Or(primitive(depth - 1), primitive(depth - 1));
        case 16 -> new And(primitive(depth - 1), primitive(depth - 1));
        default -> new IfThen(primitive(depth - 1), primitive(depth - 1));
      };
    }

    Object randomConstraint() {
      if (RECENT != null && rnd.nextBoolean()) {
        return recentGlobal();
      }
      IntVar[] p = pick(x, 3);
      IntVar[] q = pick(x, 2 + rnd.nextInt(3));
      int kind =
          FOCUS != null && rnd.nextInt(4) > 0 ? FOCUS[rnd.nextInt(FOCUS.length)] : rnd.nextInt(86);
      return switch (kind) {
        case 0 -> primitive(1);
        case 1 ->
            new LinearInt(p, new int[] {2, -1, 3}, rnd.nextBoolean() ? "<=" : ">=", value() + 2);
        case 2 -> new LinearInt(p, new int[] {1, 1, -1}, "==", value());
        case 3 -> new XplusYeqZ(p[0], p[1], p[2]);
        case 4 ->
            rnd.nextBoolean()
                ? new XmulYeqZ(p[0], p[1], p[2])
                // a square, or the product equal to a factor
                : new XmulYeqZ(p[0], rnd.nextBoolean() ? p[0] : p[1], p[rnd.nextInt(2) * 2]);
        case 5 -> new XmulCeqZ(p[0], 2 - rnd.nextInt(4), p[1]);
        case 6 -> {
          // bounds or domain consistency, sometimes reified, rarely over one variable
          AbsXeqY abs = new AbsXeqY(p[0], rnd.nextInt(8) == 0 ? p[0] : p[1], rnd.nextBoolean());
          yield rnd.nextInt(3) == 0 ? new Reified(abs, bool()) : abs;
        }
        case 7 -> new Distance(p[0], p[1], p[2]);
        case 8 ->
            switch (rnd.nextInt(4)) {
              case 0 -> new XexpYeqZ(p[0], intVar("e", 0, 2), p[1]);
              // a variable exponent, negative ones included
              case 1 -> new XexpYeqZ(p[0], intVar("e", -2, 3), p[1]);
              case 2 -> new XdivYeqZ(p[0], p[1], p[2]);
              default -> new XmodYeqZ(p[0], p[1], p[2]);
            };
        case 9 -> new Alldistinct(q);
        case 10 -> new Alldifferent(q);
        case 11 -> new Alldiff(q);
        case 12 ->
            rnd.nextBoolean()
                ? new AlldifferentExcept(q, new IntervalDomain(0, 0))
                : new AlldifferentExceptZero(q);
        case 13 -> new Max(q, one());
        case 14 -> new Min(q, one());
        case 15 ->
            rnd.nextBoolean()
                ? new ArgMin(q, intVar("i", 1, q.length))
                // indexes from 0, index domain wider than the indexes
                : new ArgMin(q, intVar("i", -1, q.length), -1);
        case 16 ->
            switch (rnd.nextInt(3)) {
              case 0 -> new ArgMax(q, intVar("i", 1, q.length));
              case 1 -> new ArgMax(q, intVar("i", -1, q.length), -1);
              default -> argMaxMonotone(q);
            };
        case 17 ->
            new ElementInteger(one(), new int[] {value(), value(), value(), value()}, one(), 0);
        case 18 -> new ElementVariable(one(), q, one(), 0);
        case 19 -> {
          int lb = rnd.nextInt(2);
          yield rnd.nextBoolean()
              ? new Count(q, one(), value())
              : new CountBounds(q, value(), lb, lb + rnd.nextInt(2));
        }
        case 20 -> {
          if (rnd.nextBoolean()) {
            yield new CountValues(q, pick(x, 2), new int[] {0, 1});
          }
          int[] lb = {rnd.nextInt(2), rnd.nextInt(2)};
          int[] ub = {lb[0] + rnd.nextInt(3), lb[1] + rnd.nextInt(2)};
          yield new CountValuesBounds(
              q, lb, ub, rnd.nextBoolean() ? new int[] {0, 1} : new int[] {2, value()});
        }
        case 21 ->
            rnd.nextBoolean()
                ? new GCC(chain("g", 3, 0, 2), chain("c", 3, 0, 3))
                // the model's variables, counted over -1..3
                : new GCC(q, chain("gn", 5, 0, 3), -1);
        case 22 -> new Among(q, new IntervalDomain(0, 1), one());
        case 23 -> new AmongVar(q, pick(x, 2), one());
        case 24 -> new AtMost(q, 1 + rnd.nextInt(2), value());
        case 25 -> new AtLeast(q, rnd.nextInt(2), value());
        case 26 -> new Values(q, one());
        case 27 -> new Increasing(q, rnd.nextBoolean());
        case 28 -> new AllEqual(pick(x, 2));
        case 29 ->
            switch (rnd.nextInt(3)) {
              case 0 -> new ValuePrecede(0, 1, q);
              case 1 -> new SeqPrecedeChain(q);
              default -> {
                int a = value();
                yield new SeqPrecedeChain(q, new int[] {a, a + 1 + rnd.nextInt(2), a - 1});
              }
            };
        case 30 -> new Member(q, one());
        case 31 -> new In(one(), new IntervalDomain(-1, 1));
        case 32 -> new SumWeight(q, new int[] {1, 2, -1, 1}, one());
        case 33 -> new SumBool(b, rnd.nextBoolean() ? "<=" : "==", intVar("s", 0, 2));
        case 34 -> new AndBool(pick(b, 2), bool());
        case 35 -> new OrBool(pick(b, 3), bool());
        case 36 -> new XorBool(pick(b, 2), bool());
        case 37 -> new Reified(primitive(1), bool());
        case 38 -> new Implies(bool(), primitive(1));
        case 39 -> new Xor(primitive(1), bool());
        case 40 -> new Eq(primitive(0), primitive(0));
        case 41 -> new IfThenElse(primitive(0), primitive(0), primitive(0));
        case 42 ->
            new Conditional(pick(b, 2), new PrimitiveConstraint[] {primitive(0), primitive(0)});
        case 43 -> new NoGood(q, new int[] {0, 1, 2, 0});
        case 44 -> new Lex(new IntVar[][] {pick(x, 2), pick(x, 2)}, rnd.nextBoolean());
        case 45 -> new Sequence(q, new IntervalDomain(0, 1), 2, 0, 1);
        case 46 -> new Sort(pick(x, 2), pick(x, 2));
        case 47 -> new SimpleTable(pick(x, 2), new int[][] {{0, 1}, {1, 2}, {2, 0}, {-1, 3}});
        case 48 -> new Table(pick(x, 2), new int[][] {{0, 0}, {1, 3}, {3, 1}, {2, 2}});
        case 49 -> {
          IntVar[] next = chain("n", 3 + rnd.nextInt(2), 1, 4);
          for (IntVar v : next) {
            v.domain.in(store.level, v, 1, next.length);
          }
          posted.add("link " + next[0].id() + " <= " + p[0].id());
          store.impose(new XlteqY(next[0], p[0]));
          yield rnd.nextBoolean() ? new Circuit(next) : new Subcircuit(next);
        }
        case 50 -> {
          // indexes from 0 or 1, domains a little wider than the indexes, possibly one list twice
          int shift = rnd.nextInt(2);
          IntVar[] xs = chain("a", 3, shift - 1, shift + 2);
          IntVar[] ds = rnd.nextInt(4) == 0 ? xs : chain("d", 3, shift, shift + 3);
          posted.add("link " + xs[0].id() + " = " + p[0].id());
          store.impose(new XeqY(xs[0], p[0]));
          if (ds == xs && rnd.nextBoolean()) {
            // the same relation, inverse(x, x), on more variables, domain consistent or light
            IntVar[] ys = chain("y", 3 + rnd.nextInt(3), shift - 1, shift + 4);
            ys[0] = xs[0];
            yield new SymmetricAlldifferent(ys, shift, rnd.nextInt(3) > 0);
          }
          yield new Assignment(xs, ds, shift, shift);
        }
        case 51 -> rnd.nextBoolean() ? new SumInt(q, relation(), one()) : new Sum(q, one());
        case 52 ->
            rnd.nextBoolean()
                ? new SumInt(new IntVar[] {q[0], q[0], q[1]}, relation(), one())
                : new Sum(new IntVar[] {q[0], q[0], q[1]}, one());
        case 53 -> {
          String rel = new String[] {"==", "<=", ">="}[rnd.nextInt(3)];
          int[] w = {2, -1, 1};
          yield rnd.nextBoolean()
              ? new LinearBool(pick(b, 3), w, rel, one())
              : new LinearBool(pick(b, 3), w, rel, rnd.nextInt(3) - 1);
        }
        case 54 ->
            new ElementIntegerFast(
                one(), new int[] {value(), value(), value(), value()}, one(), -rnd.nextInt(2));
        case 55 -> rnd.nextBoolean() ? new XgteqY(p[0], p[1]) : new XgtY(p[0], p[1]);
        case 56 -> new XplusClteqZ(p[0], value(), p[1]);
        case 57 -> primitive(0);
        case 58 -> new ElementVariableFast(one(), q, one(), -rnd.nextInt(2));
        case 59 ->
            rnd.nextBoolean() ? new MaxSimple(p[0], p[1], one()) : new MinSimple(p[0], p[1], one());
        case 60 -> {
          int v = value();
          IntVar[] bs = pick(b, 3);
          int[] values = {v, v + 1, v + 3};
          yield rnd.nextBoolean()
              ? new ChannelReif(one(), bs, values)
              : new ChannelImply(one(), bs, values);
        }
        case 61 -> new XplusClteqZImplied(bool(), p[0], value(), p[1]);
        case 62 -> rnd.nextBoolean() ? new Not(primitive(0)) : new Reified(primitive(0), bool());
        case 64 -> rnd.nextInt(3) == 0 ? binaryBitTable() : hybridTable();
        case 65 -> regular();
        case 66 -> mdd();
        case 67 -> unaryTransition();
        case 68 -> costMdd();
        case 69 -> {
          // order literals, which may share a 0/1 variable
          int n = 2 + rnd.nextInt(3);
          IntVar[] bs = new IntVar[n];
          int[] t = new int[n];
          boolean[] atMost = new boolean[n];
          boolean[] implied = new boolean[n];
          for (int i = 0; i < n; i++) {
            bs[i] = bool();
            t[i] = value();
            atMost[i] = rnd.nextBoolean();
            implied[i] = rnd.nextInt(3) == 0;
          }
          yield new ChannelOrder(one(), bs, t, atMost, implied);
        }
        case 70 ->
            // counters of their own, or variables of the model that may also be counted
            new GlobalCardinality(
                q, new int[] {0, 1, 2}, rnd.nextBoolean() ? chain("gc", 3, 0, 3) : pick(x, 3));
        case 71 ->
            new GlobalCardinality(
                q, new int[] {-1, 1, 2}, new int[] {0, 1, 0}, new int[] {2, 2, 1});
        case 72 ->
            new CountValues(
                q, rnd.nextBoolean() ? chain("cv", 2, 0, 3) : pick(x, 2), new int[] {2, 0});
        case 73 ->
            // 0/1 items shared with the model, or quantities up to 2
            new Knapsack(
                new int[] {3, 2, 4},
                new int[] {2, 2, 3},
                rnd.nextBoolean() ? pick(b, 3) : chain("kq", 3, 0, 2),
                intVar("kc", 0, 2 + rnd.nextInt(5)),
                intVar("kp", rnd.nextInt(5), 12));
        case 74 ->
            new AlldiffSum(
                q,
                new String[] {"==", "<=", ">="}[rnd.nextInt(3)],
                rnd.nextBoolean() ? one() : intVar("as", value() + 2, 9),
                rnd.nextBoolean());
        case 75 -> costRegular(1);
        case 76 -> costRegular(2);
        case 77 -> {
          // three tasks before a point, which may be a variable of the model
          IntVar[] s = pick(x, 3);
          IntVar end = rnd.nextBoolean() ? one() : intVar("mk", 0, 6);
          // durations or heights vary, not both: the reference search enumerates them
          boolean variableDurations = rnd.nextBoolean();
          IntVar[] ed = variableDurations ? chain("ed", 3, 0, 2) : constants(3, 1, 2);
          IntVar[] eh =
              !variableDurations && rnd.nextBoolean() ? chain("eh", 3, 0, 2) : constants(3, 1, 2);
          IntVar limit = constant(1 + rnd.nextInt(2));
          // the rule only adds to the cumulative of a model (it checks the capacity once fixed):
          // alone, the reference search enumerates every point before it finds an overload
          Cumulative cumulative = new Cumulative(s, ed, eh, limit);
          posted.add(cumulative.toString());
          store.impose(cumulative);
          yield new EnergyPrecedence(
              s, ed, eh, limit, s, new IntVar[] {end, end, end}, new int[] {2, 2, 2});
        }
        case 78, 79 -> recentGlobal();
        case 84 -> negatedImplication();
        case 85 -> booleanVector();
        case 63 -> {
          if (rnd.nextInt(3) == 0) {
            // a longer equality, propagated by sumsets
            IntVar[] qs = pick(x, 5);
            int[] w = new int[qs.length];
            for (int i = 0; i < w.length; i++) {
              w[i] = (1 + rnd.nextInt(3)) * (i % 2 == 0 ? 1 : -1);
            }
            LinearIntDom c = new LinearIntDom(qs, w, "==", value());
            c.setSumsets("always");
            yield c;
          }
          yield new LinearIntDom(
              p,
              new int[] {1 + rnd.nextInt(2), -1, 2},
              new String[] {"==", "!=", "<="}[rnd.nextInt(3)],
              value() + 2);
        }
        case 81 -> differenceCycles();
        case 82 -> {
          // the basic time-table cumulative, durations possibly zero
          IntVar[] s = pick(x, 3);
          yield new CumulativeBasic(
              s,
              rnd.nextBoolean() ? constants(3, 1, 3) : chain("bd", 3, 0, 3),
              chain("br", 3, 1, 2),
              rnd.nextBoolean() ? constant(2 + rnd.nextInt(2)) : chain("bc", 1, 1, 4)[0]);
        }
        case 83 ->
            switch (rnd.nextInt(4)) {
              case 0 -> new XplusCneqZ(p[0], rnd.nextInt(3) - 1, p[1]);
              case 1 -> new XplusYgtC(p[0], p[1], value());
              case 2 -> new XgteqC(p[0], value());
              default -> new XltC(p[0], value());
            };
        default ->
            switch (rnd.nextInt(3)) {
              case 0 -> {
                IntVar[] s = pick(x, 3);
                yield rnd.nextBoolean()
                    ? new Cumulative(
                        s, constants(3, 1, 3), constants(3, 1, 2), constant(2 + rnd.nextInt(2)))
                    // durations, uses and limit as variables, durations possibly zero
                    : new Cumulative(
                        s, chain("d", 3, 0, 3), chain("r", 3, 1, 2), chain("c", 1, 1, 4)[0]);
              }
              case 1 ->
                  rnd.nextBoolean()
                      ? new Binpacking(
                          pick(x, 3), chain("l", 3, 0, 4), new int[] {1 + rnd.nextInt(3), 2, 1}, -1)
                      // the number of items of each bin as variables
                      : new Binpacking(
                          pick(x, 3),
                          chain("l", 3, 0, 4),
                          new int[] {rnd.nextInt(3), 2, 1},
                          -1,
                          chain("k", 3, 0, 2));
              default -> {
                IntVar[] o = pick(x, 3);
                IntVar[] o2 = pick(x, 3);
                yield rnd.nextBoolean()
                    ? new Diffn(o, o2, constants(3, 1, 2), constants(3, 1, 2))
                    // sizes as variables, possibly zero
                    : new Diffn(o, o2, chain("w", 3, 0, 2), chain("h", 3, 0, 2), rnd.nextBoolean());
              }
            };
      };
    }

    // conditional difference constraints x - y <= c - s * o (each always, or when b == v, with an
    // optional offset variable o), posted as primitives, and DifferenceCycles over them, as the
    // FlatZinc detector posts it; a literal may be a variable wider than 0/1, as an element index
    private DifferenceCycles differenceCycles() {
      int m = 3 + rnd.nextInt(3);
      // arcs among three variables, so that they close cycles
      IntVar[] nodes = pick(x, 3);
      IntVar[] xs = new IntVar[m];
      IntVar[] ys = new IntVar[m];
      IntVar[] bs = new IntVar[m];
      IntVar[] os = new IntVar[m];
      int[] c = new int[m];
      int[] v = new int[m];
      int[] s = new int[m];
      for (int i = 0; i < m; i++) {
        IntVar[] e = pick(nodes, 2);
        xs[i] = e[0];
        ys[i] = e[1];
        c[i] = rnd.nextInt(4) - 2;
        PrimitiveConstraint d;
        if (rnd.nextInt(3) == 0) {
          os[i] = one();
          s[i] = rnd.nextBoolean() ? 1 : -1;
          d =
              new LinearInt(
                  new IntVar[] {xs[i], ys[i], os[i]}, new int[] {1, -1, s[i]}, "<=", c[i]);
        } else {
          d = new XplusClteqZ(xs[i], -c[i], ys[i]);
        }
        int kind = rnd.nextInt(3);
        if (kind == 0) {
          bs[i] = b[rnd.nextInt(b.length)];
          v[i] = rnd.nextInt(2);
        } else if (kind == 1) {
          bs[i] = one();
          v[i] = bs[i].min() + rnd.nextInt(bs[i].max() - bs[i].min() + 1);
        }
        if (bs[i] != null) {
          post(new IfThen(new XeqC(bs[i], v[i]), d));
        } else {
          post(d);
        }
      }
      return new DifferenceCycles(xs, ys, c, bs, v, os, s);
    }

    private String relation() {
      return new String[] {"==", "<=", "<", ">", ">=", "!="}[rnd.nextInt(6)];
    }

    private IntVar constant(int c) {
      return new IntVar(store, c, c);
    }

    private IntVar[] constants(int k, int min, int max) {
      IntVar[] c = new IntVar[k];
      for (int i = 0; i < k; i++) {
        c[i] = constant(min + rnd.nextInt(max - min + 1));
      }
      return c;
    }

    IntVar[] decisionVars() {
      return vars.toArray(IntVar[]::new);
    }

    String describe() {
      StringBuilder s = new StringBuilder();
      for (IntVar v : vars) {
        s.append(v).append('\n');
      }
      for (String c : posted) {
        s.append(c).append('\n');
      }
      s.append("minimize ").append(objective == null ? "-" : objective.id());
      return s.toString();
    }
  }

  /** The reference answer: null when unsatisfiable, else the optimum (0 for satisfaction). */
  private static Integer reference(Model model) {
    if (!model.store.consistency()) {
      return null;
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    search.setTimeOut(REFERENCE_SECONDS);
    SimpleSelect<IntVar> select =
        new SimpleSelect<>(model.decisionVars(), null, new IndomainMin<>());
    boolean found =
        model.objective == null
            ? search.labeling(model.store, select)
            : search.labeling(model.store, select, model.objective);
    if (search.timeOutOccured) {
      // a constraint that propagates little, such as Knapsack before its dynamic program has
      // earned its first run, can leave depth-first search an exhaustive tree
      throw new ReferenceTimeout();
    }
    if (!found) {
      return null;
    }
    return model.objective == null ? 0 : search.getCostValue();
  }

  /** Whether the given values of the model's variables extend to a solution of a fresh copy. */
  private static boolean extendsToSolution(long seed, int[] values) {
    Model model = new Model(seed);
    IntVar[] vars = model.decisionVars();
    for (int i = 0; i < vars.length; i++) {
      if (!vars[i].domain.contains(values[i])) {
        return false;
      }
      model.store.impose(new XeqC(vars[i], values[i]));
    }
    if (!model.store.consistency()) {
      return false;
    }
    DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
    search.setPrintInfo(false);
    return search.labeling(model.store, new SimpleSelect<>(vars, null, new IndomainMin<>()));
  }

  /**
   * Under LCG a reified In counts as entailed only once the bounds of its variable lie in the set,
   * not as soon as the values left all do. On random models of reified membership tests over
   * domains with holes, counted by sums of the indicators, LCG with checked explanations must agree
   * with depth-first search, where the entailment check stays complete, and give a solution.
   */
  @Test
  void reifiedInAgreesWithSearch() {
    int runs = Math.max(200, RUNS / 4);
    int sat = 0;
    for (int run = 0; run < runs; run++) {
      long seed = SEED + (long) run;
      boolean expected = memberships(seed, false);
      boolean lcg = memberships(seed, true);
      assertThat(lcg).as("seed " + seed).isEqualTo(expected);
      sat += expected ? 1 : 0;
    }
    assertThat(sat).isPositive().isLessThan(runs);
  }

  // random reified membership tests: true when a solution exists (LCG solutions are checked)
  private static boolean memberships(long seed, boolean lcg) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int n = 3 + rnd.nextInt(3);
    IntVar[] x = new IntVar[n];
    for (int i = 0; i < n; i++) {
      IntervalDomain d = new IntervalDomain();
      for (int v = 0; v < 12; v++) {
        if (rnd.nextInt(3) > 0) {
          d.unionAdapt(v, v);
        }
      }
      if (d.isEmpty()) {
        d.unionAdapt(0, 0);
      }
      x[i] = new IntVar(store, "x" + i, d);
    }
    int m = 4 + rnd.nextInt(5);
    IntVar[] b = new IntVar[m];
    IntVar[] at = new IntVar[m];
    IntervalDomain[] sets = new IntervalDomain[m];
    for (int j = 0; j < m; j++) {
      sets[j] = new IntervalDomain();
      for (int v = 0; v < 12; v++) {
        if (rnd.nextInt(5) < 2) {
          sets[j].unionAdapt(v, v);
        }
      }
      at[j] = x[rnd.nextInt(n)];
      b[j] = new BooleanVar(store, "b" + j);
      store.impose(new Reified(new In(at[j], sets[j]), b[j]));
    }
    int need = rnd.nextInt(m + 1);
    store.impose(new SumBool(b, rnd.nextBoolean() ? "==" : ">=", new IntVar(store, need, need)));
    for (int k = 0; k + 1 < n; k++) {
      if (rnd.nextBoolean()) {
        store.impose(new XneqY(x[k], x[k + 1]));
      }
    }
    if (!lcg) {
      if (!store.consistency()) {
        return false;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      return search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()));
    }
    LcgSolver solver = new LcgSolver(store);
    solver.setChecking(true);
    solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
    if (solver.solve() != CdclSolver.SAT) {
      return false;
    }
    int count = 0;
    for (int j = 0; j < m; j++) {
      boolean in = sets[j].contains(solver.value(at[j]));
      assertThat(solver.value(b[j])).as("seed %d: b%d", seed, j).isEqualTo(in ? 1 : 0);
      count += in ? 1 : 0;
    }
    assertThat(count).as("seed %d: sum", seed).isGreaterThanOrEqualTo(need);
    return true;
  }

  /**
   * Diffn's area check, with its dual feasible functions, explains a failure by the rectangles in a
   * window. On random tight packings LCG with checked explanations must agree with search over the
   * pairwise rule only, and give a packing.
   */
  @Test
  void diffnAreaReasonsAgreeWithPairwiseSearch() {
    int runs = Math.max(100, RUNS / 4);
    long diffnFailures = 0;
    for (int run = 0; run < runs; run++) {
      long seed = SEED + (long) run;
      boolean expected = packing(seed, false) != null;
      Object[] lcg = packing(seed, true);
      String where = "seed " + seed;
      assertThat(lcg[0]).as(where).isEqualTo(expected ? CdclSolver.SAT : CdclSolver.UNSAT);
      diffnFailures += (Long) lcg[1];
    }
    assertThat(diffnFailures).isPositive();
  }

  /**
   * Diffn's energetic check on strips explains a failure by the rectangles with a part in the
   * strip. On random strip packings (fixed sizes, a strip height set by a constraint, so that the
   * extent the check uses is an atom) LCG with checked explanations must agree with search over the
   * pairwise rule only.
   */
  @Test
  void diffnEnergeticReasonsAgreeWithPairwiseSearch() {
    int runs = Math.max(100, RUNS / 4);
    for (int run = 0; run < runs; run++) {
      long seed = SEED + (long) run;
      boolean expected = strips(seed, false) != CdclSolver.UNSAT;
      int lcg = strips(seed, true);
      assertThat(lcg).as("seed " + seed).isEqualTo(expected ? CdclSolver.SAT : CdclSolver.UNSAT);
    }
  }

  // a random strip packing: search over the pairwise rule (SAT or UNSAT), or LCG over Diffn with
  // the energetic check
  private static int strips(long seed, boolean lcg) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int n = 4 + rnd.nextInt(3);
    int width = 5 + rnd.nextInt(4);
    int height = 2 + rnd.nextInt(3);
    IntVar limit = new IntVar(store, "H", height, height + 2);
    IntVar[] x = new IntVar[n];
    IntVar[] y = new IntVar[n];
    IntVar[] w = new IntVar[n];
    IntVar[] h = new IntVar[n];
    List<IntVar> vars = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      int wi = 1 + rnd.nextInt(3);
      int hi = 1 + rnd.nextInt(height);
      int x0 = rnd.nextInt(width - wi + 1);
      w[i] = new IntVar(store, "w" + i, wi, wi);
      h[i] = new IntVar(store, "h" + i, hi, hi);
      x[i] = new IntVar(store, "x" + i, x0, Math.min(width - wi, x0 + rnd.nextInt(4)));
      y[i] = new IntVar(store, "y" + i, 0, height + 2);
      store.impose(new XplusYlteqZ(y[i], h[i], limit));
      vars.add(x[i]);
      vars.add(y[i]);
    }
    vars.add(0, limit);
    IntVar[] all = vars.toArray(new IntVar[0]);
    if (!lcg) {
      store.impose(new Nooverlap(x, y, w, h).pairwiseOnly());
      if (!store.consistency()) {
        return CdclSolver.UNSAT;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      return search.labeling(store, new SimpleSelect<>(all, null, new IndomainMin<>()))
          ? CdclSolver.SAT
          : CdclSolver.UNSAT;
    }
    Diffn diffn = new Diffn(x, y, w, h);
    diffn.setEnergetic(1 + (int) (seed % 2));
    store.impose(diffn);
    LcgSolver solver = new LcgSolver(store);
    solver.setChecking(true);
    solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
    return solver.solve();
  }

  /**
   * DiffnK explains its pruning and failures by the boxes of the pairwise, volume or exclusion
   * rule. On random small packings of boxes in two or three dimensions, strict or not, LCG with
   * checked explanations must agree with depth-first search over the same constraint, and give a
   * packing.
   */
  @Test
  void diffnKReasonsAgreeWithSearch() {
    int runs = Math.max(200, RUNS / 2);
    long own = 0;
    for (int run = 0; run < runs; run++) {
      long seed = SEED + (long) run;
      boolean expected = boxes(seed, false) != null;
      Object[] lcg = boxes(seed, true);
      String where = "seed " + seed;
      assertThat(lcg[0]).as(where).isEqualTo(expected ? CdclSolver.SAT : CdclSolver.UNSAT);
      own += (Long) lcg[1];
    }
    assertThat(own).isPositive();
  }

  // random boxes in a small space: search over DiffnK (null if none), or LCG over DiffnK ({status,
  // own reasons and failures of DiffnK})
  private static Object[] boxes(long seed, boolean lcg) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int k = 2 + rnd.nextInt(2);
    boolean strict = rnd.nextBoolean();
    int side = k == 2 ? 4 + rnd.nextInt(3) : 3 + rnd.nextInt(2);
    int n = 3 + rnd.nextInt(k == 2 ? 4 : 3);
    IntVar[][] origin = new IntVar[n][k];
    IntVar[][] length = new IntVar[n][k];
    List<IntVar> vars = new ArrayList<>();
    IntVar limit = new IntVar(store, side, side);
    for (int i = 0; i < n; i++) {
      boolean optional = !strict && rnd.nextInt(3) == 0;
      for (int d = 0; d < k; d++) {
        int lo = 1 + rnd.nextInt(2);
        int hi = lo + (rnd.nextInt(3) == 0 ? 1 : 0);
        length[i][d] = new IntVar(store, "l" + i + "_" + d, lo, hi);
        if (optional && d == 0) {
          length[i][d].domain.unionAdapt(0, 0);
        } else if (rnd.nextInt(6) == 0) {
          // a hole in a length
          length[i][d].domain.unionAdapt(hi + 2, hi + 2);
        }
        length[i][d].refreshBounds();
        origin[i][d] = new IntVar(store, "o" + i + "_" + d, 0, side - 1);
        if (rnd.nextInt(5) == 0) {
          origin[i][d].domain.subtractAdapt(rnd.nextInt(side));
          if (origin[i][d].domain.isEmpty()) {
            origin[i][d].domain.unionAdapt(0, 0);
          }
          origin[i][d].refreshBounds();
        }
        store.impose(new XplusYlteqZ(origin[i][d], length[i][d], limit));
        vars.add(origin[i][d]);
        vars.add(length[i][d]);
      }
    }
    IntVar[] all = vars.toArray(new IntVar[0]);
    store.impose(new DiffnK(origin, length, strict));
    if (!lcg) {
      if (!store.consistency()) {
        return null;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      return search.labeling(store, new SimpleSelect<>(all, null, new IndomainMin<>()))
          ? new Object[0]
          : null;
    }
    LcgSolver solver = new LcgSolver(store);
    solver.setChecking(true);
    solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
    int status = solver.solve();
    if (status == CdclSolver.SAT) {
      for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
          boolean apart = false;
          boolean empty = false;
          for (int d = 0; d < k; d++) {
            int oi = solver.value(origin[i][d]);
            int li = solver.value(length[i][d]);
            int oj = solver.value(origin[j][d]);
            int lj = solver.value(length[j][d]);
            apart |= oi + li <= oj || oj + lj <= oi;
            empty |= li == 0 || lj == 0;
          }
          assertThat(apart || !strict && empty)
              .as("seed %d: boxes %d and %d overlap", seed, i, j)
              .isTrue();
        }
      }
    }
    long[] counts = solver.explanationStatistics().get("DiffnK");
    return new Object[] {
      status, counts == null ? 0L : counts[0] - counts[1] + counts[3] - counts[4]
    };
  }

  /**
   * Geost explains its pruning and failures by forbidden boxes (obstacles' compulsory parts, the
   * outside of an allowed area and its holes) covering the swept region. On random small placements
   * of polymorphic objects in two or three dimensions, with times that may separate objects and an
   * optional area, LCG with checked explanations must agree with depth-first search over the same
   * constraint, give a placement, and explain most atoms by its own reasons rather than by replay.
   */
  @Test
  void geostReasonsAgreeWithSearch() {
    int runs = Math.max(200, RUNS / 2);
    long own = 0;
    long all = 0;
    for (int run = 0; run < runs; run++) {
      long seed = SEED + (long) run;
      boolean expected = placement(seed, false) != null;
      Object[] lcg = placement(seed, true);
      String where = "seed " + seed;
      assertThat(lcg[0]).as(where).isEqualTo(expected ? CdclSolver.SAT : CdclSolver.UNSAT);
      own += (Long) lcg[1];
      all += (Long) lcg[2];
    }
    assertThat(own).isPositive();
    assertThat(2 * own).as("own %d of %d", own, all).isGreaterThan(all);
  }

  // random objects in a small space: search over Geost (null if none), or LCG over Geost ({status,
  // own reasons and failures of Geost, all of them})
  private static Object[] placement(long seed, boolean lcg) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int k = rnd.nextInt(4) == 0 ? 3 : 2;
    int side = k == 2 ? 4 + rnd.nextInt(3) : 3 + rnd.nextInt(2);
    List<Shape> shapes = new ArrayList<>();
    int numShapes = 2 + rnd.nextInt(4);
    for (int s = 0; s < numShapes; s++) {
      List<Dbox> boxes = new ArrayList<>();
      int[] length = new int[k];
      for (int d = 0; d < k; d++) {
        length[d] = 1 + rnd.nextInt(2);
      }
      boxes.add(new Dbox(new int[k], length));
      if (rnd.nextInt(3) == 0) {
        // a second box beside the first: an L, or two pieces apart
        int[] origin = new int[k];
        origin[0] = length[0] + rnd.nextInt(2);
        int[] second = new int[k];
        Arrays.fill(second, 1);
        boxes.add(new Dbox(origin, second));
      }
      shapes.add(new Shape(s, boxes));
    }
    int n = 3 + rnd.nextInt(k == 2 ? 4 : 2);
    boolean timed = rnd.nextInt(3) == 0;
    List<GeostObject> objects = new ArrayList<>();
    List<IntVar> vars = new ArrayList<>();
    for (int i = 0; i < n; i++) {
      IntVar[] coords = new IntVar[k];
      for (int d = 0; d < k; d++) {
        coords[d] = new IntVar(store, "o" + i + "_" + d, 0, side - 1);
        if (rnd.nextInt(6) == 0) {
          coords[d].domain.subtractAdapt(rnd.nextInt(side));
          if (coords[d].domain.isEmpty()) {
            coords[d].domain.unionAdapt(0, 0);
          }
          coords[d].refreshBounds();
        }
        vars.add(coords[d]);
      }
      int s0 = rnd.nextInt(numShapes);
      IntVar shape = new IntVar(store, "s" + i, s0, s0);
      // a few more shapes, often with gaps between them (shapes removed before a bound moves)
      for (int s1 = 0; s1 < numShapes; s1++) {
        if (rnd.nextInt(3) == 0) {
          shape.domain.unionAdapt(s1, s1);
        }
      }
      shape.refreshBounds();
      vars.add(shape);
      int start = timed ? rnd.nextInt(2) : 0;
      objects.add(
          new GeostObject(
              i,
              coords,
              shape,
              new IntVar(store, start, start),
              new IntVar(store, 1, 1),
              new IntVar(store, start + 1, start + 1)));
    }
    int[] dims = new int[k + 1];
    for (int d = 0; d <= k; d++) {
      dims[d] = d;
    }
    if (rnd.nextInt(5) == 0) {
      // overlap allowed in the last spatial dimension
      dims = new int[k];
      for (int d = 0; d < k - 1; d++) {
        dims[d] = d;
      }
      dims[k - 1] = k;
    }
    List<ExternalConstraint> external = new ArrayList<>();
    external.add(new NonOverlapping(objects, dims));
    if (rnd.nextBoolean()) {
      int[] origin = new int[k];
      int[] length = new int[k];
      Arrays.fill(length, side + 1 - rnd.nextInt(2));
      List<Dbox> holes = new ArrayList<>();
      if (rnd.nextBoolean()) {
        int[] hole = new int[k];
        for (int d = 0; d < k; d++) {
          hole[d] = rnd.nextInt(side);
        }
        int[] one = new int[k];
        Arrays.fill(one, 1);
        holes.add(new Dbox(hole, one));
      }
      external.add(new InArea(new Dbox(origin, length), holes));
    }
    IntVar[] all = vars.toArray(new IntVar[0]);
    store.impose(new Geost(objects, external, shapes));
    if (!lcg) {
      if (!store.consistency()) {
        return null;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      return search.labeling(store, new SimpleSelect<>(all, null, new IndomainMin<>()))
          ? new Object[0]
          : null;
    }
    LcgSolver solver = new LcgSolver(store);
    solver.setChecking(true);
    solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
    int status = solver.solve();
    long[] c = solver.explanationStatistics().get("Geost");
    long own = c == null ? 0 : c[0] - c[1] - c[6] + c[3] - c[4] - c[7];
    long total = c == null ? 0 : c[0] + c[3];
    return new Object[] {status, own, total};
  }

  /**
   * LexChain explains a pruning that needs both sides of the chain (no tuple of a vector with the
   * value lies between the bounds of the vectors below and above it) by the vectors around it. On
   * random chains of three to five short vectors, with column sums and disequalities, LCG with
   * checked explanations must agree with search over the chain posted as pairwise LexOrder.
   */
  @Test
  void lexChainReasonsAgreeWithPairwiseSearch() {
    int runs = Math.max(200, RUNS / 2);
    long own = 0;
    for (int run = 0; run < runs; run++) {
      long seed = SEED + (long) run;
      boolean expected = lexChains(seed, false) != null;
      Object[] lcg = lexChains(seed, true);
      String where = "seed " + seed;
      assertThat(lcg[0]).as(where).isEqualTo(expected ? CdclSolver.SAT : CdclSolver.UNSAT);
      own += (Long) lcg[1];
    }
    assertThat(own).isPositive();
  }

  /**
   * AllDifferentLists explains a removed value by the fixed row it would equal and a failure by two
   * equal rows. On random rows of one to three variables with column sums and disequalities, often
   * with fewer different tuples than rows and, one seed in two, excepted tuples, LCG with checked
   * explanations must agree with search over the pairwise decomposition (a disjunction of
   * disequalities, and of the excepted tuples, for each pair of rows).
   */
  @Test
  void allDifferentListsReasonsAgreeWithPairwiseSearch() {
    int runs = Math.max(200, RUNS / 2);
    long own = 0;
    for (int run = 0; run < runs; run++) {
      long seed = SEED + (long) run;
      boolean expected = differentLists(seed, false) != null;
      Object[] lcg = differentLists(seed, true);
      String where = "seed " + seed;
      assertThat(lcg[0]).as(where).isEqualTo(expected ? CdclSolver.SAT : CdclSolver.UNSAT);
      own += (Long) lcg[1];
    }
    assertThat(own).isPositive();
  }

  // random rows: search over the pairwise decomposition (null if no solution), or LCG over
  // AllDifferentLists ({status, own reasons and failures of AllDifferentLists})
  private static Object[] differentLists(long seed, boolean lcg) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int m = 3 + rnd.nextInt(5);
    int n = 1 + rnd.nextInt(3);
    int top = 1 + rnd.nextInt(3);
    IntVar[][] x = new IntVar[m][n];
    List<IntVar> all = new ArrayList<>();
    for (int i = 0; i < m; i++) {
      for (int j = 0; j < n; j++) {
        x[i][j] = new IntVar(store, "x" + i + "_" + j, 0, top);
        if (rnd.nextInt(4) == 0) {
          x[i][j].domain.subtractAdapt(rnd.nextInt(top + 1));
          x[i][j].refreshBounds();
        }
        all.add(x[i][j]);
      }
    }
    for (int j = 0; j < n; j++) {
      if (rnd.nextBoolean()) {
        IntVar[] column = new IntVar[m];
        for (int i = 0; i < m; i++) {
          column[i] = x[i][j];
        }
        int sum = rnd.nextInt(m * top + 1);
        store.impose(new SumInt(column, "<=", new IntVar(store, sum, sum)));
      }
    }
    for (int k = rnd.nextInt(4); k > 0; k--) {
      IntVar a = all.get(rnd.nextInt(all.size()));
      IntVar b = all.get(rnd.nextInt(all.size()));
      if (a != b) {
        store.impose(new XneqY(a, b));
      }
    }
    // one seed in two: excepted tuples, which two rows may share
    int[][] except = new int[rnd.nextBoolean() ? 0 : 1 + rnd.nextInt(2)][n];
    for (int[] t : except) {
      for (int j = 0; j < n; j++) {
        t[j] = rnd.nextInt(top + 1);
      }
    }
    if (lcg) {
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
      if (!store.consistency()) {
        return null;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      return search.labeling(
              store, new SimpleSelect<>(all.toArray(new IntVar[0]), null, new IndomainMin<>()))
          ? new Object[0]
          : null;
    }
    LcgSolver solver = new LcgSolver(store);
    solver.setChecking(true);
    solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
    int status = solver.solve();
    if (status == CdclSolver.SAT) {
      for (int i = 0; i < m; i++) {
        for (int r = i + 1; r < m; r++) {
          boolean differ = false;
          int[] row = new int[n];
          for (int j = 0; j < n; j++) {
            row[j] = solver.value(x[i][j]);
            differ |= row[j] != solver.value(x[r][j]);
          }
          differ |= Arrays.stream(except).anyMatch(t -> Arrays.equals(t, row));
          assertThat(differ).as("seed %d: rows %d and %d", seed, i, r).isTrue();
        }
      }
    }
    long[] counts = solver.explanationStatistics().get("AllDifferentLists");
    return new Object[] {
      status, counts == null ? 0L : counts[0] - counts[1] + counts[3] - counts[4]
    };
  }

  // a random chain of vectors: search over pairwise LexOrder (null if no solution), or LCG over
  // LexChain ({status, own reasons and failures of LexChain})
  private static Object[] lexChains(long seed, boolean lcg) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int m = 3 + rnd.nextInt(3);
    int n = 2 + rnd.nextInt(2);
    int top = 2 + rnd.nextInt(3);
    boolean strict = rnd.nextInt(3) == 0;
    IntVar[][] x = new IntVar[m][n];
    List<IntVar> all = new ArrayList<>();
    for (int i = 0; i < m; i++) {
      for (int j = 0; j < n; j++) {
        x[i][j] = new IntVar(store, "x" + i + "_" + j, 0, top);
        if (rnd.nextInt(4) == 0) {
          x[i][j].domain.subtractAdapt(rnd.nextInt(top + 1));
          x[i][j].refreshBounds();
        }
        all.add(x[i][j]);
      }
    }
    for (int j = 0; j < n; j++) {
      if (rnd.nextBoolean()) {
        IntVar[] column = new IntVar[m];
        for (int i = 0; i < m; i++) {
          column[i] = x[i][j];
        }
        int sum = rnd.nextInt(m * top + 1);
        store.impose(new SumInt(column, "=", new IntVar(store, sum, sum)));
      }
    }
    for (int k = rnd.nextInt(4); k > 0; k--) {
      IntVar a = all.get(rnd.nextInt(all.size()));
      IntVar b = all.get(rnd.nextInt(all.size()));
      if (a != b) {
        store.impose(new XneqY(a, b));
      }
    }
    if (lcg) {
      store.impose(new LexChain(x, strict));
    } else {
      for (int i = 0; i + 1 < m; i++) {
        store.impose(new LexOrder(x[i], x[i + 1], strict));
      }
      if (!store.consistency()) {
        return null;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      return search.labeling(
              store, new SimpleSelect<>(all.toArray(new IntVar[0]), null, new IndomainMin<>()))
          ? new Object[0]
          : null;
    }
    LcgSolver solver = new LcgSolver(store);
    solver.setChecking(true);
    solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
    int status = solver.solve();
    if (status == CdclSolver.SAT) {
      for (int i = 0; i + 1 < m; i++) {
        int c = 0;
        for (int j = 0; j < n && c == 0; j++) {
          c = Integer.compare(solver.value(x[i][j]), solver.value(x[i + 1][j]));
        }
        assertThat(strict ? c < 0 : c <= 0)
            .as("seed %d: vectors %d and %d", seed, i, i + 1)
            .isTrue();
      }
    }
    long[] counts = solver.explanationStatistics().get("LexChain");
    return new Object[] {
      status, counts == null ? 0L : counts[0] - counts[1] + counts[3] - counts[4]
    };
  }

  /**
   * AmongSeq explains its pruning and failures by paths and negative cycles of its network. On
   * random small car-sequencing models (sequences over class variables, with repeated variables and
   * exact class counts) LCG with checked explanations must agree with search over the windows
   * posted one by one as Among, and give a solution of the windows.
   */
  @Test
  void amongSeqReasonsAgreeWithWindowSearch() {
    int runs = Math.max(200, RUNS / 2);
    long own = 0;
    for (int run = 0; run < runs; run++) {
      long seed = SEED + (long) run;
      boolean expected = sequences(seed, false) != null;
      Object[] lcg = sequences(seed, true);
      String where = "seed " + seed;
      assertThat(lcg[0]).as(where).isEqualTo(expected ? CdclSolver.SAT : CdclSolver.UNSAT);
      own += (Long) lcg[1];
    }
    assertThat(own).isPositive();
  }

  // a random car sequencing model: search over windows posted as Among (null if no solution), or
  // LCG over AmongSeq ({status, own reasons and failures of AmongSeq})
  private static Object[] sequences(long seed, boolean lcg) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int n = 6 + rnd.nextInt(6);
    int classes = 2 + rnd.nextInt(3);
    IntVar[] x = new IntVar[n];
    for (int i = 0; i < n; i++) {
      x[i] = new IntVar(store, "x" + i, 1, classes);
      if (rnd.nextInt(4) == 0) {
        x[i].domain.subtractAdapt(1 + rnd.nextInt(classes));
        x[i].refreshBounds();
      }
    }
    int sequences = 1 + rnd.nextInt(3);
    List<Object[]> posted = new ArrayList<>();
    for (int k = 0; k < sequences; k++) {
      IntVar[] list = x.clone();
      if (rnd.nextInt(5) == 0) {
        // a repeated variable
        int to = rnd.nextInt(n);
        int from = rnd.nextInt(n);
        list[to] = list[from];
      }
      IntervalDomain set = new IntervalDomain();
      for (int v = 1; v <= classes; v++) {
        if (rnd.nextBoolean()) {
          set.unionAdapt(v, v);
        }
      }
      int q = 2 + rnd.nextInt(3);
      int min = rnd.nextInt(3) == 0 ? 1 : 0;
      int max = Math.max(min, 1 + rnd.nextInt(q - 1));
      posted.add(new Object[] {list, set, q, min, max});
    }
    if (rnd.nextBoolean()) {
      // the cars of each class
      int left = n;
      for (int v = 1; v < classes && left > 0; v++) {
        int c = rnd.nextInt(left + 1);
        store.impose(new Count(x, new IntVar(store, c, c), v));
        left -= c;
      }
    }
    for (Object[] p : posted) {
      IntVar[] list = (IntVar[]) p[0];
      IntervalDomain set = (IntervalDomain) p[1];
      int q = (Integer) p[2];
      int min = (Integer) p[3];
      int max = (Integer) p[4];
      if (lcg) {
        store.impose(new AmongSeq(list, set, q, min, max));
      } else {
        // membership of each position, then the count of each window
        IntVar[] in = new IntVar[list.length];
        for (int i = 0; i < list.length; i++) {
          in[i] = new BooleanVar(store);
          store.impose(new Reified(new In(list[i], set), in[i]));
        }
        for (int i = 0; i + q <= list.length; i++) {
          IntVar[] w = Arrays.copyOfRange(in, i, i + q);
          store.impose(new SumBool(w, "<=", new IntVar(store, max, max)));
          store.impose(new SumBool(w, ">=", new IntVar(store, min, min)));
        }
      }
    }
    if (!lcg) {
      if (!store.consistency()) {
        return null;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      return search.labeling(store, new SimpleSelect<>(x, null, new IndomainMin<>()))
          ? new Object[0]
          : null;
    }
    LcgSolver solver = new LcgSolver(store);
    solver.setChecking(true);
    solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
    int status = solver.solve();
    if (status == CdclSolver.SAT) {
      for (Object[] p : posted) {
        IntVar[] list = (IntVar[]) p[0];
        IntervalDomain set = (IntervalDomain) p[1];
        int q = (Integer) p[2];
        for (int i = 0; i + q <= list.length; i++) {
          int count = 0;
          for (int j = i; j < i + q; j++) {
            count += set.contains(solver.value(list[j])) ? 1 : 0;
          }
          assertThat(count)
              .as("seed %d: window %d", seed, i)
              .isBetween((Integer) p[3], (Integer) p[4]);
        }
      }
    }
    long[] counts = solver.explanationStatistics().get("AmongSeq");
    return new Object[] {
      status, counts == null ? 0L : counts[0] - counts[1] + counts[3] - counts[4]
    };
  }

  // a random packing of squares and rectangles in a small square: search over the pairwise rule
  // (null if none), or LCG over Diffn ({status, own failure reasons of Diffn})
  private static Object[] packing(long seed, boolean lcg) {
    Random rnd = new Random(seed);
    Store store = new Store();
    int side = 4 + rnd.nextInt(3);
    int n = 3 + rnd.nextInt(3);
    IntVar[] x = new IntVar[n];
    IntVar[] y = new IntVar[n];
    IntVar[] w = new IntVar[n];
    IntVar[] h = new IntVar[n];
    for (int i = 0; i < n; i++) {
      int wMin = 1 + rnd.nextInt(3);
      int hMin = rnd.nextBoolean() ? wMin : 1 + rnd.nextInt(3);
      w[i] = new IntVar(store, "w" + i, wMin, wMin + (rnd.nextInt(3) == 0 ? 1 : 0));
      h[i] = new IntVar(store, "h" + i, hMin, hMin + (rnd.nextInt(3) == 0 ? 1 : 0));
      // wide root domains on odd seeds, so the container is an atom of the trail
      int slack = seed % 2 == 1 ? 3 : 0;
      x[i] = new IntVar(store, "x" + i, 0, side - wMin + slack);
      y[i] = new IntVar(store, "y" + i, 0, side - hMin + slack);
      store.impose(new XplusYlteqZ(x[i], w[i], new IntVar(store, side, side)));
      store.impose(new XplusYlteqZ(y[i], h[i], new IntVar(store, side, side)));
    }
    IntVar[] vars = new IntVar[4 * n];
    for (int i = 0; i < n; i++) {
      vars[4 * i] = x[i];
      vars[4 * i + 1] = y[i];
      vars[4 * i + 2] = w[i];
      vars[4 * i + 3] = h[i];
    }
    if (!lcg) {
      store.impose(new Nooverlap(x, y, w, h).pairwiseOnly());
      if (!store.consistency()) {
        return null;
      }
      DepthFirstSearch<IntVar> search = new DepthFirstSearch<>();
      search.setPrintInfo(false);
      return search.labeling(store, new SimpleSelect<>(vars, null, new IndomainMin<>()))
          ? new Object[0]
          : null;
    }
    Diffn diffn = new Diffn(x, y, w, h);
    // the energetic check on strips on a third of the seeds, with or without the functions
    diffn.setEnergetic((int) (seed % 3));
    store.impose(diffn);
    LcgSolver solver = new LcgSolver(store);
    solver.setChecking(true);
    solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
    int status = solver.solve();
    if (status == CdclSolver.SAT) {
      for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
          boolean apart =
              solver.value(x[i]) + solver.value(w[i]) <= solver.value(x[j])
                  || solver.value(x[j]) + solver.value(w[j]) <= solver.value(x[i])
                  || solver.value(y[i]) + solver.value(h[i]) <= solver.value(y[j])
                  || solver.value(y[j]) + solver.value(h[j]) <= solver.value(y[i]);
          assertThat(apart).as("seed %d: rectangles %d and %d overlap", seed, i, j).isTrue();
        }
      }
    }
    long[] counts = solver.explanationStatistics().get("Diffn");
    return new Object[] {status, counts == null ? 0L : counts[3] - counts[4]};
  }

  /**
   * With {@code -Dlcg.fuzz.proof=true}: solves the random models with --proof logging and checks
   * every proof with {@link RupChecker}, and its conclusion against the reference search (on
   * demand, off by default). A model with a constraint that proof logging does not support is
   * skipped.
   */
  @Test
  void proofsCheckOnRandomModels() {
    if (!Boolean.getBoolean("lcg.fuzz.proof")) {
      return;
    }
    int checkedProofs = 0;
    int unsupported = 0;
    int rootFailures = 0;
    for (int run = 0; run < RUNS; run++) {
      long seed = SEED + (long) run;
      Integer expected;
      try {
        expected = reference(new Model(seed));
      } catch (FailException | ReferenceTimeout _) {
        continue;
      }
      Model model = new Model(seed);
      String where0 = "seed " + seed + "\n" + model.describe();
      ByteArrayOutputStream opb = new ByteArrayOutputStream();
      ByteArrayOutputStream pbp = new ByteArrayOutputStream();
      int status;
      try {
        LcgSolver solver = new LcgSolver(model.store);
        solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
        solver.setProof(opb, pbp);
        status = model.objective == null ? solver.solve() : solver.minimize(model.objective);
      } catch (UnsupportedOperationException _) {
        unsupported++;
        continue;
      } catch (RuntimeException e) {
        throw new AssertionError(where0, e);
      }
      String proofText = pbp.toString(StandardCharsets.US_ASCII);
      String where =
          where0
              + (Boolean.getBoolean("lcg.fuzz.proofPrint")
                  ? "\n" + opb.toString(StandardCharsets.US_ASCII) + "\n" + proofText
                  : "");
      RupChecker checker = new RupChecker();
      String error = checker.check(opb.toString(StandardCharsets.US_ASCII), proofText);
      assertThat(error).as(where).isNull();
      if (expected == null && proofText.contains("failed at the root")) {
        // without a root trail the root failure is not derived (FlatZinc proves it separately)
        rootFailures++;
      } else if (expected == null) {
        // an optimisation without a solution concludes with infinite bounds
        assertThat(checker.conclusion)
            .as(where)
            .isEqualTo(model.objective == null ? "UNSAT" : "BOUNDS INF INF");
      } else if (model.objective != null) {
        assertThat(checker.conclusion).as(where).isEqualTo("BOUNDS " + expected + " " + expected);
      }
      assertThat(status == CdclSolver.SAT).as(where).isEqualTo(expected != null);
      checkedProofs++;
    }
    System.out.printf(
        "lcg proof fuzz: %d runs, %d proofs checked, %d unsupported, %d root failures%n",
        RUNS, checkedProofs, unsupported, rootFailures);
  }

  @Test
  void agreesWithSearchOnRandomModels() {
    Map<String, long[]> statistics = new TreeMap<>();
    int sat = 0;
    int unsat = 0;
    long checked = 0;
    long lowerBoundRuns = 0;
    long lowerBoundRaised = 0;
    long bisectProbes = 0;
    long probes = 0;
    long probeFacts = 0;
    long heldFailures = 0;
    int referenceTimeouts = 0;
    for (int run = 0; run < RUNS; run++) {
      long seed = SEED + (long) run;
      Integer expected;
      try {
        expected = reference(new Model(seed));
      } catch (FailException _) {
        // a constraint failed when it was imposed (machines outside a domain with holes)
        continue;
      } catch (ReferenceTimeout _) {
        System.out.println("lcg fuzz: seed " + seed + " skipped, the reference search timed out");
        referenceTimeouts++;
        continue;
      } catch (RuntimeException e) {
        throw new AssertionError("seed " + seed + "\n" + new Model(seed).describe(), e);
      }
      Model model = new Model(seed);
      String where = "seed " + seed + "\n" + model.describe();
      int status;
      int[] values;
      try {
        LcgSolver solver = new LcgSolver(model.store);
        solver.setChecking(true);
        // reasons of up to 1 to 3 literals stay as clauses
        solver.sat().setExternalReasonKeep(1 + (int) (seed % 3));
        // tables as clauses: one run in three by support clauses, one in three direct
        solver.setTableClauses(new String[] {"none", "support", "direct"}[(int) (seed / 4 % 3)]);
        if (seed % 5 == 1 && !LcgSolver.CHAIN_LIMIT_SET) {
          // one run in five keeps bound-literal chains of 1 to 4 literals (unkept reasons)
          solver.setChainLimit(1 + (int) (seed / 5 % 4));
        }
        if (!LcgSolver.PUSH_BEFORE_CONFLICT_SET) {
          // every other pair of runs pushes the fixpoint's atoms before a failure's conflict
          solver.setPushBeforeConflict(seed / 2 % 2 == 0);
        }
        annotate(solver, model, seed);
        // one run in four probes the 0/1 variables at the root first; a refuted root is UNSAT
        boolean refuted = seed % 4 == 3 && !solver.probeRoot(Long.MAX_VALUE);
        probes += solver.probeProbes;
        probeFacts += solver.probeFailed + solver.probeLifted;
        if (refuted) {
          status = CdclSolver.UNSAT;
        } else {
          status = model.objective == null ? solver.solve() : solver.minimize(model.objective);
        }
        checked += solver.checker().checked;
        lowerBoundRuns += solver.lowerBoundRuns;
        lowerBoundRaised += solver.lowerBoundRaised;
        bisectProbes += solver.bisectProbes;
        heldFailures += solver.heldFailures;
        IntVar[] vars = model.decisionVars();
        values = new int[vars.length];
        if (status == CdclSolver.SAT) {
          for (int i = 0; i < vars.length; i++) {
            values[i] = solver.value(vars[i]);
          }
          if (expected != null && model.objective != null) {
            assertThat(solver.value(model.objective)).as(where).isEqualTo(expected);
          }
        }
        solver
            .explanationStatistics()
            .forEach((k, v) -> statistics.merge(k, v.clone(), LcgFuzzTest::add));
      } catch (RuntimeException e) {
        throw new AssertionError(where, e);
      }
      assertThat(status).as(where).isNotEqualTo(CdclSolver.UNKNOWN);
      assertThat(status == CdclSolver.SAT).as(where).isEqualTo(expected != null);
      if (status == CdclSolver.SAT && !extendsToSolution(seed, values)) {
        fail("the LCG solution " + Arrays.toString(values) + " is not a solution: " + where);
      }
      if (expected == null) {
        unsat++;
      } else {
        sat++;
      }
    }
    if (RUNS >= 1000) {
      System.out.printf(
          "lcg fuzz: %d runs, %d sat, %d unsat, %d explanations checked,"
              + " %d lower-bound runs (%d raised the bound), %d bisection probes,"
              + " %d reference timeouts%n",
          RUNS,
          sat,
          unsat,
          checked,
          lowerBoundRuns,
          lowerBoundRaised,
          bisectProbes,
          referenceTimeouts);
      System.out.printf("  root probing: %d probes, %d facts%n", probes, probeFacts);
      statistics.forEach(
          (k, v) ->
              System.out.printf(
                  "  %-24s reasons=%d generic=%d failures=%d generic=%d replayed=%d/%d%n",
                  k, v[0], v[1], v[3], v[4], v[6], v[7]));
    }
    assertThat(sat).isPositive();
    assertThat(unsat).isPositive();
    assertThat(checked).isPositive();
    if (RUNS >= 100) {
      assertThat(heldFailures)
          .as("failures held while their fixpoint's atoms were pushed")
          .isPositive();
    }
  }

  // explanation-size golden: lcg.sizes.runs fixed seeds, the file in the test resources
  private static final int SIZE_RUNS = Integer.getInteger("lcg.sizes.runs", 40_000);

  private static final java.nio.file.Path SIZE_GOLDEN =
      java.nio.file.Path.of("src/test/resources/org/jacop/jasat/lcg/explanation-sizes.tsv");

  /** Reasons (or failures) of a class below this count are too few for a stable average. */
  private static final int SIZE_MIN_SAMPLES = 100;

  /**
   * Explanation-size oracle: solves fixed random models (seeds 1 to {@code lcg.sizes.runs}) with
   * LCG and compares, per constraint class, the share of reasons and failures that fall back to the
   * generic reason and the atoms per reason and per failure with a golden file. Every reason is
   * still checked for validity by the other tests; this one fails when an explanation gets weaker
   * but stays valid (a dropped {@code truncate}, a fallback to the generic reason, a weaker bound),
   * which no answer-based test can see and which costs LCG node rate and learning. Classes with at
   * least {@value #SIZE_MIN_SAMPLES} samples are compared: the generic share may grow by at most
   * two points and the atoms per explanation by at most 10 %. After a change meant to alter the
   * explanations (or the model generator), rewrite the file with {@code -Dlcg.sizes.write=true} and
   * commit it with the change.
   */
  @Test
  void explanationSizesMatchGolden() throws java.io.IOException {
    if (HOLES || REPEATED || GROUND || RECENT != null || FOCUS != null) {
      return; // the golden file holds the models of the default generator
    }
    Map<String, long[]> statistics = new TreeMap<>();
    for (int run = 0; run < SIZE_RUNS; run++) {
      long seed = 1 + (long) run;
      Model model;
      try {
        model = new Model(seed);
      } catch (FailException _) {
        continue;
      }
      LcgSolver solver = new LcgSolver(model.store);
      if (model.objective == null) {
        solver.solve();
      } else {
        solver.minimize(model.objective);
      }
      solver
          .explanationStatistics()
          .forEach((k, v) -> statistics.merge(k, v.clone(), LcgFuzzTest::add));
    }
    StringBuilder table =
        new StringBuilder("# class\treasons\tgeneric\tatoms\tfailures\tgeneric\tatoms\n");
    statistics.forEach(
        (k, v) ->
            table.append(
                String.format(
                    "%s\t%d\t%d\t%d\t%d\t%d\t%d%n", k, v[0], v[1], v[2], v[3], v[4], v[5])));
    if (Boolean.getBoolean("lcg.sizes.write")) {
      java.nio.file.Files.writeString(SIZE_GOLDEN, table.toString());
      return;
    }
    List<String> worse = new ArrayList<>();
    for (String line : java.nio.file.Files.readAllLines(SIZE_GOLDEN)) {
      if (line.startsWith("#") || line.isBlank()) {
        continue;
      }
      String[] f = line.split("\t");
      long[] g = new long[6];
      for (int i = 0; i < 6; i++) {
        g[i] = Long.parseLong(f[i + 1]);
      }
      long[] v = statistics.getOrDefault(f[0], new long[8]);
      for (int at = 0; at < 6; at += 3) {
        String kind = at == 0 ? "reasons" : "failures";
        if (g[at] < SIZE_MIN_SAMPLES) {
          continue;
        }
        if (v[at] < SIZE_MIN_SAMPLES / 2) {
          worse.add(f[0] + " " + kind + ": " + v[at] + " now, " + g[at] + " in the golden");
          continue;
        }
        double genericGolden = (double) g[at + 1] / g[at];
        double generic = (double) v[at + 1] / v[at];
        if (generic > genericGolden + 0.02) {
          worse.add(
              String.format(
                  "%s %s: generic %.1f %% now, %.1f %% in the golden",
                  f[0], kind, 100 * generic, 100 * genericGolden));
        }
        double atomsGolden = (double) g[at + 2] / g[at];
        double atoms = (double) v[at + 2] / v[at];
        if (atoms > atomsGolden * 1.10) {
          worse.add(
              String.format(
                  "%s %s: %.2f atoms per explanation now, %.2f in the golden",
                  f[0], kind, atoms, atomsGolden));
        }
      }
    }
    assertThat(worse)
        .as(
            "explanations weaker than the golden %s (rewrite it with -Dlcg.sizes.write=true only"
                + " for an intended change); now:%n%s",
            SIZE_GOLDEN, table)
        .isEmpty();
  }

  /**
   * Gives one run in three objective lower-bound search, one in three core-guided search first, and
   * three runs in four a search annotation on the decision variables, as fixed search (with or
   * without restarts) or free search, branching on values or splitting domains.
   */
  private static void annotate(LcgSolver solver, Model model, long seed) {
    Random random = new Random(seed * 31 + 7);
    if (random.nextInt(3) == 0) {
      // short runs, so that the tiny models reach the lower-bound runs
      solver.setLowerBoundSearch(0.25 + random.nextDouble(), 1 + random.nextInt(3));
      // half of them shave: the runs assume the objective a growing step above its bound
      if (random.nextBoolean()) {
        solver.setShaving(true);
        solver.setLowerBoundGrowth(random.nextBoolean() ? 1 : 2);
      }
    }
    // one run in four probes the objective dichotomically first (and then no core-guided search),
    // with probes of a few conflicts, until the gap is closed or within a share of the best
    Random bisect = new Random(seed * 13 + 5);
    if (bisect.nextInt(4) == 0) {
      solver.setBisection(new double[] {1e-9, 0.05, 0.5}[bisect.nextInt(3)]);
      // probes of 1 to 3 conflicts; branch and bound after them with or without lower-bound runs
      solver.setLowerBoundSearch(bisect.nextBoolean() ? 0.5 : 0, 1 + bisect.nextInt(3));
    }
    // one run in two jumps below the best solution after streaks of quick solutions
    solver.setJumps(new Random(seed * 19 + 11).nextBoolean());
    // one run in three starts with core-guided search, for a few conflicts
    Random core = new Random(seed * 17 + 3);
    if (core.nextInt(3) == 0) {
      solver.setCoreSearch(1, 1 + core.nextInt(50), 1 + core.nextInt(20));
      if (core.nextBoolean()) {
        // half of them after a few conflicts of branch and bound, with or without a core probe
        solver.setCoreDelay(1, 1 + core.nextInt(20), core.nextInt(2));
        solver.setCoresWithoutSolutionOnly(core.nextInt(4) == 0);
      }
    }
    int kind = (int) (seed / 3 % 4);
    if (kind == 0) {
      return;
    }
    IntVar[] vars = model.decisionVars();
    if (vars.length == 0) {
      return;
    }
    // IndomainMiddle does not take the bound domains of BooleanVars
    boolean bounds =
        Arrays.stream(vars).anyMatch(x -> x.dom().domainId() == IntDomain.BOUND_DOMAIN_ID);
    SelectChoicePoint<IntVar> select =
        switch (random.nextInt(bounds ? 2 : 4)) {
          case 0 -> new SimpleSelect<>(vars, null, new IndomainMin<>());
          case 1 -> new SimpleSelect<>(vars, new SmallestDomain<>(), new IndomainMax<>());
          case 2 -> new SimpleSelect<>(vars, null, new IndomainMiddle<>());
          default -> new SplitSelect<>(vars, null, new IndomainMiddle<>());
        };
    solver.setAnnotation(select, kind == 3);
    // the annotation's runs backtrack one level after a conflict (the default of the front end),
    // or backjump; from the seed, so that the other choices of the seed stay as they were
    solver.setAnnotationChrono(seed / 12 % 2 == 0 ? 0 : -1);
    solver.sat().setRestarts(kind != 1);
  }

  private static long[] add(long[] a, long[] b) {
    for (int i = 0; i < a.length; i++) {
      a[i] += b[i];
    }
    return a;
  }
}
